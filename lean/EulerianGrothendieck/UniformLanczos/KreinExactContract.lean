import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import UniformLanczos.ActualComplexWeightedHilbert20261201
import EulerianGrothendieck.KreinBilateralJacobi20261127
import EulerianGrothendieck.KreinEditorialAlgebra
import EulerianGrothendieck.KreinExponential20261127

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open scoped InnerProductSpace ContinuousFunctionalCalculus
open Set Filter
open M12BilateralJacobi
open UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualComplexWeightedHilbert20261201
namespace UniformLanczos.KreinExactContract
open IsometricContinuousFunctionalCalculus

/-- Nontriviality on the actual bilateral Hilbert space. -/
local instance contract_op_nontrivial : Nontrivial Op := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  let v : H := lp.single 2 (0:ℤ) (1:ℂ)
  have he := congrArg (fun A : Op => A v (0:ℤ)) h
  change (0:ℂ) = v 0 at he
  norm_num [v,lp.single_apply,Pi.single_apply] at he

def exponential (A : Op) (t : ℝ) : Op :=
  NormedSpace.exp ℂ ((t : ℂ) • A)
def symmetry (u : Bonds) (t : ℝ) : Op := exponential (J u) (2*t)*S0
def metric (u : Bonds) (t : ℝ) : Op := S0*symmetry u t
def tangent (A : Op) : Op := 2*A*S0
def comm := @M12KreinEditorial.comm Op _
def radius (T : Op) : ℝ := sSup (norm '' spectrum ℂ T)
def realInterval (l r : ℝ) : Set ℂ := Complex.ofReal '' Icc l r
def eulerianMetric (M : ℕ) (t : ℝ) : ℝ :=
  (if t = 0 then 1 else Real.sinh (t/(M:ℝ))/(t/(M:ℝ)))^M

/-- Exact geometric and transvection identities on the bilateral Hilbert space. -/
def GeodesicStatement : Prop :=
  ∀ (u : Bonds) (t v : ℝ),
    S0*J u*S0 = -J u ∧
    symmetry u t*symmetry u t = 1 ∧
    S0*star (symmetry u t)*S0 = symmetry u t ∧
    metric u t = exponential (J u) (-2*t) ∧
    IsUnit (metric u t) ∧
    (∀ x : H, x ≠ 0 → 0 < (⟪x, metric u t x⟫_ℂ).re) ∧
    exponential (J u) t*S0*exponential (J u) (-t) = symmetry u t ∧
    HasDerivAt (symmetry u) (2*J u*symmetry u t) t ∧
    HasDerivAt (fun w : ℝ => 2*J u*symmetry u w)
      (4*J u*J u*symmetry u t) t ∧
    (2*J u*symmetry u t)*(2*J u*symmetry u t) = -4*J u*J u ∧
    symmetry u t*symmetry u v = exponential (J u) (2*(t-v)) ∧
    exponential (J u) (t-v)*exponential (J u) (t-v) =
      symmetry u t*symmetry u v ∧
    spectrum ℂ (exponential (J u) (t-v)) =
      (fun z : ℂ => z⁻¹) '' spectrum ℂ (exponential (J u) (t-v)) ∧
    ‖exponential (J u) (t-v)‖ = Real.exp (|t-v| * ‖J u‖)

/-- Even and odd projections on the original bilateral Hilbert space.
The off-diagonal block is represented by its zero extension to H. -/
def evenProjection : Op := ( (1/2 : ℂ) • (1+S0) )
def oddProjection : Op := ( (1/2 : ℂ) • (1-S0) )
def block (u : Bonds) : Op := oddProjection*J u*evenProjection

/-- Zero-extended polar decomposition, with the initial-space isometry
and the kernel condition stated explicitly. -/
def PolarBlock (u : Bonds) (D V : Op) : Prop :=
  IsSelfAdjoint D ∧ (∀ x : H, 0 ≤ (⟪x,D x⟫_ℂ).re) ∧
  D*D = star (block u)*block u ∧ block u = V*D ∧
  (∀ x : H, ‖V (D x)‖ = ‖D x‖) ∧
  (∀ x : H, D x = 0 → V x = 0) ∧
  V = oddProjection*V*evenProjection

/-- The graph operator P = V tanh(tD). The invertible cosh factor
is expressed without selecting an inverse convention. -/
def AngularStatement (u : Bonds) : Prop :=
  ∃ D V : Op, PolarBlock u D V ∧ ∀ t : ℝ, ∃ P : Op,
    P = oddProjection*P*evenProjection ∧
    IsUnit (exponential D t + exponential D (-t)) ∧
    P*(exponential D t + exponential D (-t)) =
      V*(exponential D t - exponential D (-t)) ∧
    (∀ x : H, symmetry u t x = x ↔
      ∃ y : H, S0 y = y ∧ x = y + P y) ∧
    ‖P‖ = Real.tanh (|t|/2) ∧
    radius (symmetry u t*S0) = (1+‖P‖)/(1-‖P‖) ∧
    radius (symmetry u t*S0) = Real.exp |t|

/-- Actual recurrence, not a free constant-bond model. -/
def EulerianStatement : Prop :=
  ∀ M : ℕ, 0 < M → ∃ u : Bonds,
    (∀ k : ℤ, u.1 k = actualBond M k) ∧
    spectrum ℂ (J u) = realInterval (-1/2) (1/2) ∧
    ‖J u‖ = 1/2 ∧
    (∀ t : ℝ, entry (metric u t) 0 0 = (eulerianMetric M t : ℂ)) ∧
    (∀ t v : ℝ, spectrum ℂ (symmetry u t*symmetry u v) =
       realInterval (Real.exp (-|t-v|)) (Real.exp |t-v|)) ∧
    AngularStatement u

def GaussianStatement : Prop :=
  (∀ (M : ℕ), 0 < M → ∀ t : ℝ,
    eulerianMetric M ((M:ℝ)*t) / eulerianMetric M (2*(M:ℝ)*t) =
      (1/Real.cosh t)^M) ∧
  ∀ T : ℝ, 0 < T → ∃ K : ℝ, 0 < K ∧ ∃ M0 : ℕ, 0 < M0 ∧
    ∀ M : ℕ, M0 ≤ M → ∀ tau : ℝ, |tau| ≤ T →
      |Real.log (eulerianMetric M (Real.sqrt (M:ℝ)*tau)) -
        (tau^2/6-tau^4/(180*(M:ℝ))+tau^6/(2835*(M:ℝ)^2))| ≤ K/(M:ℝ)^3

def curvature (A X C : Op) : Op :=
  (1/4:ℂ) • comm (comm (tangent A) (tangent X)) (tangent C)
def singleBond (k : ℤ) : Bonds :=
  ⟨fun m => if m=k then 1/2 else 0, by
    intro m
    change 0 ≤ (if m = k then (1/2:ℝ) else 0) ∧ (if m = k then (1/2:ℝ) else 0) ≤ 1/2
    by_cases h : m = k <;> simp [h] <;> norm_num⟩

def CurvatureStatement : Prop :=
  (∀ u v w : Bonds,
    curvature (J u) (J v) (J w) =
      -2*comm (comm (J u) (J v)) (J w)*S0) ∧
  curvature (J (singleBond 0)) (J (singleBond 1)) (J (singleBond 1)) =
    (-1/4:ℂ) • tangent (J (singleBond 0)) ∧
  tangent (J (singleBond 0)) ≠ 0

def FinalStatement : Prop :=
  GeodesicStatement ∧ EulerianStatement ∧ GaussianStatement ∧ CurvatureStatement

/-- Specialize the existing ring-level curvature identity to the
actual three bilateral Jacobi operators. -/
theorem actual_curvature_fourfold (u v w : Bonds) :
    comm (comm (tangent (J u)) (tangent (J v))) (tangent (J w)) =
      -8*comm (comm (J u) (J v)) (J w)*S0 := by
  exact M12KreinEditorial.curvature_fourfold S0 (J u) (J v) (J w)
    S0_square (parity_anticomm u) (parity_anticomm v)

theorem actual_parity_conjugation (u : Bonds) :
    S0*J u*S0 = -J u := by
  rw [parity_anticomm, neg_mul, mul_assoc, S0_square, mul_one]


/-- The previously certified exponential is literally the exponential
in the acceptance contract, not an isomorphic finite-dimensional model. -/
theorem exponential_identification (u : Bonds) (t : ℝ) :
    exponential (J u) t = M12KreinExponential.E u t := rfl

theorem symmetry_identification (u : Bonds) (t : ℝ) :
    symmetry u t = M12KreinExponential.symmetry u t := rfl

/-- Transport the original operator identities to the exact contract. -/
theorem geodesic_algebraic_core (u : Bonds) (t v : ℝ) :
    S0*J u*S0 = -J u ∧
    symmetry u t*symmetry u t = 1 ∧
    S0*star (symmetry u t)*S0 = symmetry u t ∧
    metric u t = exponential (J u) (-2*t) ∧
    IsUnit (metric u t) ∧
    (∀ x : H, x ≠ 0 → 0 < (⟪x, metric u t x⟫_ℂ).re) ∧
    exponential (J u) t*S0*exponential (J u) (-t) = symmetry u t ∧
    symmetry u t*symmetry u v = exponential (J u) (2*(t-v)) ∧
    exponential (J u) (t-v)*exponential (J u) (t-v) =
      symmetry u t*symmetry u v := by
  refine ⟨actual_parity_conjugation u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact M12KreinExponential.symmetry_involution u t
  · exact M12KreinExponential.symmetry_krein_selfAdjoint u t
  · simpa only [metric,symmetry_identification,exponential_identification,
      show -2*t = -(2*t) by ring] using M12KreinExponential.metric_eq u t
  · obtain ⟨h₁,h₂⟩ := M12KreinExponential.metric_inverse u t
    exact ⟨⟨metric u t, M12KreinExponential.E u (2*t), h₁,h₂⟩,rfl⟩
  · exact M12KreinExponential.metric_strict_positive u t
  · exact M12KreinExponential.symmetry_conjugation u t
  · exact M12KreinExponential.symmetry_product u v t
  · exact M12KreinExponential.transvection_square u v t

theorem contract_metric_diagonal_even (u : Bonds) (t : ℝ) (j : ℤ) :
    entry (metric u t) j j = entry (exponential (J u) (2*t)) j j :=
  M12KreinExponential.metric_diagonal_positive_time u t j

theorem contract_exponential_spectrum_even (u : Bonds) (t : ℝ) :
    spectrum ℂ (exponential (J u) t) =
      spectrum ℂ (exponential (J u) (-t)) :=
  M12KreinExponential.exponential_spectrum_even u t

/-- Parity conjugation of the generator extends to every point on the
curve. Together with the involution this gives the exact tangent square. -/
theorem symmetry_anticommutes_generator (u : Bonds) (t : ℝ) :
    symmetry u t * J u = -(J u * symmetry u t) := by
  have hJ : Commute (J u) ((((2*t:ℝ):ℂ)) • J u) := by
    change J u * _ = _ * J u
    rw [mul_smul_comm, smul_mul_assoc]
  have hE : Commute (J u) (exponential (J u) (2*t)) := by
    unfold exponential
    simp_rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    exact M12KreinExponential.semiconj_tsum_compat (J u) _ _ (NormedSpace.expSeries_summable' (𝕂 := ℂ) _)
      (NormedSpace.expSeries_summable' (𝕂 := ℂ) _)
      (fun n => by
        change J u * _ = _ * J u
        rw [mul_smul_comm, smul_mul_assoc, hJ.pow_right n])
  unfold symmetry
  calc
    _ = exponential (J u) (2*t)*(S0*J u) := by noncomm_ring
    _ = -(exponential (J u) (2*t)*J u*S0) := by rw [parity_anticomm]; noncomm_ring
    _ = -(J u*exponential (J u) (2*t)*S0) := by rw [← hE.eq]
    _ = _ := by noncomm_ring

theorem contract_tangent_square (u : Bonds) (t : ℝ) :
    (2*J u*symmetry u t)*(2*J u*symmetry u t) = -4*J u*J u := by
  have h := M12KreinEditorial.tangent_square (symmetry u t) (J u)
    (M12KreinExponential.symmetry_involution u t)
    (symmetry_anticommutes_generator u t)
  simpa only [mul_assoc] using h

theorem contract_curvature_general (u v w : Bonds) :
    curvature (J u) (J v) (J w) =
      -2*comm (comm (J u) (J v)) (J w)*S0 := by
  unfold curvature
  rw [actual_curvature_fourfold]
  rw [show (-8:Op) = (-8:ℂ) • (1:Op) by simp [Algebra.smul_def, map_ofNat]]
  rw [smul_mul_assoc,one_mul,smul_mul_assoc,smul_smul]
  rw [show (-2:Op) = (-2:ℂ) • (1:Op) by simp [Algebra.smul_def, map_ofNat]]
  rw [smul_mul_assoc,one_mul,smul_mul_assoc]
  norm_num

/-- Exact action of a single half-strength bond, used for the
nonflatness witness on the full bilateral Hilbert space. -/
theorem singleBond_action (k : ℤ) (x : H) (m : ℤ) :
    J (singleBond k) x m =
      (if m=k then (1/2:ℂ)*x (k-1) else 0) +
      (if m=k-1 then (1/2:ℂ)*x k else 0) := by
  rw [J_apply]
  by_cases h : m=k
  · subst m
    have hn : k+1 ≠ k := by omega
    have hn' : k ≠ k-1 := by omega
    simp [singleBond,hn,hn'] <;> norm_num
  · by_cases h' : m=k-1
    · have hm : m+1=k := by omega
      simp [singleBond,h,h',hm] <;> norm_num
    · have hm : m+1≠k := by omega
      simp [singleBond,h,h',hm]

theorem adjacent_bond_double_commutator :
    comm (comm (J (singleBond 0)) (J (singleBond 1))) (J (singleBond 1)) =
      (1/4:ℂ) • J (singleBond 0) := by
  unfold comm M12KreinEditorial.comm
  rw [sub_mul, mul_sub]
  ext x m
  change (J (singleBond 0) (J (singleBond 1) (J (singleBond 1) x))) m -
    (J (singleBond 1) (J (singleBond 0) (J (singleBond 1) x))) m -
    ((J (singleBond 1) (J (singleBond 0) (J (singleBond 1) x))) m -
      (J (singleBond 1) (J (singleBond 1) (J (singleBond 0) x))) m) =
      (1/4:ℂ) * J (singleBond 0) x m
  simp only [singleBond_action]
  by_cases h₀ : m=0
  · subst m; norm_num <;> ring
  · by_cases h₁ : m=1
    · subst m; norm_num <;> ring
    · by_cases hneg : m = -1
      · subst m; norm_num <;> ring
      · norm_num [h₀,h₁,hneg] <;> ring

/-- The nonflat curvature value follows from the certified adjacent
bond double commutator, with exactly the normalization of the
tangent used in the acceptance contract. -/
theorem contract_curvature_witness :
    curvature (J (singleBond 0)) (J (singleBond 1)) (J (singleBond 1)) =
      (-1/4:ℂ) • tangent (J (singleBond 0)) := by
  rw [contract_curvature_general, adjacent_bond_double_commutator]
  rw [show (-2:Op) = (-2:ℂ) • (1:Op) by simp [Algebra.smul_def,map_ofNat]]
  rw [smul_mul_assoc,one_mul,smul_smul,smul_mul_assoc]
  unfold tangent
  rw [show (2:Op) = (2:ℂ) • (1:Op) by simp [Algebra.smul_def,map_ofNat]]
  rw [smul_mul_assoc,one_mul,smul_mul_assoc,smul_smul]
  norm_num

/-- The curvature witness is nonzero on the actual bilateral space,
not only on an auxiliary finite-dimensional block. -/
theorem contract_tangent_nonzero :
    tangent (J (singleBond 0)) ≠ 0 := by
  intro hz
  have h := congrArg (fun A : Op => A (lp.single 2 (-1:ℤ) (1:ℂ)) (0:ℤ)) hz
  unfold tangent at h
  rw [show (2:Op) = (2:ℂ) • (1:Op) by simp [Algebra.smul_def,map_ofNat],
    smul_mul_assoc,one_mul,smul_mul_assoc] at h
  change (2:ℂ)*J (singleBond 0) (S0 (lp.single 2 (-1:ℤ) (1:ℂ))) 0 = 0 at h
  rw [singleBond_action]
    at h
  norm_num [S0_apply,paritySign,lp.single_apply] at h
  norm_num [Pi.single_apply] at h

/-- Exact curvature component of the existing full KREIN contract. -/
theorem contract_curvature_complete : CurvatureStatement := by
  exact ⟨contract_curvature_general,contract_curvature_witness,contract_tangent_nonzero⟩

/-- Differentiate the actual operator exponential along the real
geodesic parameter, using Mathlib's Banach-algebra derivative. -/
theorem contract_symmetry_derivative (u : Bonds) (t : ℝ) :
    HasDerivAt (symmetry u) (2*J u*symmetry u t) t := by
  have h := _root_.hasDerivAt_exp_smul_const' (J u) ((2*t:ℝ):ℂ)
  have hcast : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 t := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt
  have hline : HasDerivAt (fun v : ℝ => ((2*v:ℝ):ℂ)) 2 t := by
    convert hcast.const_mul (2:ℂ) using 1 <;> simp
  have hcomp := (h.scomp t hline).mul_const S0
  convert hcomp using 1
  · change 2*J u*(NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • J u)*S0) =
      ((2:ℂ) • (J u*NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • J u)))*S0
    rw [show (2:Op) = (2:ℂ) • (1:Op) by simp [Algebra.smul_def,map_ofNat]]
    simp only [smul_mul_assoc,one_mul,mul_assoc]

theorem contract_symmetry_second_derivative (u : Bonds) (t : ℝ) :
    HasDerivAt (fun w : ℝ => 2*J u*symmetry u w)
      (4*J u*J u*symmetry u t) t := by
  have h := (contract_symmetry_derivative u t).const_mul (2*J u)
  convert h using 1 <;> noncomm_ring

/-- Assemble all the algebraic and differential clauses of the
geodesic contract, retaining the remaining spectral clauses explicitly. -/
theorem contract_geodesic_assembly
    (hspec : ∀ (u : Bonds) (t : ℝ),
      spectrum ℂ (exponential (J u) t) =
        (fun z : ℂ => z⁻¹) '' spectrum ℂ (exponential (J u) t))
    (hnorm : ∀ (u : Bonds) (t : ℝ),
      ‖exponential (J u) t‖ = Real.exp (|t| * ‖J u‖)) :
    GeodesicStatement := by
  intro u t v
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := geodesic_algebraic_core u t v
  exact ⟨h1,h2,h3,h4,h5,h6,h7,contract_symmetry_derivative u t,
    contract_symmetry_second_derivative u t,contract_tangent_square u t,
    h8,h9,hspec u (t-v),hnorm u (t-v)⟩

/-- The actual exponential is a unit with the already certified
negative-time inverse. Apply Mathlib's spectral inversion theorem
and the certified parity conjugacy. -/
theorem contract_spectral_reciprocity (u : Bonds) (t : ℝ) :
    spectrum ℂ (exponential (J u) t) =
      (fun z : ℂ => z⁻¹) '' spectrum ℂ (exponential (J u) t) := by
  let U : Opˣ :=
    ⟨exponential (J u) t, exponential (J u) (-t),
      M12KreinExponential.E_inverse u t,
      by simpa only [neg_neg] using M12KreinExponential.E_inverse u (-t)⟩
  have h : spectrum ℂ (↑(U⁻¹) : Op) = spectrum ℂ (↑U : Op) :=
    (contract_exponential_spectrum_even u t).symm
  change spectrum ℂ (↑U : Op) = (fun z : ℂ => z⁻¹) '' spectrum ℂ (↑U : Op)
  ext z
  constructor
  · intro hz
    have hz' : z ∈ spectrum ℂ (↑(U⁻¹) : Op) := by rwa [h]
    exact ⟨z⁻¹, spectrum.inv₀_mem_iff.mpr hz', inv_inv z⟩
  · rintro ⟨w,hw,rfl⟩
    have hw' : w ∈ spectrum ℂ (↑(U⁻¹) : Op) := by rwa [h]
    exact spectrum.inv₀_mem_iff.mpr hw'

/-- The parity conjugation makes the spectral maximum of the
real-scaled actual Jacobi operator equal to its norm. -/
theorem contract_scaled_spectral_endpoint (u : Bonds) (t : ℝ) :
    ‖t • J u‖ ∈ spectrum ℝ (t • J u) := by
  let A : Op := t • J u
  have hA : IsSelfAdjoint A := by
    change star (t • J u) = t • J u
    rw [star_smul,(J_selfAdjoint u).star_eq]
    simp
  let U : Opˣ := ⟨S0,S0,S0_square,S0_square⟩
  have hc : S0*A*S0 = -A := by
    dsimp only [A]
    rw [mul_smul_comm,smul_mul_assoc,actual_parity_conjugation,smul_neg]
  have hs : spectrum ℝ (-A) = spectrum ℝ A := by
    rw [← hc]
    exact spectrum.units_conjugate (R:=ℝ) (a:=A) (u:=U)
  obtain ⟨r,hr,he⟩ := (isGreatest_norm_spectrum (𝕜:=ℝ) A hA).1
  change ‖r‖ = ‖A‖ at he
  rw [Real.norm_eq_abs] at he
  change ‖A‖ ∈ spectrum ℝ A
  rcases le_total 0 r with h | h
  · rw [← he,abs_of_nonneg h]
    exact hr
  · rw [← he,abs_of_nonpos h,← hs,← spectrum.neg_eq]
    simpa using hr

/-- Identify the actual exponential with the continuous functional
calculus of the scalar exponential, using the existing functorial
exponential lemma and the canonical CFC homomorphism. -/
theorem contract_exponential_cfc (u : Bonds) (t : ℝ) :
    exponential (J u) t = cfc Real.exp (t • J u) := by
  let A : Op := t • J u
  have hA : IsSelfAdjoint A := by
    change star (t • J u) = t • J u
    rw [star_smul,(J_selfAdjoint u).star_eq]
    simp
  let idS : C(spectrum ℝ A, ℝ) :=
    (ContinuousMap.id ℝ).restrict (spectrum ℝ A)
  have hid : cfcHom hA idS = A := cfcHom_id hA
  have hm := NormedSpace.map_exp ℝ (cfcHom hA) (cfcHom_continuous hA) idS
  rw [hid] at hm
  have he : NormedSpace.exp ℝ idS =
      (⟨fun r : spectrum ℝ A => Real.exp r.val,
        Real.continuous_exp.comp continuous_subtype_val⟩ : C(spectrum ℝ A, ℝ)) := by
    ext r
    have h := NormedSpace.map_exp ℝ (ContinuousMap.evalAlgHom ℝ ℝ r)
      (continuous_eval_const r) idS
    change (NormedSpace.exp ℝ idS) r = NormedSpace.exp ℝ r.val at h
    simpa only [← Real.exp_eq_exp_ℝ] using h
  change NormedSpace.exp ℂ A = cfc Real.exp A
  rw [NormedSpace.exp_eq_exp ℂ ℝ Op,← hm,he]
  exact (cfc_apply Real.exp A hA Real.continuous_exp.continuousOn).symm

/-- The CFC norm maximum is attained at the positive spectral
endpoint. This is the exact operator norm on the bilateral space. -/
theorem contract_exponential_norm (u : Bonds) (t : ℝ) :
    ‖exponential (J u) t‖ = Real.exp (|t| * ‖J u‖) := by
  let A : Op := t • J u
  have hA : IsSelfAdjoint A := by
    change star (t • J u) = t • J u
    rw [star_smul,(J_selfAdjoint u).star_eq]
    simp
  have hn : ‖A‖ = |t| * ‖J u‖ := by
    simp only [A,norm_smul,Real.norm_eq_abs]
  have hmax := IsGreatest.norm_cfc Real.exp A Real.continuous_exp.continuousOn hA
  rw [contract_exponential_cfc,← hn]
  change ‖cfc Real.exp A‖ = Real.exp ‖A‖
  apply le_antisymm
  · obtain ⟨r,hr,he⟩ := hmax.1
    change ‖Real.exp r‖ = ‖cfc Real.exp A‖ at he
    rw [← he,Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos r).le]
    apply Real.exp_le_exp.mpr
    have hbound := norm_spectrum_le A hr hA
    rw [Real.norm_eq_abs] at hbound
    exact (le_abs_self r).trans hbound
  · have hmem : ‖A‖ ∈ spectrum ℝ A := contract_scaled_spectral_endpoint u t
    have hle := hmax.2 (show ‖Real.exp ‖A‖‖ ∈
        (fun x : ℝ => ‖Real.exp x‖) '' spectrum ℝ A from ⟨‖A‖,hmem,rfl⟩)
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le] using hle

/-- All fourteen clauses of the literal geodesic contract. -/
theorem contract_geodesic_complete : GeodesicStatement :=
  contract_geodesic_assembly contract_spectral_reciprocity contract_exponential_norm

/-- Exact hyperbolic ratio, including the removable value at zero. -/
theorem contract_gaussian_ratio (M : ℕ) (hM : 0 < M) (t : ℝ) :
    eulerianMetric M ((M:ℝ)*t) / eulerianMetric M (2*(M:ℝ)*t) =
      (1/Real.cosh t)^M := by
  by_cases ht : t = 0
  · subst t
    simp [eulerianMetric]
  have hm : (M:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hs : Real.sinh t ≠ 0 := Real.sinh_ne_zero.mpr ht
  have hc : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have h1 : (M:ℝ)*t/(M:ℝ) = t := by field_simp [hm]
  have h2 : 2*(M:ℝ)*t/(M:ℝ) = 2*t := by field_simp [hm] <;> ring
  unfold eulerianMetric
  rw [if_neg (mul_ne_zero hm ht),if_neg (mul_ne_zero (mul_ne_zero (by norm_num) hm) ht),
    ← div_pow,h1,h2,Real.sinh_two_mul]
  congr 1
  field_simp [ht,hs,hc] <;> ring

/-- Even and odd zero-extended projections act by their literal
coordinate masks. -/
theorem contract_even_apply (x : H) (k : ℤ) :
    evenProjection x k = if k % 2 = 0 then x k else 0 := by
  change (1/2:ℂ)*(x k + S0 x k) = _
  rw [S0_apply]
  unfold paritySign
  split <;> simp <;> ring

theorem contract_odd_apply (x : H) (k : ℤ) :
    oddProjection x k = if k % 2 = 0 then 0 else x k := by
  change (1/2:ℂ)*(x k - S0 x k) = _
  rw [S0_apply]
  unfold paritySign
  split <;> simp <;> ring

theorem contract_projection_algebra :
    evenProjection*evenProjection = evenProjection ∧
    oddProjection*oddProjection = oddProjection ∧
    evenProjection*oddProjection = 0 ∧
    oddProjection*evenProjection = 0 ∧
    evenProjection+oddProjection = 1 ∧
    evenProjection-oddProjection = S0 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · ext x k
    simp only [ContinuousLinearMap.mul_apply,contract_even_apply]
    by_cases h : k % 2 = 0 <;> simp [h]
  · ext x k
    simp only [ContinuousLinearMap.mul_apply,contract_odd_apply]
    by_cases h : k % 2 = 0 <;> simp [h]
  · ext x k
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply,
      Pi.zero_apply,contract_even_apply,contract_odd_apply]
    by_cases h : k % 2 = 0 <;> simp [h]
  · ext x k
    simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply,
      Pi.zero_apply,contract_even_apply,contract_odd_apply]
    by_cases h : k % 2 = 0 <;> simp [h]
  · ext x k
    change evenProjection x k + oddProjection x k = x k
    rw [contract_even_apply,contract_odd_apply]
    by_cases h : k % 2 = 0 <;> simp [h]
  · ext x k
    change evenProjection x k - oddProjection x k = S0 x k
    rw [contract_even_apply,contract_odd_apply,S0_apply]
    by_cases h : k % 2 = 0 <;> simp [h,paritySign]

/-- The two masks are self-adjoint on the original space. -/
theorem contract_even_selfAdjoint : IsSelfAdjoint evenProjection := by
  change star evenProjection = evenProjection
  unfold evenProjection
  rw [star_smul,star_add,star_one,S0_selfAdjoint.star_eq]
  simp

theorem contract_odd_selfAdjoint : IsSelfAdjoint oddProjection := by
  change star oddProjection = oddProjection
  unfold oddProjection
  rw [star_smul,star_sub,star_one,S0_selfAdjoint.star_eq]
  simp

/-- Parity transports the even and odd sectors into one another. -/
theorem contract_J_switch (u : Bonds) :
    J u*evenProjection = oddProjection*J u ∧
    J u*oddProjection = evenProjection*J u := by
  constructor
  · unfold evenProjection oddProjection
    rw [mul_smul_comm,smul_mul_assoc,mul_add,sub_mul,one_mul,mul_one,
      parity_anticomm,sub_neg_eq_add]
  · unfold evenProjection oddProjection
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,add_mul,one_mul,mul_one,
      parity_anticomm]
    simp only [sub_eq_add_neg]

/-- Off-diagonal block and its adjoint reconstruct the full generator. -/
theorem contract_block_reconstruction (u : Bonds) :
    J u = block u + star (block u) := by
  obtain ⟨he,ho,heo,hoe,hs,hd⟩ := contract_projection_algebra
  obtain ⟨h1,h2⟩ := contract_J_switch u
  unfold block
  rw [star_mul,star_mul,contract_even_selfAdjoint.star_eq,
    contract_odd_selfAdjoint.star_eq,(J_selfAdjoint u).star_eq]
  have hb : oddProjection*J u*evenProjection = J u*evenProjection := by
    rw [← h1,mul_assoc,he]
  have hb' : evenProjection*(J u*oddProjection) = J u*oddProjection := by
    rw [h2,← mul_assoc,he]
  rw [hb,hb',← mul_add,hs,mul_one]

/-- The zero-extended off-diagonal block has exactly the required
initial and final parity supports, before constructing its polar factor. -/
theorem contract_block_support (u : Bonds) :
    oddProjection * block u = block u ∧
    block u * evenProjection = block u ∧
    evenProjection * block u = 0 ∧
    block u * oddProjection = 0 := by
  obtain ⟨he,ho,heo,hoe,_,_⟩ := contract_projection_algebra
  unfold block
  refine ⟨?_,?_,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,ho]
  · rw [mul_assoc,he]
  · rw [← mul_assoc,← mul_assoc,heo,zero_mul,zero_mul]
  · rw [mul_assoc,heo,mul_zero]

/-- Nilpotence and the positive diagonal block identity on the actual
bilateral space, needed for the polar and angular constructions. -/
theorem contract_block_square (u : Bonds) : block u * block u = 0 := by
  obtain ⟨ho,_,he,_⟩ := contract_block_support u
  calc
    block u * block u = block u * (oddProjection * block u) := by rw [ho]
    _ = 0 := by rw [← mul_assoc,(contract_block_support u).2.2.2,zero_mul]

theorem contract_generator_square (u : Bonds) :
    J u * J u = block u * star (block u) + star (block u) * block u := by
  have hb := contract_block_square u
  have hs : star (block u) * star (block u) = 0 := by
    simpa only [star_mul,star_zero] using congrArg star hb
  rw [contract_block_reconstruction u]
  rw [add_mul,mul_add,mul_add,hb,hs,zero_add,add_zero]


/-- Restrict the actual bilateral generator to the even sector. -/
theorem contract_J_even (u : Bonds) : J u * evenProjection = block u := by
  have he := (contract_projection_algebra).1
  unfold block
  rw [← (contract_J_switch u).1,mul_assoc,he]

theorem contract_J_block (u : Bonds) :
    J u * block u = star (block u) * block u := by
  rw [contract_block_reconstruction u,add_mul,contract_block_square,zero_add]

theorem contract_J2_even (u : Bonds) :
    J u * J u * evenProjection = star (block u) * block u := by
  rw [mul_assoc,contract_J_even,contract_J_block]

theorem contract_block_modulus_support (u : Bonds) :
    star (block u) * block u * evenProjection = star (block u) * block u ∧
    evenProjection * (star (block u) * block u) = star (block u) * block u := by
  have hb := (contract_block_support u).2.1
  have hs : evenProjection * star (block u) = star (block u) := by
    simpa only [star_mul,contract_even_selfAdjoint.star_eq] using congrArg star hb
  exact ⟨by rw [mul_assoc,hb],by rw [← mul_assoc,hs]⟩

/-- The even eigenspace is precisely the range of the even projection. -/
theorem contract_even_fixed (x : H) :
    S0 x = x ↔ evenProjection x = x := by
  constructor
  · intro h
    ext k
    have hk := congrArg (fun v : H => v k) h
    change S0 x k = x k at hk
    rw [S0_apply] at hk
    rw [contract_even_apply]
    by_cases hp : k % 2 = 0
    · simp [hp]
    · simp [paritySign,hp] at hk
      simp [hp]
      linear_combination (1/2:ℂ) * hk
  · intro h
    ext k
    have hk := congrArg (fun v : H => v k) h
    change evenProjection x k = x k at hk
    rw [contract_even_apply] at hk
    rw [S0_apply]
    by_cases hp : k % 2 = 0
    · simp [paritySign,hp]
    · have hz : x k = 0 := by simpa [hp] using hk.symm
      simp [paritySign,hp,hz]

/-- Exact even-power coefficients of the exponential on the even sector,
including the identity term at n=0. -/
theorem contract_even_power (u : Bonds) (n : ℕ) :
    (J u)^(2*n) * evenProjection =
      (star (block u) * block u)^n * evenProjection := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h := (contract_block_modulus_support u).2
      calc
        _ = (J u)^(2*n) * (J u * J u * evenProjection) := by
          rw [show 2*(n+1)=2*n+2 by omega,pow_add,pow_two]
          simp only [mul_assoc]
        _ = (J u)^(2*n) * (evenProjection * (star (block u) * block u)) := by
          rw [contract_J2_even,h]
        _ = (star (block u) * block u)^n * evenProjection *
              (star (block u) * block u) := by rw [← mul_assoc,ih]
        _ = _ := by
          rw [mul_assoc,h,pow_succ,mul_assoc,(contract_block_modulus_support u).1]

/-- Matching odd-power coefficients of the exponential. -/
theorem contract_odd_power (u : Bonds) (n : ℕ) :
    (J u)^(2*n+1) * evenProjection =
      J u * ((star (block u) * block u)^n * evenProjection) := by
  rw [show 2*n+1 = 1+2*n by omega,pow_add,pow_one,mul_assoc,contract_even_power]


/-- The odd eigenspace is the kernel of the even projection. -/
theorem contract_odd_fixed (x : H) :
    S0 x = -x ↔ oddProjection x = x := by
  constructor
  · intro h
    ext k
    have hk := congrArg (fun v : H => v k) h
    change S0 x k = -(x k) at hk
    rw [S0_apply] at hk
    rw [contract_odd_apply]
    by_cases hp : k % 2 = 0
    · simp [paritySign,hp] at hk
      simp [hp]
      linear_combination -(1/2:ℂ) * hk
    · simp [hp]
  · intro h
    ext k
    have hk := congrArg (fun v : H => v k) h
    change oddProjection x k = x k at hk
    rw [contract_odd_apply] at hk
    change S0 x k = -(x k)
    rw [S0_apply]
    by_cases hp : k % 2 = 0
    · have hz : x k = 0 := by simpa [hp] using hk.symm
      simp [paritySign,hp,hz]
    · simp [paritySign,hp]

/-- The fixed space of the moving symmetry is the exponential image
of the initial even eigenspace. -/
theorem contract_fixed_transport (u : Bonds) (t : ℝ) (x : H) :
    symmetry u t x = x ↔
      ∃ y : H, S0 y = y ∧ x = exponential (J u) t y := by
  have hc := M12KreinExponential.symmetry_conjugation u t
  change exponential (J u) t * S0 * exponential (J u) (-t) = symmetry u t at hc
  have hi : exponential (J u) (-t) * exponential (J u) t = 1 := by
    simpa only [exponential_identification,neg_neg] using M12KreinExponential.E_inverse u (-t)
  have hj : exponential (J u) t * exponential (J u) (-t) = 1 :=
    M12KreinExponential.E_inverse u t
  have hia (v : H) : exponential (J u) (-t) (exponential (J u) t v) = v := by
    have h := congrArg (fun A : Op => A v) hi
    simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply] using h
  have hja (v : H) : exponential (J u) t (exponential (J u) (-t) v) = v := by
    have h := congrArg (fun A : Op => A v) hj
    simpa only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.one_apply] using h
  rw [← hc]
  simp only [ContinuousLinearMap.mul_apply]
  constructor
  · intro h
    refine ⟨exponential (J u) (-t) x,?_,(hja x).symm⟩
    have hh := congrArg (fun v : H => exponential (J u) (-t) v) h
    change exponential (J u) (-t) (exponential (J u) t (S0 (exponential (J u) (-t) x))) = _ at hh
    rwa [hia] at hh
  · rintro ⟨y,hy,rfl⟩
    rw [hia,hy]

/-- The radius of the actual symmetry product is the exponential
norm once its spectrum is the prescribed real interval. -/
theorem contract_interval_radius (A : Op) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b)
    (h : spectrum ℂ A = realInterval a b) : radius A = b := by
  unfold radius
  rw [h]
  have he : norm '' realInterval a b = Icc a b := by
    ext x
    constructor
    · rintro ⟨z,⟨y,hy,rfl⟩,rfl⟩
      simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.trans hy.1)] using hy
    · intro hx
      exact ⟨(x:ℂ),⟨x,hx,rfl⟩,by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.trans hx.1)]⟩
  rw [he,csSup_Icc hab]

/-- Exact scalar conversion of the angular norm to the radius,
with a strictly positive denominator for every finite parameter. -/
theorem contract_angular_scalar (t : ℝ) :
    Real.tanh (|t|/2) < 1 ∧
    (1+Real.tanh (|t|/2))/(1-Real.tanh (|t|/2)) = Real.exp |t| := by
  let x : ℝ := |t|/2
  have hc := Real.cosh_pos x
  have hd : Real.cosh x - Real.sinh x = Real.exp (-x) := Real.cosh_sub_sinh x
  have hp : 0 < Real.cosh x - Real.sinh x := hd ▸ Real.exp_pos (-x)
  change Real.tanh x < 1 ∧ (1+Real.tanh x)/(1-Real.tanh x) = Real.exp |t|
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · apply (div_lt_iff₀ hc).2
    linarith
  · have hn : 1-Real.sinh x/Real.cosh x ≠ 0 := by
      apply ne_of_gt
      have hh : Real.sinh x/Real.cosh x < 1 := (div_lt_iff₀ hc).2 (by linarith)
      linarith
    calc
      _ = (Real.cosh x+Real.sinh x)/(Real.cosh x-Real.sinh x) := by
        field_simp [hc.ne',hp.ne',hn] <;> ring
      _ = Real.exp x / Real.exp (-x) := by rw [Real.cosh_add_sinh,hd]
      _ = Real.exp |t| := by rw [← Real.exp_sub]; congr 1; dsimp [x]; ring

/-- Both radius clauses follow from the actual transvection spectrum
and the angular norm; no polar existence assertion is used here. -/
theorem contract_angular_radius (u : Bonds) (t : ℝ) (P : Op)
    (hs : spectrum ℂ (symmetry u t*S0) =
      realInterval (Real.exp (-|t|)) (Real.exp |t|))
    (hn : ‖P‖ = Real.tanh (|t|/2)) :
    radius (symmetry u t*S0) = (1+‖P‖)/(1-‖P‖) ∧
    radius (symmetry u t*S0) = Real.exp |t| := by
  have hr := contract_interval_radius (symmetry u t*S0)
    (Real.exp (-|t|)) (Real.exp |t|) (Real.exp_pos _).le
    (Real.exp_le_exp.mpr (by linarith [abs_nonneg t])) hs
  exact ⟨by rw [hr,hn,(contract_angular_scalar t).2],hr⟩

/-- The real scalar logarithm with its removable value at zero. -/
def gaussianLogCore (x : ℝ) : ℝ :=
  Real.log (if x=0 then 1 else Real.sinh x/x)

def gaussianLogPolynomial (x : ℝ) : ℝ :=
  x^2/6-x^4/180+x^6/2835

/-- Exact scaling of the logarithmic error. This step is algebraic
and does not assume the desired uniform Gaussian estimate. -/
theorem contract_gaussian_scaled_error (M : ℕ) (hM : 0 < M) (tau : ℝ) :
    Real.log (eulerianMetric M (Real.sqrt (M:ℝ)*tau)) -
        (tau^2/6-tau^4/(180*(M:ℝ))+tau^6/(2835*(M:ℝ)^2)) =
      (M:ℝ)*(gaussianLogCore (tau/Real.sqrt (M:ℝ)) -
        gaussianLogPolynomial (tau/Real.sqrt (M:ℝ))) := by
  let R : ℝ := Real.sqrt (M:ℝ)
  have hMp : (0:ℝ)<(M:ℝ) := by exact_mod_cast hM
  have hR : 0<R := Real.sqrt_pos.2 hMp
  have hR2 : R^2 = (M:ℝ) := Real.sq_sqrt hMp.le
  have hx : R*tau/(M:ℝ)=tau/R := by
    rw [← hR2]
    field_simp [hR.ne'] <;> ring
  have hlog : Real.log (eulerianMetric M (R*tau)) =
      (M:ℝ)*gaussianLogCore (tau/R) := by
    unfold eulerianMetric gaussianLogCore
    rw [Real.log_pow]
    by_cases ht : tau=0
    · simp [ht]
    · rw [if_neg (mul_ne_zero hR.ne' ht),
        if_neg (div_ne_zero ht hR.ne'), hx]
  have hpoly : (M:ℝ)*gaussianLogPolynomial (tau/R) =
      tau^2/6-tau^4/(180*(M:ℝ))+tau^6/(2835*(M:ℝ)^2) := by
    unfold gaussianLogPolynomial
    rw [← hR2]
    field_simp [hR.ne'] <;> ring
  change Real.log (eulerianMetric M (R*tau)) - _ =
    (M:ℝ)*(gaussianLogCore (tau/R)-gaussianLogPolynomial (tau/R))
  rw [hlog,← hpoly]
  ring

/-- Transport a scalar eighth-order remainder to the scaled error.
The remaining analytic task is precisely the local scalar bound. -/
theorem contract_gaussian_scaled_bound (M : ℕ) (hM : 0<M)
    (tau K delta : ℝ) (hK : 0≤K)
    (hrem : ∀ x : ℝ, |x|≤delta →
      |gaussianLogCore x-gaussianLogPolynomial x|≤K*|x|^8)
    (hsmall : |tau/Real.sqrt (M:ℝ)|≤delta) :
    |Real.log (eulerianMetric M (Real.sqrt (M:ℝ)*tau)) -
        (tau^2/6-tau^4/(180*(M:ℝ))+tau^6/(2835*(M:ℝ)^2))| ≤
      K*|tau|^8/(M:ℝ)^3 := by
  have hMp : (0:ℝ)<(M:ℝ) := by exact_mod_cast hM
  have hR : 0<Real.sqrt (M:ℝ) := Real.sqrt_pos.2 hMp
  have hR2 : (Real.sqrt (M:ℝ))^2=(M:ℝ) := Real.sq_sqrt hMp.le
  rw [contract_gaussian_scaled_error M hM tau,abs_mul,abs_of_nonneg hMp.le]
  calc
    _ ≤ (M:ℝ)*(K*|tau/Real.sqrt (M:ℝ)|^8) :=
      mul_le_mul_of_nonneg_left (hrem _ hsmall) hMp.le
    _ = _ := by
      rw [abs_div,abs_of_nonneg hR.le]
      generalize hroot : Real.sqrt (M:ℝ) = R at hR hR2 ⊢
      rw [← hR2]
      field_simp [hR.ne'] <;> ring

/-- Uniform Gaussian clause derived from a single local scalar
eighth-order estimate. The threshold is independent of tau. -/
theorem contract_gaussian_uniform_from_scalar
    (delta K : ℝ) (hd : 0<delta) (hK : 0<K)
    (hrem : ∀ x : ℝ, |x|≤delta →
      |gaussianLogCore x-gaussianLogPolynomial x|≤K*|x|^8) :
    GaussianStatement := by
  refine ⟨contract_gaussian_ratio,?_⟩
  intro T hT
  obtain ⟨m,hm⟩ := exists_nat_gt ((T/delta)^2)
  let M0 : ℕ := max 1 m
  refine ⟨K*T^8,by positivity,M0,by dsimp [M0]; omega,?_⟩
  intro M hM tau ht
  have hM0 : 0<M := by dsimp [M0] at hM; omega
  have hmM : m≤M := (le_max_right 1 m).trans hM
  have hmMc : (m:ℝ)≤(M:ℝ) := by exact_mod_cast hmM
  have hMp : (0:ℝ)<(M:ℝ) := by exact_mod_cast hM0
  have hR : 0<Real.sqrt (M:ℝ) := Real.sqrt_pos.2 hMp
  have hR2 := Real.sq_sqrt hMp.le
  have hroot : T/delta ≤ Real.sqrt (M:ℝ) := by
    by_contra! hn
    have hp := mul_pos (sub_pos.mpr hn)
      (show 0<T/delta+Real.sqrt (M:ℝ) by positivity)
    nlinarith only [hp,hm,hmMc,hR2]
  have hsmall : |tau/Real.sqrt (M:ℝ)|≤delta := by
    rw [abs_div,abs_of_nonneg hR.le]
    apply (div_le_iff₀ hR).2
    have hh := (div_le_iff₀ hd).1 hroot
    exact ht.trans (by simpa only [mul_comm] using hh)
  have hb := contract_gaussian_scaled_bound M hM0 tau K delta hK.le hrem hsmall
  refine hb.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht 8) hK.le


/-- The actual coefficients vanish on the nonpositive bond labels,
including the bond between -1 and 0. -/
theorem contract_actual_bond_nonpositive (M : ℕ) (k : ℤ) (hk : k ≤ 0) :
    actualBond M k = 0 := by
  simp [actualBond,not_lt.mpr hk]

/-- The full bilateral operator has a zero negative-index component;
this must not be lost in passing to the unilateral weighted model. -/
theorem contract_actual_negative_row (M : ℕ) (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (x : H) (k : ℤ)
    (hk : k < 0) : J u x k = 0 := by
  rw [J_apply,hu k,hu (k+1),contract_actual_bond_nonpositive M k (by omega),
    contract_actual_bond_nonpositive M (k+1) (by omega)]
  simp

/-- Every negative coordinate basis vector lies in the kernel of the
actual bilateral operator, for any M for which the bond bound holds. -/
theorem contract_actual_negative_basis (M : ℕ) (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) (j : ℤ) (hj : j < 0) :
    J u (lp.single 2 j (1:ℂ)) = 0 := by
  ext k
  by_cases hk : k < 0
  · rw [contract_actual_negative_row M u hu _ k hk]
    rfl
  · have hp : k+1 ≠ j := by omega
    rw [J_apply,hu k,hu (k+1)]
    by_cases h : k=0
    · subst k
      rw [contract_actual_bond_nonpositive M 0 le_rfl]
      simp [lp.single_apply,Pi.single_apply,show j ≠ (1:ℤ) by omega]
    · have hm : k-1 ≠ j := by omega
      simp [lp.single_apply,Pi.single_apply,Ne.symm hm,Ne.symm hp]

/-- The zero spectral point of the bilateral operator is genuine,
arising from its actual negative-index kernel. -/
theorem contract_actual_zero_spectrum (M : ℕ) (u : Bonds)
    (hu : ∀ k : ℤ, u.1 k = actualBond M k) :
    (0:ℂ) ∈ spectrum ℂ (J u) := by
  by_contra h
  have hunit := (spectrum.zero_notMem_iff ℂ).mp h
  obtain ⟨U,hU⟩ := hunit
  let v : H := lp.single 2 (-1:ℤ) (1:ℂ)
  have hv : J u v = 0 := contract_actual_negative_basis M u hu (-1) (by omega)
  have hi : (↑(U⁻¹):Op) * J u = 1 := by
    rw [← hU]
    exact U.inv_val
  have hz := congrArg (fun A : Op => A v) hi
  change (↑(U⁻¹):Op) (J u v) = v at hz
  rw [hv,map_zero] at hz
  have he := congrArg (fun x : H => x (-1:ℤ)) hz
  change (0:ℂ) = v (-1:ℤ) at he
  norm_num [v,lp.single_apply,Pi.single_apply] at he


/-- The actual positive modulus of the off-diagonal Jacobi block. -/
def polarModulus (u : Bonds) : Op := CFC.sqrt (star (block u)*block u)

theorem contract_polar_modulus (u : Bonds) :
    IsSelfAdjoint (polarModulus u) ∧
    (∀ x : H, 0 ≤ (⟪x,polarModulus u x⟫_ℂ).re) ∧
    polarModulus u * polarModulus u = star (block u)*block u := by
  have h : 0 ≤ polarModulus u := CFC.sqrt_nonneg _
  have hp : (polarModulus u).IsPositive := by
    first
    | exact (ContinuousLinearMap.nonneg_iff_isPositive).mp h
    | simpa only [sub_zero] using (ContinuousLinearMap.le_def.mp h)
    | change (polarModulus u - 0).IsPositive at h
      simpa only [sub_zero] using h
    | exact?
  refine ⟨hp.isSelfAdjoint,fun x => hp.re_inner_nonneg_right x,?_⟩
  exact CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)

/-- The equality of norms makes the range prescription D x ↦ B x
well-defined even when the positive modulus has a nonzero kernel. -/
theorem contract_polar_modulus_norm (u : Bonds) (x : H) :
    ‖polarModulus u x‖ = ‖block u x‖ := by
  obtain ⟨ha,_,hs⟩ := contract_polar_modulus u
  have hD := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (polarModulus u) x
  have hB := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right (block u) x
  change ‖polarModulus u x‖^2 =
    (⟪x,(star (polarModulus u)*polarModulus u) x⟫_ℂ).re at hD
  change ‖block u x‖^2 =
    (⟪x,(star (block u)*block u) x⟫_ℂ).re at hB
  rw [ha.star_eq,hs] at hD
  nlinarith [norm_nonneg (polarModulus u x),norm_nonneg (block u x)]

theorem contract_polar_kernel (u : Bonds) (x : H) :
    polarModulus u x = 0 ↔ block u x = 0 := by
  rw [← norm_eq_zero,contract_polar_modulus_norm, norm_eq_zero]

theorem contract_polar_range_wellDefined (u : Bonds) (x y : H)
    (h : polarModulus u x = polarModulus u y) : block u x = block u y := by
  have hz : polarModulus u (x-y)=0 := by rw [map_sub,h,sub_self]
  have hb := (contract_polar_kernel u (x-y)).mp hz
  rw [map_sub,sub_eq_zero] at hb
  exact hb

/-- Construct the isometric range prescription, before extension to
the closure and by zero on the orthogonal complement. -/
def polarRangeMap (u : Bonds) :
    LinearMap.range (polarModulus u).toLinearMap →ₗ[ℂ] H where
  toFun y := block u (Classical.choose y.property)
  map_add' y z := by
    have hy := Classical.choose_spec y.property
    have hz := Classical.choose_spec z.property
    have hsum := Classical.choose_spec (y+z).property
    rw [← map_add]
    apply contract_polar_range_wellDefined u
    change polarModulus u (Classical.choose (y+z).property) =
      polarModulus u (Classical.choose y.property + Classical.choose z.property)
    rw [map_add]
    exact hsum.trans (congrArg₂ (· + ·) hy hz).symm
  map_smul' c y := by
    have hy := Classical.choose_spec y.property
    have hc := Classical.choose_spec (c • y).property
    rw [← map_smul]
    apply contract_polar_range_wellDefined u
    change polarModulus u (Classical.choose (c • y).property) =
      polarModulus u (c • Classical.choose y.property)
    rw [map_smul]
    exact hc.trans (congrArg (fun z : H => c • z) hy).symm

theorem contract_polar_range_map_apply (u : Bonds) (x : H) :
    polarRangeMap u ⟨polarModulus u x,⟨x,rfl⟩⟩ = block u x := by
  apply contract_polar_range_wellDefined u
  exact Classical.choose_spec (show polarModulus u x ∈
    LinearMap.range (polarModulus u).toLinearMap from ⟨x,rfl⟩)

theorem contract_polar_range_map_norm (u : Bonds)
    (y : LinearMap.range (polarModulus u).toLinearMap) :
    ‖polarRangeMap u y‖ = ‖y‖ := by
  change ‖block u (Classical.choose y.property)‖ = ‖(y:H)‖
  rw [← contract_polar_modulus_norm u]
  exact congrArg norm (Classical.choose_spec y.property)


end UniformLanczos.KreinExactContract
#print axioms UniformLanczos.KreinExactContract.actual_curvature_fourfold
#print axioms UniformLanczos.KreinExactContract.actual_parity_conjugation

#print axioms UniformLanczos.KreinExactContract.exponential_identification
#print axioms UniformLanczos.KreinExactContract.symmetry_identification
#print axioms UniformLanczos.KreinExactContract.geodesic_algebraic_core
#print axioms UniformLanczos.KreinExactContract.contract_metric_diagonal_even
#print axioms UniformLanczos.KreinExactContract.contract_exponential_spectrum_even
#print axioms UniformLanczos.KreinExactContract.symmetry_anticommutes_generator
#print axioms UniformLanczos.KreinExactContract.contract_tangent_square
#print axioms UniformLanczos.KreinExactContract.contract_curvature_general
#print axioms UniformLanczos.KreinExactContract.singleBond_action
#print axioms UniformLanczos.KreinExactContract.adjacent_bond_double_commutator
#print axioms M12KreinExponential.semiconj_tsum_compat

#print axioms UniformLanczos.KreinExactContract.contract_curvature_witness
#print axioms UniformLanczos.KreinExactContract.contract_tangent_nonzero
#print axioms UniformLanczos.KreinExactContract.contract_curvature_complete

#print axioms UniformLanczos.KreinExactContract.contract_symmetry_derivative
#print axioms UniformLanczos.KreinExactContract.contract_symmetry_second_derivative
#print axioms UniformLanczos.KreinExactContract.contract_geodesic_assembly

#print axioms UniformLanczos.KreinExactContract.contract_spectral_reciprocity

#print axioms UniformLanczos.KreinExactContract.contract_scaled_spectral_endpoint
#print axioms UniformLanczos.KreinExactContract.contract_exponential_cfc
#print axioms UniformLanczos.KreinExactContract.contract_exponential_norm
#print axioms UniformLanczos.KreinExactContract.contract_geodesic_complete

#print axioms UniformLanczos.KreinExactContract.contract_gaussian_ratio
#print axioms UniformLanczos.KreinExactContract.contract_even_apply
#print axioms UniformLanczos.KreinExactContract.contract_odd_apply
#print axioms UniformLanczos.KreinExactContract.contract_projection_algebra
#print axioms UniformLanczos.KreinExactContract.contract_even_selfAdjoint
#print axioms UniformLanczos.KreinExactContract.contract_odd_selfAdjoint
#print axioms UniformLanczos.KreinExactContract.contract_J_switch
#print axioms UniformLanczos.KreinExactContract.contract_block_reconstruction

#print axioms UniformLanczos.KreinExactContract.contract_block_support
#print axioms UniformLanczos.KreinExactContract.contract_block_square
#print axioms UniformLanczos.KreinExactContract.contract_generator_square

#print axioms UniformLanczos.KreinExactContract.contract_J_even
#print axioms UniformLanczos.KreinExactContract.contract_J_block
#print axioms UniformLanczos.KreinExactContract.contract_J2_even
#print axioms UniformLanczos.KreinExactContract.contract_block_modulus_support
#print axioms UniformLanczos.KreinExactContract.contract_even_fixed
#print axioms UniformLanczos.KreinExactContract.contract_even_power
#print axioms UniformLanczos.KreinExactContract.contract_odd_power

#print axioms UniformLanczos.KreinExactContract.contract_odd_fixed
#print axioms UniformLanczos.KreinExactContract.contract_fixed_transport

#print axioms UniformLanczos.KreinExactContract.contract_interval_radius
#print axioms UniformLanczos.KreinExactContract.contract_angular_scalar
#print axioms UniformLanczos.KreinExactContract.contract_angular_radius

#print axioms UniformLanczos.KreinExactContract.contract_gaussian_scaled_error
#print axioms UniformLanczos.KreinExactContract.contract_gaussian_scaled_bound
#print axioms UniformLanczos.KreinExactContract.contract_gaussian_uniform_from_scalar

#print axioms UniformLanczos.KreinExactContract.contract_actual_bond_nonpositive
#print axioms UniformLanczos.KreinExactContract.contract_actual_negative_row
#print axioms UniformLanczos.KreinExactContract.contract_actual_negative_basis
#print axioms UniformLanczos.KreinExactContract.contract_actual_zero_spectrum

#print axioms UniformLanczos.KreinExactContract.contract_polar_modulus
#print axioms UniformLanczos.KreinExactContract.contract_polar_modulus_norm
#print axioms UniformLanczos.KreinExactContract.contract_polar_kernel
#print axioms UniformLanczos.KreinExactContract.contract_polar_range_wellDefined
#print axioms UniformLanczos.KreinExactContract.contract_polar_range_map_apply
#print axioms UniformLanczos.KreinExactContract.contract_polar_range_map_norm
