import UniformLanczos.ActualInfiniteJetHolomorphy20261208
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000
noncomputable section
open Set Filter spectrum
open scoped Topology
open M12BilateralJacobi M12JacobiPropagation M12GeneralContourComposition
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ResolventChainLocalization20261129
open UniformLanczos.ActualInfiniteJetHolomorphy20261208
namespace UniformLanczos.ActualFrozenHolomorphicDomain20261208

/-- The natural exterior of the frozen spectral band. -/
def frozenDomain (x : ℝ) : Set ℂ :=
  ((fun y : ℝ => (y:ℂ)) '' Icc (-2*x) (2*x))ᶜ

theorem frozen_domain_open (x : ℝ) : IsOpen (frozenDomain x) :=
  (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

/-- The constant-bond specialization has norm at most 2x, rather
than the coarser global bound 1 for the entire bond family. -/
theorem frozen_norm_le (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2) :
    ‖J (frozenBonds x hx hx2)‖ ≤ 2*x := by
  have hw : weight (frozenBonds x hx hx2) = (x:ℂ) • (1:Op) := by
    ext v m
    rfl
  have hb : ‖weight (frozenBonds x hx hx2)‖ ≤ x := by
    rw [hw,norm_smul,Complex.norm_real,Real.norm_of_nonneg hx]
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le : ‖(1:Op)‖ ≤ 1) hx)
  unfold J
  calc
    _ ≤ ‖weight (frozenBonds x hx hx2)*shift (-1)‖ +
          ‖shift 1*weight (frozenBonds x hx hx2)‖ := norm_add_le _ _
    _ ≤ ‖weight (frozenBonds x hx hx2)‖*‖shift (-1)‖ +
          ‖shift 1‖*‖weight (frozenBonds x hx hx2)‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ x*1+1*x := add_le_add
      (mul_le_mul hb (shift_norm_le (-1)) (norm_nonneg _) hx)
      (mul_le_mul (shift_norm_le 1) hb (norm_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Only spectral inclusion is needed. Use Mathlib's reality and
norm bounds for self-adjoint spectra; no classical theorem is repeated. -/
theorem frozen_spectrum_subset (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2) :
    spectrum ℂ (J (frozenBonds x hx hx2)) ⊆
      (fun y : ℝ => (y:ℂ)) '' Icc (-2*x) (2*x) := by
  intro z hz
  have hreal := (J_selfAdjoint (frozenBonds x hx hx2)).mem_spectrum_eq_re hz
  have hn : ‖z‖ ≤ 2*x := by
    calc
      ‖z‖ ≤ ‖J (frozenBonds x hx hx2)‖ * ‖(1 : Op)‖ :=
        spectrum.norm_le_norm_mul_of_mem hz
      _ ≤ ‖J (frozenBonds x hx hx2)‖ * 1 :=
        mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.norm_id_le : ‖(1 : Op)‖ ≤ 1) (norm_nonneg _)
      _ = ‖J (frozenBonds x hx hx2)‖ := mul_one _
      _ ≤ 2*x := frozen_norm_le x hx hx2
  have hnr : |z.re| ≤ 2*x := by
    calc
      _ ≤ ‖z‖ := Complex.abs_re_le_norm z
      _ ≤ _ := hn
  refine ⟨z.re,?_,hreal.symm⟩
  have h := abs_le.mp hnr
  exact ⟨by linarith [h.1],h.2⟩

theorem frozen_domain_resolvent (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) :
    z ∈ resolventSet ℂ (J (frozenBonds x hx hx2)) := by
  by_contra h
  exact hz (frozen_spectrum_subset x hx hx2 h)

theorem frozen_domain_avoids_symbol (x : ℝ) (hx : 0 ≤ x)
    (z : ℂ) (hz : z ∈ frozenDomain x) (t : ℝ) :
    z ≠ ((2*x*Real.cos t:ℝ):ℂ) := by
  intro he
  apply hz
  refine ⟨2*x*Real.cos t,?_,he.symm⟩
  have h : |2*x*Real.cos t| ≤ 2*x := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*x)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (by positivity : 0 ≤ 2*x)
  have hh := abs_le.mp h
  exact ⟨by linarith [hh.1],hh.2⟩

/-- Transport the existing resolvent holomorphy theorem through the
literal Fourier-kernel identity, using the actual entry functional. -/
theorem frozen_kernel_holomorphic (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (i j : ℤ) :
    DifferentiableOn ℂ (fun z => frozenKernel x z i j) (frozenDomain x) := by
  have h : DifferentiableOn ℂ
      (fun z => entry (resolvent (J (frozenBonds x hx hx2)) z) i j)
      (frozenDomain x) := by
    intro z hz
    have ha := actual_resolvent_holomorphic (J (frozenBonds x hx hx2)) z
      (frozen_domain_resolvent x hx hx2 z hz)
    have he := ((entryMap i j).analyticAt _).comp ha
    simpa only [Function.comp_def,entryMap_apply] using he.differentiableAt.differentiableWithinAt
  exact h.congr (fun z hz =>
    frozen_kernel_actual_inverse x hx hx2 z
      (frozen_domain_avoids_symbol x hx z hz)
      (frozen_domain_resolvent x hx hx2 z hz) i j)

/-- A uniform resolvent bound in a neighborhood of each point of the
exterior, obtained by continuity of the actual operator inverse.
The constants in the subsequent lattice estimates are independent of
the lattice indices and of the spectral variable in this neighborhood. -/
theorem frozen_local_decay (x : ℝ) (hx : 0 ≤ x) (hx2 : x ≤ 1/2)
    (z : ℂ) (hz : z ∈ frozenDomain x) :
    ∃ (U : Set ℂ) (A c : ℝ),
      IsOpen U ∧ z ∈ U ∧ U ⊆ frozenDomain x ∧ 0 ≤ A ∧ 0 < c ∧
      (∀ w ∈ U, ∀ i m, ‖frozenKernel x w i m‖ ≤ A*Real.exp (-c*d i m)) := by
  let T := J (frozenBonds x hx hx2)
  let C : ℝ := ‖resolvent T z‖+1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlt : ‖resolvent T z‖ < C := by dsimp [C]; linarith
  have hcont : ContinuousAt (fun w : ℂ => ‖resolvent T w‖) z :=
    (actual_resolvent_holomorphic T z
      (frozen_domain_resolvent x hx hx2 z hz)).continuousAt.norm
  have hbound : {w : ℂ | ‖resolvent T w‖ < C} ∈ 𝓝 z :=
    hcont (Iio_mem_nhds hlt)
  have hn : frozenDomain x ∩ {w : ℂ | ‖resolvent T w‖ < C} ∈ 𝓝 z :=
    Filter.inter_mem ((frozen_domain_open x).mem_nhds hz) hbound
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨c,hc,hdec⟩ := literal_frozen_uniform_decay C hC
  refine ⟨Metric.ball z r,2*C,c,Metric.isOpen_ball,Metric.mem_ball_self hr,
    fun w hw => (hsub hw).1,by positivity,hc,?_⟩
  intro w hw i m
  have hwdom := (hsub hw).1
  have hwn : ‖resolvent T w‖ < C := (hsub hw).2
  exact hdec x hx hx2 w (frozen_domain_avoids_symbol x hx w hwdom)
    (frozen_domain_resolvent x hx hx2 w hwdom) hwn.le i m

/-- All local hypotheses of the actual infinite-jet holomorphy theorem
are discharged for the frozen Jacobi operator. -/
theorem actual_resolvent_jet_holomorphic (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2) (q : ℕ) (i j : ℤ) :
    DifferentiableOn ℂ (fun z => resolventJet b a z q i j)
      (frozenDomain (b 0 a)) := by
  have h := actual_jet_holomorphic_local b a (frozenDomain (b 0 a)) (by
    intro z hz
    obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ :=
      frozen_local_decay (b 0 a) h0 h1 z hz
    exact ⟨U,A,c,hU,hzU,hA,hc,hK,fun i j =>
      (frozen_kernel_holomorphic (b 0 a) h0 h1 i j).mono hsub⟩) q i j
  exact fun z hz => (h z hz).differentiableWithinAt

/-- At every spectral point of the exterior, the actual insertion
series has summable norms, at every finite pair of orders. -/
theorem actual_resolvent_insertion_summable (b : Profiles) (a : ℝ)
    (h0 : 0 ≤ b 0 a) (h1 : b 0 a ≤ 1/2) (p k : ℕ) (i j : ℤ)
    (z : ℂ) (hz : z ∈ frozenDomain (b 0 a)) :
    Summable (fun m : ℤ => ‖frozenKernel (b 0 a) z i m *
      ((bondJet b a k m:ℂ)*resolventJet b a z p (m-1) j +
       (bondJet b a k (m+1):ℂ)*resolventJet b a z p (m+1) j)‖) := by
  obtain ⟨U,A,c,hU,hzU,hsub,hA,hc,hK⟩ :=
    frozen_local_decay (b 0 a) h0 h1 z hz
  exact insertion_absolutely_summable b a U A c hA hc hK p k i j z hzU

end UniformLanczos.ActualFrozenHolomorphicDomain20261208

#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_domain_open
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_norm_le
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_spectrum_subset
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_domain_resolvent
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_domain_avoids_symbol
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_kernel_holomorphic
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.frozen_local_decay
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.actual_resolvent_jet_holomorphic
#print axioms UniformLanczos.ActualFrozenHolomorphicDomain20261208.actual_resolvent_insertion_summable
