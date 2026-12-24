import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Basic


/-!
M15 (502 pp.), Theorem 17.19, pp. 453–454. Metric-order part.
The chronological and causal relations are the inequalities used in the
manuscript (2021). Their identification with Lorentzian curves is separate.
No compactification, smooth null hypersurface or null-geodesic claim is made.
-/
namespace M15.AchronalGraph
open Set Real

variable {X : Type*} [MetricSpace X]

def chronological (u v : ℝ × X) : Prop := dist u.2 v.2 < v.1 - u.1

def causal (u v : ℝ × X) : Prop := dist u.2 v.2 ≤ v.1 - u.1

def achronal (A : Set (ℝ × X)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, ¬ chronological u v

def distanceGraph (p : X) : Set (ℝ × X) := {z | z.1 = dist p z.2}

-- (2021): the order characterization of achronality.
theorem achronal_iff (A : Set (ℝ × X)) :
    achronal A ↔ ∀ u ∈ A, ∀ v ∈ A, |v.1-u.1| ≤ dist u.2 v.2 := by
  constructor
  · intro h u hu v hv
    have h1 := le_of_not_gt (h u hu v hv)
    have h2 := le_of_not_gt (h v hv u hu)
    change v.1 - u.1 ≤ dist u.2 v.2 at h1
    change u.1 - v.1 ≤ dist v.2 u.2 at h2
    rw [dist_comm v.2 u.2] at h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro h u hu v hv hc
    exact (not_lt_of_ge (abs_le.mp (h u hu v hv)).2) hc

-- (2022): the scalar antipodal identity in the round-distance formula.
theorem antipodal_arccos (z : ℝ) :
    Real.arccos z + Real.arccos (-z) = Real.pi := by
  rw [Real.arccos_neg]
  ring

-- (2023): reverse triangle inequality for arbitrary points.
theorem distance_lipschitz (p x y : X) :
    |dist p x - dist p y| ≤ dist x y := by
  have h1 := dist_triangle p x y
  have h2 := dist_triangle p y x
  rw [dist_comm y x] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem graph_achronal (p : X) : achronal (distanceGraph p) := by
  rw [achronal_iff]
  intro u hu v hv
  change u.1 = dist p u.2 at hu
  change v.1 = dist p v.2 at hv
  rw [hu,hv,abs_sub_comm]
  exact distance_lipschitz p u.2 v.2

variable (p q : X) (T : ℝ)
variable (hopp : ∀ x : X, dist p x + dist q x = T)

include hopp in
theorem node_distance : dist p q = T := by
  simpa using hopp q

include hopp in
theorem graph_nodes : (0,p) ∈ distanceGraph p ∧ (T,q) ∈ distanceGraph p := by
  constructor
  · simp [distanceGraph]
  · exact (node_distance p q T hopp).symm

-- (2020): every achronal competitor, without regularity hypotheses.
include hopp in
theorem forced_graph (A : Set (ℝ × X)) (hA : achronal A)
    (hp : (0,p) ∈ A) (hq : (T,q) ∈ A) :
    A ⊆ distanceGraph p := by
  intro z hz
  have hb := (achronal_iff A).mp hA
  have h1 := (abs_le.mp (hb (0,p) hp z hz)).2
  have h2 := (abs_le.mp (hb z hz (T,q) hq)).2
  change z.1 - 0 ≤ dist p z.2 at h1
  change T - z.1 ≤ dist z.2 q at h2
  rw [dist_comm z.2 q] at h2
  change z.1 = dist p z.2
  linarith [hopp z.2]

include hopp in
theorem graph_greatest :
    IsGreatest {A : Set (ℝ × X) | achronal A ∧ (0,p) ∈ A ∧ (T,q) ∈ A}
      (distanceGraph p) := by
  refine ⟨⟨graph_achronal p, graph_nodes p q T hopp⟩, ?_⟩
  intro A hA
  exact forced_graph p q T hopp A hA.1 hA.2.1 hA.2.2

-- (2024): equality with the metric-order causal interval.
include hopp in
theorem graph_diamond :
    distanceGraph p = {z : ℝ × X | causal (0,p) z ∧ causal z (T,q)} := by
  ext z
  change z.1 = dist p z.2 ↔
    dist p z.2 ≤ z.1 - 0 ∧ dist z.2 q ≤ T - z.1
  rw [dist_comm z.2 q]
  constructor
  · intro hz
    constructor <;> linarith [hopp z.2]
  · intro h
    linarith [h.1,h.2,hopp z.2]

-- Graph projection and its continuous inverse, for any metric space.
noncomputable def graphHomeomorph (p : X) : X ≃ₜ distanceGraph p where
  toFun x := ⟨(dist p x,x), rfl⟩
  invFun z := z.val.2
  left_inv := fun _ => rfl
  right_inv z := by
    apply Subtype.ext
    exact Prod.ext z.property.symm rfl
  continuous_toFun := (continuous_const.dist continuous_id).prodMk continuous_id |>.subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

-- The next positive-time lift at the same spatial point breaks achronality.
theorem successive_lobes_not_achronal (hT : 0 < T)
    (A : Set (ℝ × X)) (hp : (0,p) ∈ A) (hpnext : (2*T,p) ∈ A) :
    ¬ achronal A := by
  intro h
  apply h (0,p) hp (2*T,p) hpnext
  change dist p p < 2*T-0
  rw [dist_self]
  linarith

#print axioms achronal_iff
#print axioms antipodal_arccos
#print axioms distance_lipschitz
#print axioms graph_achronal
#print axioms node_distance
#print axioms graph_nodes
#print axioms forced_graph
#print axioms graph_greatest
#print axioms graph_diamond
#print axioms graphHomeomorph
#print axioms successive_lobes_not_achronal
end M15.AchronalGraph

/-!
M15 (502 pp.): equation (730), and revised (2081), (2083).
The cited elliptic normalization / overlap integral is not proved here:
the scalar bridge starts from its already stated equality. C_D and Theta_D
are defined from the printed dimension parameter; D is arbitrary real > 2.
-/
namespace M15.PhaseNormalization
open Real
noncomputable def CD (D : ℝ) : ℝ := √(2*(D-1)/(D-2))
noncomputable def thetaD (D : ℝ) : ℝ := π*(D-2)/(2*(D-1))

theorem CD_pos {D : ℝ} (hD : 2 < D) : 0 < CD D := by
  unfold CD
  apply Real.sqrt_pos.2
  exact div_pos (by linarith) (by linarith)

theorem CD_sq {D : ℝ} (hD : 2 < D) : CD D ^ 2 = 2*(D-1)/(D-2) := by
  unfold CD
  exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem phase_eq {D : ℝ} (hD : 2 < D) : π / CD D ^ 2 = thetaD D := by
  rw [CD_sq hD]
  unfold thetaD
  field_simp

-- (730), equality between the printed reciprocal and two square roots.
theorem ratio_eq {D : ℝ} (hD : 2 < D) :
    √((D-2)/(2*(D-1))) = 1/CD D ∧ 1/CD D = √(thetaD D/π) := by
  have h1 : 0 < D-2 := by linarith
  have h2 : 0 < 2*(D-1) := by linarith
  have hb : 0 < CD D := CD_pos hD
  have he : (1/CD D)^2 = (D-2)/(2*(D-1)) := by
    rw [div_pow, one_pow, CD_sq hD]
    field_simp
  have hs : 0 ≤ (D-2)/(2*(D-1)) := div_nonneg h1.le h2.le
  have hh : √((D-2)/(2*(D-1))) = 1/CD D := by
    rw [← he, Real.sqrt_sq (by positivity)]
  refine ⟨hh, ?_⟩
  have ht : thetaD D / π = (D-2)/(2*(D-1)) := by
    unfold thetaD
    field_simp
    ring
  rw [ht,hh]

theorem dimension_six : CD 6 = √(5/2) ∧ thetaD 6 = 2*π/5 := by
  norm_num [CD,thetaD]
  ring

theorem phase_six_iff {D : ℝ} (hD : 2 < D) :
    thetaD D = 2*π/5 ↔ D=6 := by
  constructor
  · intro h
    have hp := Real.pi_pos
    unfold thetaD at h
    have h2 : 0 < 2*(D-1) := by linarith
    rw [div_eq_iff (ne_of_gt h2)] at h
    have hh : π*(D-6) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt hp))
  · intro h
    rw [h,(dimension_six).2]

-- The added third representation in (2081): exact coefficient identity.
theorem three_coefficients :
    √(2*π/5) = √π / CD 6 ∧ √π / CD 6 = √(thetaD 6) := by
  have hd : 0 < CD 6 := CD_pos (by norm_num)
  have h : (√π / CD 6)^2 = thetaD 6 := by
    rw [div_pow,Real.sq_sqrt Real.pi_pos.le,phase_eq (by norm_num : (2:ℝ)<6)]
  have he : √(thetaD 6) = √π/CD 6 := by
    rw [← h, Real.sqrt_sq (by positivity)]
  rw [(dimension_six).2] at he
  refine ⟨he, ?_⟩
  rw [(dimension_six).2]
  exact he.symm

-- (2081): transfer of the previous integral identity to all three forms.
theorem overlap_three_forms (T b' Z : ℝ) (h : T = √(2*π/5)*b'*Z) :
    T = √(2*π/5)*b'*Z ∧ T = √π/CD 6*b'*Z ∧ T = √(thetaD 6)*b'*Z := by
  exact ⟨h,by rw [← three_coefficients.1]; exact h,
    by rw [← three_coefficients.2,← three_coefficients.1]; exact h⟩

-- (2083), coefficient bridge, with the paper’s b > 0 hypothesis not needed for this coefficient identity.
theorem amplitude_coefficients (A b : ℝ) :
    √(5/(2*π))*(A/b) = CD 6/√π*(A/b) := by
  congr 1
  rw [(dimension_six).1, ← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 5/2)]
  congr 1
  ring

#print axioms CD_pos
#print axioms CD_sq
#print axioms phase_eq
#print axioms ratio_eq
#print axioms dimension_six
#print axioms phase_six_iff
#print axioms three_coefficients
#print axioms overlap_three_forms
#print axioms amplitude_coefficients
end M15.PhaseNormalization
