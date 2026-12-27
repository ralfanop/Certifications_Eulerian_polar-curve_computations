import M15_V607O_CoreResummation
import M15_V607Q_ActualResolvent

/-! Fixed-order entire-cover estimates without division near poles.
The homogeneous coordinates AB, A² and B² have fixed Cauchy arrays.
Both reciprocal scalar ratios and the Green numerator use these same
coordinates; the estimates remain meaningful at zeros of AB. -/
noncomputable section
set_option maxHeartbeats 900000
open Set Filter Topology Complex Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def homogeneousD (ζ : ℂ) : ℂ := g.centerA c ζ*g.centerB c ζ
def homogeneousE (ζ : ℂ) : ℂ := (g.centerA c ζ)^2
def homogeneousO (ζ : ℂ) : ℂ := (g.centerB c ζ)^2

theorem homogeneousD_entire : Differentiable ℂ (g.homogeneousD c) :=
  (g.centerA_entire_diff c).mul (g.centerB_entire_diff c)

theorem homogeneousE_entire : Differentiable ℂ (g.homogeneousE c) :=
  (g.centerA_entire_diff c).pow 2

theorem homogeneousO_entire : Differentiable ℂ (g.homogeneousO c) :=
  (g.centerB_entire_diff c).pow 2

def homogeneousDsum (ζ : ℂ) (N : ℕ) : ℂ := entirePartialSum (g.homogeneousD c) ζ N
def homogeneousEsum (ζ : ℂ) (N : ℕ) : ℂ := entirePartialSum (g.homogeneousE c) ζ N
def homogeneousOsum (ζ : ℂ) (N : ℕ) : ℂ := entirePartialSum (g.homogeneousO c) ζ N

def homogeneousEnvelope (ζ : ℂ) : ℝ :=
  max (entireCauchyEnvelope (g.homogeneousD c) ζ)
    (max (entireCauchyEnvelope (g.homogeneousE c) ζ)
      (entireCauchyEnvelope (g.homogeneousO c) ζ))

theorem homogeneousEnvelope_pos (ζ : ℂ) : 0<g.homogeneousEnvelope c ζ :=
  (entireCauchyEnvelope_pos _ _).trans_le (le_max_left _ _)

theorem homogeneous_exact_bound (ζ : ℂ) :
    ‖g.homogeneousD c ζ‖≤2*g.homogeneousEnvelope c ζ ∧
    ‖g.homogeneousE c ζ‖≤2*g.homogeneousEnvelope c ζ ∧
    ‖g.homogeneousO c ζ‖≤2*g.homogeneousEnvelope c ζ := by
  have H (F : ℂ→ℂ) (hF : Differentiable ℂ F)
      (h : entireCauchyEnvelope F ζ≤g.homogeneousEnvelope c ζ) :
      ‖F ζ‖≤2*g.homogeneousEnvelope c ζ := by
    have h' := entirePartialSum_error hF ζ 0
    simp only [entirePartialSum,Finset.range_zero,Finset.sum_empty,sub_zero,
      entireCauchyError,pow_zero,mul_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  exact ⟨H _ (g.homogeneousD_entire c) (le_max_left _ _),
    H _ (g.homogeneousE_entire c) ((le_max_left _ _).trans (le_max_right _ _)),
    H _ (g.homogeneousO_entire c) ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem homogeneous_fixed_error (ζ : ℂ) (N : ℕ) :
    let E := 2*g.homogeneousEnvelope c ζ*(1/2:ℝ)^N
    ‖g.homogeneousD c ζ-g.homogeneousDsum c ζ N‖≤E ∧
    ‖g.homogeneousE c ζ-g.homogeneousEsum c ζ N‖≤E ∧
    ‖g.homogeneousO c ζ-g.homogeneousOsum c ζ N‖≤E := by
  dsimp only
  have H (F : ℂ→ℂ) (hF : Differentiable ℂ F)
      (h : entireCauchyEnvelope F ζ≤g.homogeneousEnvelope c ζ) :
      ‖F ζ-entirePartialSum F ζ N‖≤2*g.homogeneousEnvelope c ζ*(1/2:ℝ)^N :=
    (entirePartialSum_error hF ζ N).trans
       (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity))
  exact ⟨H _ (g.homogeneousD_entire c) (le_max_left _ _),
    H _ (g.homogeneousE_entire c) ((le_max_left _ _).trans (le_max_right _ _)),
    H _ (g.homogeneousO_entire c) ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem homogeneous_regular_identity (ζ : ℂ) (hw : g.W c ζ≠0) :
    g.homogeneousD c ζ*g.impedance c ζ=g.homogeneousO c ζ ∧
    g.homogeneousD c ζ*g.admittance c ζ=g.homogeneousE c ζ := by
  obtain ⟨ha,hb⟩ := g.center_ne_of_W c hw
  constructor <;> simp only [homogeneousD,homogeneousE,homogeneousO,impedance,admittance] <;>
    field_simp [ha,hb] <;> ring

theorem homogeneous_pair_residual (ζ : ℂ) (hw : g.W c ζ≠0) (N : ℕ) :
    let E := 2*g.homogeneousEnvelope c ζ*(1/2:ℝ)^N
    ‖g.homogeneousDsum c ζ N*g.impedance c ζ-g.homogeneousOsum c ζ N‖≤
      E*(1+‖g.impedance c ζ‖) ∧
    ‖g.homogeneousDsum c ζ N*g.admittance c ζ-g.homogeneousEsum c ζ N‖≤
      E*(1+‖g.admittance c ζ‖) := by
  dsimp only
  obtain ⟨hd,he,ho⟩ := g.homogeneous_fixed_error c ζ N
  obtain ⟨hi,hj⟩ := g.homogeneous_regular_identity c ζ hw
  have H (D d A a f : ℂ) (E : ℝ) (hD : ‖D-d‖≤E) (hA : ‖A-a‖≤E) (hf : D*f=A) :
      ‖d*f-a‖≤E*(1+‖f‖) := by
    rw [show d*f-a=(d-D)*f+(A-a) by rw [← hf]; ring]
    exact (norm_add_le _ _).trans ((by
      rw [norm_mul,norm_sub_rev d D]
      exact add_le_add (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hA :
      ‖(d-D)*f‖+‖A-a‖≤E*‖f‖+E).trans_eq (by ring))
  exact ⟨H _ _ _ _ _ _ hd ho hi,H _ _ _ _ _ _ hd he hj⟩

end M15.Normalized.ComplexGeometry.LogGeometry
