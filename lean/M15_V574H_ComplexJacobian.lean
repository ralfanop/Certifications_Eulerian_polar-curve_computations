import M15_V574H_ComplexGeometry
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Complex proper-distance Jacobian and exact local pullback of the
Schrödinger equation. The branch picked on the real line is positive. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry

def jacDomain (k : ℝ) (n : ℕ) : Set ℂ :=
    regular k n ∩ (S k n) ⁻¹' Complex.slitPlane

def J (k : ℝ) (n : ℕ) (z : ℂ) : ℂ := S k n z ^ (1/2:ℂ)

theorem jacDomain_open (k : ℝ) (n : ℕ) : IsOpen (jacDomain k n) :=
  (regular_open k n).inter (Complex.isOpen_slitPlane.preimage (S_entire k n).continuous)

theorem jacDomain_real (k : ℝ) (n : ℕ) (u : ℝ) : (u:ℂ) ∈ jacDomain k n := by
  refine ⟨real_regular k n u, ?_⟩
  change S k n u ∈ Complex.slitPlane
  rw [S_real,Complex.ofReal_mem_slitPlane]
  positivity

theorem J_sq (k : ℝ) (n : ℕ) (z : ℂ) : J k n z ^ 2 = S k n z := by
  rw [J, ← Complex.cpow_nat_mul]
  norm_num

theorem J_ne (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ jacDomain k n) : J k n z ≠ 0 := by
  intro h
  have hs := J_sq k n z
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at hs
  exact hz.1.2 hs.symm

theorem J_analytic (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ jacDomain k n) :
    AnalyticAt ℂ (J k n) z := by
  have hN : ∀ᶠ w in 𝓝 z, w ∈ jacDomain k n := (jacDomain_open k n).mem_nhds hz
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hN] with w hw
  unfold J
  exact ((S_entire k n w).cpow_const hw.2)

theorem J_real (k : ℝ) (n : ℕ) (u : ℝ) :
    J k n u = ((Real.sqrt (1+hp k n u ^ 2)):ℂ) := by
  rw [J,S_real,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
  norm_num

theorem normalizedJ_real (n : ℕ) (u : ℝ) :
    J (scale n) n u = ((normalizedGenerator n).D u : ℂ) := J_real (scale n) n u

theorem S_deriv (k : ℝ) (n : ℕ) (z : ℂ) :
    HasDerivAt (S k n) (2 * H1 k n z * H2 k n z) z := by
  convert ((H1_entire k n z).hasDerivAt.pow 2).const_add 1 using 1
  simp [S,H2]

theorem J_deriv_identity (k : ℝ) (n : ℕ) {z : ℂ} (hz : z ∈ jacDomain k n) :
    J k n z * deriv (J k n) z = H1 k n z * H2 k n z := by
  have h := ((J_analytic k n hz).differentiableAt.hasDerivAt.pow 2)
  have h' : HasDerivAt (S k n) (2*J k n z * deriv (J k n) z) z := by
    convert h using 1
    · exact funext (fun w => (J_sq k n w).symm)
    · ring
  have hh := h'.unique (S_deriv k n z)
  linear_combination hh / 2

def spatialDeriv (k : ℝ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
    deriv f z / J k n z

theorem spatialDeriv_analytic (k : ℝ) (n : ℕ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : z ∈ jacDomain k n) :
    AnalyticAt ℂ (spatialDeriv k n f) z :=
  hf.deriv.div (J_analytic k n hz) (J_ne k n hz)

theorem spatialDeriv_twice (k : ℝ) (n : ℕ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : z ∈ jacDomain k n) :
    spatialDeriv k n (spatialDeriv k n f) z =
    deriv (deriv f) z / S k n z -
      deriv f z * (H1 k n z * H2 k n z) / S k n z^2 := by
  have hd := hf.deriv.differentiableAt.hasDerivAt.div
    (J_analytic k n hz).differentiableAt.hasDerivAt (J_ne k n hz)
  unfold spatialDeriv
  rw [hd.deriv, ← J_sq k n z, ← J_deriv_identity k n hz]
  field_simp [J_ne k n hz]
  ring

theorem exact_pullback (k : ℝ) (n : ℕ) (c q : ℂ) {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hz : z ∈ jacDomain k n) :
    - spatialDeriv k n (spatialDeriv k n f) z + P k n c z * f z = q^2*f z ↔
    deriv (deriv f) z -
       H1 k n z * H2 k n z / S k n z * deriv f z =
       S k n z * (P k n c z-q^2)*f z := by
  rw [spatialDeriv_twice k n hf hz]
  constructor <;> intro hh
  · field_simp [hz.1.2] at hh ⊢
    apply mul_left_cancel₀ hz.1.2
    linear_combination -hh
  · field_simp [hz.1.2] at hh ⊢
    linear_combination -S k n z * hh

end M15.Normalized.ComplexGeometry
