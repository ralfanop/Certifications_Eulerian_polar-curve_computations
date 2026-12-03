import Bridge.Saddle.Corollary
import UniformLanczos.Lemma56

noncomputable section
open Complex Set
open UniformLanczos.Lemma56
namespace EulerianBridge.Saddle.ActualSaddleLogDerivative20261203

/-- Exact Fourier ratio for the actual logarithmic derivative on the
open support. No saddlepoint error estimate is a hypothesis. -/
theorem literal_log_derivative_ratio (M : ℕ) (hM : 4≤M) {x e : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) (he : 0<e) :
    Ir (UL.Ip x) M e 0 ≠ 0 ∧
    ((deriv (φM M) x:ℝ):ℂ) =
      (UL.Ip x:ℂ)+(e:ℂ)*Ir (UL.Ip x) M e 1/Ir (UL.Ip x) M e 0 := by
  let s := UL.Ip x
  have hw : 0<w M ((M:ℝ)*x) := w_scaled_pos (by omega : 2≤M) hx
  have hwc : ((w M ((M:ℝ)*x):ℝ):ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  obtain ⟨h0,h1,_⟩ := w_repr hM (Lp_Ip' hx) he
  have hI : Ir s M e 0 ≠ 0 := by
    intro hz
    change Ir (UL.Ip x) M e 0=0 at hz
    rw [hz,mul_zero,mul_zero] at h0
    exact hwc h0
  refine ⟨hI,?_⟩
  have hφ := (hasDerivAt_φM hM hw).deriv
  rw [hφ]
  push_cast
  rw [← neg_div]
  change -((deriv (w M) ((M:ℝ)*x):ℝ):ℂ)/((w M ((M:ℝ)*x):ℝ):ℂ) =
    (s:ℂ)+(e:ℂ)*Ir s M e 1/Ir s M e 0
  apply (div_eq_iff hwc).2
  rw [h0,h1]
  have hec : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  field_simp [hI,hec]
  <;> ring

def normalizer (s : ℝ) : ℝ := Real.sqrt (2*Real.pi/κ 2 s)

def evenMoment (s : ℝ) (M : ℕ) (e : ℝ) : ℂ :=
  Ir s M e 0/(normalizer s:ℂ)

def oddMoment (s : ℝ) (M : ℕ) (e : ℝ) : ℂ :=
  Ir s M e 1/((e:ℂ)*(normalizer s:ℂ))

theorem normalized_log_derivative_ratio (M : ℕ) (hM : 4≤M) {x e : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) (he : 0<e) :
    evenMoment (UL.Ip x) M e ≠ 0 ∧
    ((deriv (φM M) x:ℝ):ℂ) =
      (UL.Ip x:ℂ)+(e:ℂ)^2*oddMoment (UL.Ip x) M e/evenMoment (UL.Ip x) M e := by
  obtain ⟨hI,h⟩ := literal_log_derivative_ratio M hM hx he
  have hn : 0<normalizer (UL.Ip x) := by
    unfold normalizer
    exact Real.sqrt_pos.mpr (div_pos (by positivity) (κ_two_pos _))
  have hnc : ((normalizer (UL.Ip x):ℝ):ℂ)≠0 := by exact_mod_cast hn.ne'
  have hec : (e:ℂ)≠0 := by exact_mod_cast he.ne'
  refine ⟨div_ne_zero hI hnc,?_⟩
  rw [h]
  unfold evenMoment oddMoment
  field_simp [hI,hnc,hec]
  <;> ring

end EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
#print axioms EulerianBridge.Saddle.ActualSaddleLogDerivative20261203.literal_log_derivative_ratio
#print axioms EulerianBridge.Saddle.ActualSaddleLogDerivative20261203.normalized_log_derivative_ratio
