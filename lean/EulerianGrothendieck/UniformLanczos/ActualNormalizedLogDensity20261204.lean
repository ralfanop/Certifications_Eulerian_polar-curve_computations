import UniformLanczos.ActualCanonicalTruncation20261204
import Bridge.Saddle.Main2
import UniformLanczos.Lemma56

noncomputable section
open Complex Set Filter
open scoped Topology
open UniformLanczos.Lemma56
open EulerianBridge.Saddle.ActualSaddleLogDerivative20261203
namespace EulerianBridge.Saddle.ActualNormalizedLogDensity20261204

def actualD (M : ℕ) (x : ℝ) : ℝ :=
  (evenMoment (UL.Ip x) M (epsM M)).re

def actualLog (M : ℕ) (x : ℝ) : ℝ := Real.log (actualD M x)

theorem evenMoment_eq_Yr (s : ℝ) (M : ℕ) :
    evenMoment s M (epsM M)=Yr s M 0 := by
  have hc : (cN s:ℂ)*(normalizer s:ℂ)=1 := by
    unfold normalizer
    exact_mod_cast (cN_mul_sqrt s)
  have he : (normalizer s:ℂ)⁻¹=(cN s:ℂ) :=
    (eq_inv_of_mul_eq_one_left hc).symm
  unfold evenMoment Yr
  rw [div_eq_mul_inv,he]
  ring

theorem actualD_positive {M : ℕ} (hM : 4≤M) {x : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) : 0<actualD M x := by
  have he := epsM_pos (by omega : 1≤M)
  obtain ⟨hn,_⟩ := normalized_log_derivative_ratio M hM hx he
  rw [evenMoment_eq_Yr] at hn
  obtain ⟨y,hy,hg,_,_⟩ := pt_identities hM hx hn
  have hw := w_scaled_pos (by omega : 2≤M) hx
  have hMpos : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hgpos : 0<gM M x := by unfold gM; positivity
  have hp : 0<Real.sqrt M/(Real.sqrt (2*Real.pi)*Real.sqrt (κ 2 (UL.Ip x))) :=
    div_pos (Real.sqrt_pos.mpr hMpos)
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (κ_two_pos _)))
  have hypos : 0<y := by
    by_contra! hy'
    rw [hg] at hgpos
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hy' hp.le) (Real.exp_nonneg _))) hgpos
  unfold actualD
  rw [evenMoment_eq_Yr,← hy,Complex.ofReal_re]
  exact hypos

/-- Exact normalization of the log-density, using the actual density
and not a formal differentiation of its asymptotic remainder. -/
theorem actualLog_eq {M : ℕ} (hM : 4≤M) {x : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    actualLog M x=EM M x+etaX x/M := by
  have he := epsM_pos (by omega : 1≤M)
  obtain ⟨hn,_⟩ := normalized_log_derivative_ratio M hM hx he
  rw [evenMoment_eq_Yr] at hn
  obtain ⟨y,hy,hg,_,_⟩ := pt_identities hM hx hn
  have heq : actualD M x=y := by
    unfold actualD
    rw [evenMoment_eq_Yr,← hy,Complex.ofReal_re]
  have hypos : 0<y := by rw [← heq]; exact actualD_positive hM hx
  have h := EM_eq (by omega : 1≤M) hypos hg
  unfold actualLog
  rw [heq,h]
  unfold etaX
  ring

/-- Exact derivative of the log of the normalized Fourier moment.
This is the analytic bridge for identifying every logarithmic
series coefficient by integrated asymptotic uniqueness. -/
theorem actualLog_hasDerivAt {M : ℕ} (hM : 4≤M) {x : ℝ}
    (hx : x∈Ioo (-(1/2):ℝ) (1/2)) :
    HasDerivAt (actualLog M)
      ((M:ℝ)*(UL.Ip x-deriv (φM M) x)+L1 (UL.Ip x)) x := by
  have hw := w_scaled_pos (by omega : 2≤M) hx
  have h₁ := hasDerivAt_EM hM hx hw
  have h₂ := (hasDerivAt_comp_Ip (F:=etaS) (F':=etaS1) hasDerivAt_etaS hx).div_const (M:ℝ)
  have hd := h₁.add h₂
  have he : (fun y => EM M y+etaX y/M)=ᶠ[𝓝 x] actualLog M := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (actualLog_eq hM hy).symm
  have hd' : HasDerivAt (fun y => EM M y+etaX y/M)
      (E1 M x+etaS1 (UL.Ip x)*(κ 2 (UL.Ip x))⁻¹/M) x := hd
  have h := hd'.congr_of_eventuallyEq he.symm
  convert h using 1
  rw [(hasDerivAt_φM hM hw).deriv]
  unfold E1 eta1
  ring

end EulerianBridge.Saddle.ActualNormalizedLogDensity20261204
#print axioms EulerianBridge.Saddle.ActualNormalizedLogDensity20261204.evenMoment_eq_Yr
#print axioms EulerianBridge.Saddle.ActualNormalizedLogDensity20261204.actualD_positive
#print axioms EulerianBridge.Saddle.ActualNormalizedLogDensity20261204.actualLog_eq
#print axioms EulerianBridge.Saddle.ActualNormalizedLogDensity20261204.actualLog_hasDerivAt
