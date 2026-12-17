import Manuscript13.EllisCoupledFredholm20261216
/-! Explicit two-sided logarithmic determinant estimates for the concrete
Birman--Schwinger coupling. Reuse classical logarithm inequalities. -/
open Filter MeasureTheory
open scoped Topology BigOperators
namespace Manuscript13.EllisFredholmLogBounds20261217
noncomputable section
open Manuscript13.EllisComplexSpectral20261128
open Manuscript13.EllisCoupledFredholm20261216
open Manuscript13.EllisFredholmApplication20261204
open Manuscript13.EllisFredholmProduct20261127 (log_summable)
open Manuscript13.EllisBirman20261124 (spectralDet)

def ellisLog (a k c : ℝ) (ha : 0<a) (hk : 0<k) : ℝ :=
  ∑' i, Real.log (1+c*(ellisData a k ha hk).eig i)

def ellisMass (a k : ℝ) : ℝ := Real.pi/(4*a*k)

theorem mass_pos (a k : ℝ) (ha : 0<a) (hk : 0<k) : 0<ellisMass a k := by
  unfold ellisMass
  positivity

theorem eigen_le_mass (a k : ℝ) (ha : 0<a) (hk : 0<k) (i : ℕ) :
    (ellisData a k ha hk).eig i ≤ ellisMass a k := by
  rw [ellisMass,← ellisData_mass a k ha hk]
  exact (ellisData a k ha hk).summable.le_tsum i (fun j _ => (ellisData a k ha hk).nonneg j)

theorem log_lower_rational (x : ℝ) (hx : 0≤x) :
    x/(1+x) ≤ Real.log (1+x) := by
  have hp : 0<1+x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h
  have he : x/(1+x)=1-(1+x)⁻¹ := by field_simp [hp.ne'] <;> ring
  rw [he]
  linarith

theorem log_gap_bound (x : ℝ) (hx : 0≤x) :
    0≤x-Real.log (1+x) ∧ x-Real.log (1+x)≤x^2 := by
  have hp : 0<1+x := by linarith
  have hu := Real.log_le_sub_one_of_pos hp
  have hl := log_lower_rational x hx
  constructor
  · linarith
  · have he : x-x/(1+x)=x^2/(1+x) := by field_simp [hp.ne'] <;> ring
    have hq : x^2/(1+x)≤x^2 := by
      apply (div_le_iff₀ hp).2
      nlinarith [mul_nonneg (sq_nonneg x) hx]
    linarith

theorem scaled_eigen_summable (a k c : ℝ) (ha : 0<a) (hk : 0<k) :
    Summable (fun i => c*(ellisData a k ha hk).eig i) :=
  (ellisData a k ha hk).summable.mul_left c

theorem ellisLog_summable (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Summable (fun i => Real.log (1+c*(ellisData a k ha hk).eig i)) :=
  log_summable _ (fun i => mul_nonneg hc ((ellisData a k ha hk).nonneg i)) (scaled_eigen_summable a k c ha hk)

theorem ellisLog_zero (a k : ℝ) (ha : 0<a) (hk : 0<k) : ellisLog a k 0 ha hk=0 := by
  simp [ellisLog]

theorem ellisLog_upper (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    ellisLog a k c ha hk≤c*ellisMass a k := by
  unfold ellisLog ellisMass
  rw [← ellisData_mass a k ha hk,← tsum_mul_left]
  apply (ellisLog_summable a k c ha hk hc).tsum_le_tsum
  · intro i
    have h := (log_gap_bound (c*(ellisData a k ha hk).eig i) (mul_nonneg hc ((ellisData a k ha hk).nonneg i))).1
    linarith
  · exact scaled_eigen_summable a k c ha hk

theorem ellisLog_lower (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    c*ellisMass a k/(1+c*ellisMass a k) ≤ ellisLog a k c ha hk := by
  let M := ellisMass a k
  let d := ellisData a k ha hk
  have hp : 0<1+c*M := by have := mass_pos a k ha hk; positivity
  have hm : (∑' i, d.eig i)=M := ellisData_mass a k ha hk
  have h : (∑' i, (c/(1+c*M))*d.eig i) ≤ ellisLog a k c ha hk := by
    unfold ellisLog
    apply ((d.summable.mul_left (c/(1+c*M)))).tsum_le_tsum
    · intro i
      have h0 : 0≤c*d.eig i := mul_nonneg hc (d.nonneg i)
      have he : d.eig i≤M := eigen_le_mass a k ha hk i
      have hh : 1+c*d.eig i≤1+c*M := by linarith [mul_le_mul_of_nonneg_left he hc]
      calc
        _ = c*d.eig i/(1+c*M) := by ring
        _ ≤ c*d.eig i/(1+c*d.eig i) := div_le_div_of_nonneg_left h0 (by linarith) hh
        _ ≤ _ := log_lower_rational _ h0
    · exact ellisLog_summable a k c ha hk hc
  rw [tsum_mul_left,hm] at h
  convert h using 1 <;> ring

theorem ellisLog_nonneg (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    0≤ellisLog a k c ha hk := by
  unfold ellisLog
  exact tsum_nonneg (fun i => Real.log_nonneg (by linarith [mul_nonneg hc ((ellisData a k ha hk).nonneg i)]))

theorem ellisLog_positive (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0<c) :
    0<ellisLog a k c ha hk := by
  apply lt_of_lt_of_le _ (ellisLog_lower a k c ha hk hc.le)
  have := mass_pos a k ha hk
  positivity

theorem ellisLog_gap (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    0≤c*ellisMass a k-ellisLog a k c ha hk ∧
      c*ellisMass a k-ellisLog a k c ha hk≤(c*ellisMass a k)^2 := by
  have hu := ellisLog_upper a k c ha hk hc
  have hl := ellisLog_lower a k c ha hk hc
  have hx : 0≤c*ellisMass a k := mul_nonneg hc (mass_pos a k ha hk).le
  have hp : 0<1+c*ellisMass a k := by linarith
  have he : c*ellisMass a k-c*ellisMass a k/(1+c*ellisMass a k)=
      (c*ellisMass a k)^2/(1+c*ellisMass a k) := by field_simp [hp.ne'] <;> ring
  have hq : (c*ellisMass a k)^2/(1+c*ellisMass a k)≤(c*ellisMass a k)^2 := by
    apply (div_le_iff₀ hp).2
    nlinarith [mul_nonneg (sq_nonneg (c*ellisMass a k)) hx]
  exact ⟨sub_nonneg.mpr hu,by linarith⟩

theorem ellisLog_mono (a k : ℝ) (ha : 0<a) (hk : 0<k) (c e : ℝ) (hc : 0≤c) (he : c≤e) :
    ellisLog a k c ha hk≤ellisLog a k e ha hk := by
  unfold ellisLog
  apply (ellisLog_summable a k c ha hk hc).tsum_le_tsum
  · intro i
    apply Real.log_le_log (by linarith [mul_nonneg hc ((ellisData a k ha hk).nonneg i)])
    linarith [mul_le_mul_of_nonneg_right he ((ellisData a k ha hk).nonneg i)]
  · exact ellisLog_summable a k e ha hk (hc.trans he)

theorem log_increment_bound (x y : ℝ) (hx : 0≤x) (hxy : x≤y) :
    Real.log (1+y)-Real.log (1+x)≤y-x := by
  have hp : 0<1+x := by linarith
  have hq : 0<1+y := by linarith
  rw [← Real.log_div hq.ne' hp.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have he : (1+y)/(1+x)-1=(y-x)/(1+x) := by field_simp [hp.ne'] <;> ring
  rw [he] at h
  apply h.trans
  apply (div_le_iff₀ hp).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hx]

theorem ellisLog_increment (a k c e : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (he : c≤e) :
    ellisLog a k e ha hk-ellisLog a k c ha hk≤(e-c)*ellisMass a k := by
  unfold ellisLog ellisMass
  rw [← (ellisLog_summable a k e ha hk (hc.trans he)).tsum_sub (ellisLog_summable a k c ha hk hc),
    ← ellisData_mass a k ha hk,← tsum_mul_left]
  apply ((ellisLog_summable a k e ha hk (hc.trans he)).sub (ellisLog_summable a k c ha hk hc)).tsum_le_tsum
  · intro i
    have h := log_increment_bound (c*(ellisData a k ha hk).eig i) (e*(ellisData a k ha hk).eig i)
      (mul_nonneg hc ((ellisData a k ha hk).nonneg i)) (mul_le_mul_of_nonneg_right he ((ellisData a k ha hk).nonneg i))
    nlinarith only [h]
  · exact scaled_eigen_summable a k (e-c) ha hk

theorem ellisLog_lipschitz (a k c e : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (he : 0≤e) :
    |ellisLog a k e ha hk-ellisLog a k c ha hk|≤|e-c| *ellisMass a k := by
  rcases le_total c e with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (ellisLog_mono a k ha hk c e hc h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact ellisLog_increment a k c e ha hk hc h
  · rw [abs_of_nonpos (sub_nonpos.mpr (ellisLog_mono a k ha hk e c he h)),abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using ellisLog_increment a k e c ha hk he h

theorem det_exp_log (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    D (coupledEllis a k c ha hk hc)=(Real.exp (ellisLog a k c ha hk):ℂ) := by
  unfold coupledEllis
  rw [coupled_det_value D hD]
  rfl

theorem det_log_real (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Real.log (D (coupledEllis a k c ha hk hc)).re=ellisLog a k c ha hk := by
  rw [det_exp_log D hD a k c ha hk hc,Complex.ofReal_re,Real.log_exp]

theorem det_lower_exp (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    Real.exp (c*ellisMass a k/(1+c*ellisMass a k))≤(D (coupledEllis a k c ha hk hc)).re := by
  rw [det_exp_log D hD a k c ha hk hc,Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (ellisLog_lower a k c ha hk hc)

theorem det_upper_exp (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    (D (coupledEllis a k c ha hk hc)).re≤Real.exp (c*ellisMass a k) := by
  rw [det_exp_log D hD a k c ha hk hc,Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (ellisLog_upper a k c ha hk hc)

theorem det_ratio_bound (D : TC → ℂ) (hD : ClassicalFredholm D)
    (a k c e : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) (he : c≤e) :
    (D (coupledEllis a k e ha hk (hc.trans he))).re /
      (D (coupledEllis a k c ha hk hc)).re≤Real.exp ((e-c)*ellisMass a k) := by
  rw [det_exp_log D hD a k e ha hk (hc.trans he),det_exp_log D hD a k c ha hk hc,
    Complex.ofReal_re,Complex.ofReal_re,← Real.exp_sub]
  exact Real.exp_le_exp.mpr (ellisLog_increment a k c e ha hk hc he)

theorem log_linear_lower (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0≤c) :
    c*ellisMass a k-(c*ellisMass a k)^2≤ellisLog a k c ha hk := by
  linarith [(ellisLog_gap a k c ha hk hc).2]

theorem log_slope_bracket (a k c : ℝ) (ha : 0<a) (hk : 0<k) (hc : 0<c) :
    ellisMass a k-c*(ellisMass a k)^2≤ellisLog a k c ha hk/c ∧
      ellisLog a k c ha hk/c≤ellisMass a k := by
  constructor
  · apply (le_div_iff₀ hc).2
    nlinarith only [log_linear_lower a k c ha hk hc.le]
  · exact (div_le_iff₀ hc).2 (by simpa only [mul_comm] using ellisLog_upper a k c ha hk hc.le)

end
end Manuscript13.EllisFredholmLogBounds20261217
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisMass
#print axioms Manuscript13.EllisFredholmLogBounds20261217.mass_pos
#print axioms Manuscript13.EllisFredholmLogBounds20261217.eigen_le_mass
#print axioms Manuscript13.EllisFredholmLogBounds20261217.log_lower_rational
#print axioms Manuscript13.EllisFredholmLogBounds20261217.log_gap_bound
#print axioms Manuscript13.EllisFredholmLogBounds20261217.scaled_eigen_summable
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_summable
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_zero
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_upper
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_lower
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_nonneg
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_positive
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_gap
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_mono
#print axioms Manuscript13.EllisFredholmLogBounds20261217.log_increment_bound
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_increment
#print axioms Manuscript13.EllisFredholmLogBounds20261217.ellisLog_lipschitz
#print axioms Manuscript13.EllisFredholmLogBounds20261217.det_exp_log
#print axioms Manuscript13.EllisFredholmLogBounds20261217.det_log_real
#print axioms Manuscript13.EllisFredholmLogBounds20261217.det_lower_exp
#print axioms Manuscript13.EllisFredholmLogBounds20261217.det_upper_exp
#print axioms Manuscript13.EllisFredholmLogBounds20261217.det_ratio_bound
#print axioms Manuscript13.EllisFredholmLogBounds20261217.log_linear_lower
#print axioms Manuscript13.EllisFredholmLogBounds20261217.log_slope_bracket
