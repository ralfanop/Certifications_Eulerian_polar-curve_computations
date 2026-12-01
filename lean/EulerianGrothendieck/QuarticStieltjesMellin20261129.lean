import Mathlib
import EulerianGrothendieck.QuarticStieltjesOrdinary20261129

namespace M12.QuarticStieltjesMellin
noncomputable section
open Set Filter MeasureTheory Asymptotics HurwitzZeta
open M12.QuarticStieltjesHurwitz M12.QuarticStieltjesAnalytic
open scoped Topology

def beta (s : ℂ) : ℂ := Complex.exp (-s * Complex.log 4) * hurwitzDifference s

theorem beta_entire : Differentiable ℂ beta := by
  unfold beta
  exact ((differentiable_id.neg.mul_const _).cexp).mul difference_entire

def rate : ℕ ⊕ ℕ → ℝ := Sum.elim (fun n => 4*n+1) (fun n => 4*n+3)
def coeff : ℕ ⊕ ℕ → ℂ := Sum.elim (fun _ => 2) (fun _ => -2)

theorem rate_pos (i : ℕ ⊕ ℕ) : 0 < rate i := by
  cases i <;> simp [rate] <;> positivity

theorem geometric_progression (a t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => Real.exp (-(4*n+a)*t))
      (Real.exp (-a*t)/(1-Real.exp (-4*t))) := by
  have h : ‖Real.exp (-4*t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  convert (hasSum_geometric_of_norm_lt_one h).mul_left (Real.exp (-a*t)) using 1
  · funext n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  · simp only [div_eq_mul_inv, one_div]

theorem kernel_geometric (t : ℝ) (ht : 0 < t) :
    HasSum (fun i : ℕ ⊕ ℕ => coeff i * (Real.exp (-rate i*t):ℂ)) (eulerianSech t) := by
  have h1 := (Complex.hasSum_ofReal.mpr (geometric_progression 1 t ht)).mul_left (2:ℂ)
  have h3 := (Complex.hasSum_ofReal.mpr (geometric_progression 3 t ht)).mul_left (-2:ℂ)
  have hleft : HasSum ((fun i : ℕ ⊕ ℕ => coeff i * (Real.exp (-rate i*t):ℂ)) ∘ Sum.inl)
      (2 * (Real.exp (-1*t)/(1-Real.exp (-4*t)):ℝ)) := by
    convert h1 using 1
    funext n
    rfl
  have hright : HasSum ((fun i : ℕ ⊕ ℕ => coeff i * (Real.exp (-rate i*t):ℂ)) ∘ Sum.inr)
      (-2 * (Real.exp (-3*t)/(1-Real.exp (-4*t)):ℝ)) := by
    convert h3 using 1
    funext n
    rfl
  have h := HasSum.sum hleft hright
  convert h using 1
  have hx : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
  have h4 : Real.exp (-4*t) ≠ 1 := by
    have : Real.exp (-4*t) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact ne_of_lt this
  have he : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h3' : Real.exp (-3*t) = Real.exp (-t)^3 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h4' : Real.exp (-4*t) = Real.exp (-t)^4 := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hreal : 2/(Real.exp t + Real.exp (-t)) =
      2*(Real.exp (-1*t)/(1-Real.exp (-4*t))) +
      (-2)*(Real.exp (-3*t)/(1-Real.exp (-4*t))) := by
    have hh : Real.exp t + Real.exp (-t) ≠ 0 := by positivity
    rw [neg_one_mul, h3', h4']
    have hd : 1 - Real.exp (-t)^4 ≠ 0 := by
      rw [← h4']
      exact sub_ne_zero.mpr h4.symm
    calc
      2/(Real.exp t + Real.exp (-t)) =
          (2*Real.exp (-t)-2*Real.exp (-t)^3)/(1-Real.exp (-t)^4) := by
        apply (div_eq_div_iff hh hd).2
        linear_combination (2 * Real.exp (-t)^2 - 2) * he
      _ = _ := by ring
  unfold eulerianSech
  exact_mod_cast hreal

theorem rates_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : ℕ ⊕ ℕ => ‖coeff i‖ / rate i ^ s.re) := by
  have h (a : ℝ) (ha : 1 ≤ a) :
      Summable (fun n : ℕ => (2:ℝ)/(4*n+a)^s.re) := by
    have hp := (Real.summable_one_div_nat_add_rpow 1 s.re).2 hs
    have hp' := hp.mul_left (2:ℝ)
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ hp'
    intro n
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow (by positivity) (by linarith) (by linarith))
  apply Summable.sum
  · simpa [Function.comp_def, coeff, rate] using h 1 (by norm_num)
  · simpa [Function.comp_def, coeff, rate] using h 3 (by norm_num)

theorem mellin_dirichlet_series {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun i : ℕ ⊕ ℕ => Complex.Gamma s * coeff i / (rate i:ℂ)^s)
      (mellin eulerianSech s) :=
  hasSum_mellin (fun i => Or.inr (rate_pos i)) (by linarith)
    (fun t ht => kernel_geometric t ht) (rates_summable hs)

theorem scaled_power (n : ℕ) (a : ℝ) (ha : 0 < a) (s : ℂ) :
    ((4*n+4*a:ℝ):ℂ)^s = (4:ℂ)^s * ((n:ℂ)+(a:ℂ))^s := by
  rw [show (4*n+4*a:ℝ) = 4*((n:ℝ)+a) by ring,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 4) (by positivity)]
  push_cast
  norm_num

theorem mellin_beta_right {s : ℂ} (hs : 1 < s.re) :
    mellin eulerianSech s = 2 * Complex.Gamma s * beta s := by
  have h1 := hasSum_hurwitzZeta_of_one_lt_re (a := (1/4:ℝ)) (by norm_num) hs
  have h3 := hasSum_hurwitzZeta_of_one_lt_re (a := (3/4:ℝ)) (by norm_num) hs
  have hpow : (4:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have he : Complex.exp (-s * Complex.log 4) = 1/(4:ℂ)^s := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (4:ℂ) ≠ 0), show -s * Complex.log 4 = -(Complex.log 4 * s) by ring, Complex.exp_neg]
    simp
  let c : ℂ := 2 * Complex.Gamma s / (4:ℂ)^s
  have hleft : HasSum (fun n : ℕ => Complex.Gamma s * coeff (Sum.inl n) /
      (rate (Sum.inl n):ℂ)^s) (c * hurwitzZeta quarter s) := by
    convert h1.mul_left c using 1
    funext n
    simp only [rate, coeff, Sum.elim_inl]
    rw [show (4*(n:ℝ)+1) = 4*n+4*(1/4:ℝ) by ring, scaled_power n (1/4) (by norm_num)]
    unfold c
    ring
    rfl
  have hright : HasSum (fun n : ℕ => Complex.Gamma s * coeff (Sum.inr n) /
      (rate (Sum.inr n):ℂ)^s) (-c * hurwitzZeta threeQuarter s) := by
    convert h3.mul_left (-c) using 1
    funext n
    simp only [rate, coeff, Sum.elim_inr]
    rw [show (4*(n:ℝ)+3) = 4*n+4*(3/4:ℝ) by ring, scaled_power n (3/4) (by norm_num)]
    unfold c
    ring
    rfl
  have h := HasSum.sum (f := fun i : ℕ ⊕ ℕ => Complex.Gamma s * coeff i / (rate i:ℂ)^s) hleft hright
  rw [(mellin_dirichlet_series hs).unique h, beta, he, hurwitzDifference]
  unfold c
  ring

theorem mellin_beta_strip (s : ℂ) (hs : 0 < s.re) (hs2 : s.re < 2) :
    mellin eulerianSech s = 2 * Complex.Gamma s * beta s := by
  let U : Set ℂ := {z | 0 < z.re ∧ z.re < 2}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hconv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).re ∧ (a • x + b • y).re < 2
    change 0 < x.re ∧ x.re < 2 at hx
    change 0 < y.re ∧ y.re < 2 at hy
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    obtain ⟨hx0,hx2⟩ := hx
    obtain ⟨hy0,hy2⟩ := hy
    constructor
    · by_cases ha' : a = 0
      · have hb' : b = 1 := by linarith
        simpa [ha',hb'] using hy0
      · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm ha')) hx0) (mul_nonneg hb hy0.le)
    · nlinarith [mul_nonneg ha (sub_nonneg.mpr hx2.le), mul_nonneg hb (sub_nonneg.mpr hy2.le), mul_nonneg ha (sub_nonneg.mpr hx2.le), mul_pos (show 0 < a+b by linarith) (show 0 < min (2-x.re) (2-y.re) by exact lt_min (by linarith) (by linarith)), mul_nonneg ha (show 0 ≤ 2-x.re-min (2-x.re) (2-y.re) by linarith [min_le_left (2-x.re) (2-y.re)]), mul_nonneg hb (show 0 ≤ 2-y.re-min (2-x.re) (2-y.re) by linarith [min_le_right (2-x.re) (2-y.re)])]
  have hloc : LocallyIntegrableOn eulerianSech (Ioi 0) volume :=
    sech_continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : eulerianSech =O[atTop] (fun t : ℝ => t ^ (-(2:ℝ))) :=
    sech_exp_decay.trans (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0:ℝ) < 1) (-2)).isBigO
  have hf : AnalyticOnNhd ℂ (mellin eulerianSech) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    exact (mellin_differentiableAt_of_isBigO_rpow hloc htop hz.2 sech_bounded_zero hz.1).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ (fun z => 2 * Complex.Gamma z * beta z) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro z hz
    have hG : DifferentiableAt ℂ Complex.Gamma z := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have := congrArg Complex.re hn
      simp at this
      have h := hz.1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ((hG.const_mul 2).mul (beta_entire z)).differentiableWithinAt
  have he : mellin eulerianSech =ᶠ[𝓝 (3/2:ℂ)] (fun z => 2 * Complex.Gamma z * beta z) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (3/2:ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)] with z hz
    exact mellin_beta_right hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hconv.isPreconnected
    (show (3/2:ℂ) ∈ U by norm_num [U]) he (show s ∈ U from ⟨hs,hs2⟩)

theorem mellin_beta_at_one :
    mellin eulerianSech 1 = 2 * beta 1 := by
  simpa [Complex.Gamma_one] using mellin_beta_strip 1 (by norm_num) (by norm_num)

#print axioms beta_entire
#print axioms rate_pos
#print axioms geometric_progression
#print axioms kernel_geometric
#print axioms rates_summable
#print axioms mellin_dirichlet_series
#print axioms scaled_power
#print axioms mellin_beta_right
#print axioms mellin_beta_strip
#print axioms mellin_beta_at_one
end
end M12.QuarticStieltjesMellin
