import Mathlib
open Filter Topology MeasureTheory
noncomputable section
namespace QuarticChart
set_option maxHeartbeats 800000

def z (t : ℝ) := Real.sqrt 2 * t / (1 - t^2)
def w (t y : ℝ) := (1 + t^2) * y / (1 - t^2)^2
def dz (t : ℝ) := Real.sqrt 2 * (1 + t^2) / (1 - t^2)^2

theorem factors {t : ℝ} (h : 1 - t^2 ≠ 0) :
    1 + z t ^ 2 = (1 + t^4) / (1 - t^2)^2 ∧
    1 + 2 * z t ^ 2 = (1 + t^2)^2 / (1 - t^2)^2 := by
  unfold z
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  constructor <;> field_simp <;> ring

theorem target {t y : ℝ} (h : 1 - t^2 ≠ 0) (hy : y^2 = 1 + t^4) :
    w t y ^ 2 = (1 + z t ^ 2) * (1 + 2 * z t ^ 2) := by
  rw [(factors h).1, (factors h).2]
  unfold w
  rw [div_pow, mul_pow, hy]
  field_simp

theorem derivative {t : ℝ} (h : 1 - t^2 ≠ 0) : HasDerivAt z (dz t) t := by
  have f := ((hasDerivAt_id' t).const_mul (Real.sqrt 2)).div
    (((hasDerivAt_id' t).pow 2).const_sub 1) h
  convert f using 1
  · rfl
  · unfold dz
    dsimp
    ring

theorem differential {t y : ℝ} (h : 1 - t^2 ≠ 0) (hy : y ≠ 0) :
    deriv z t / w t y = Real.sqrt 2 / y := by
  rw [(derivative h).deriv]
  unfold w dz
  have hp : 0 < 1 + t^2 := by positivity
  field_simp

theorem fiber {s t : ℝ} (hs : 1-s^2 ≠ 0) (ht : 1-t^2 ≠ 0) :
    z s = z t ↔ s = t ∨ s*t = -1 := by
  unfold z
  rw [div_eq_div_iff hs ht]
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [show Real.sqrt 2 * s * (1-t^2) = Real.sqrt 2 * t * (1-s^2) ↔
      Real.sqrt 2 * ((s-t)*(1+s*t)) = 0 by rw [← sub_eq_zero]; ring_nf]
  rw [mul_eq_zero, or_iff_right h2.ne', mul_eq_zero, sub_eq_zero]
  constructor <;> intro e <;> rcases e with e | e <;> first | exact Or.inl e | right; linarith

theorem denom {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) : 0 < 1-t^2 := by
  nlinarith [ht.1, ht.2]

theorem inj : Set.InjOn z (Set.Ioo (0:ℝ) 1) := by
  intro s hs t ht he
  rcases (fiber (denom hs).ne' (denom ht).ne').mp he with h | h
  · exact h
  · linarith [mul_pos hs.1 ht.1]

theorem image : z '' Set.Ioo (0:ℝ) 1 = Set.Ioi (0:ℝ) := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact div_pos (mul_pos (by positivity) ht.1) (denom ht)
  · intro hu
    change 0 < u at hu
    let f : ℝ → ℝ := fun t => Real.sqrt 2 * t - u * (1-t^2)
    have h0 : f 0 < 0 := by simpa [f] using hu
    have h1 : 0 < f 1 := by simp [f]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      (show ContinuousOn f (Set.Icc 0 1) by unfold f; fun_prop) ⟨h0.le,h1.le⟩
    have hi : t ∈ Set.Ioo (0:ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · intro e; subst t; linarith
      · intro e; subst t; linarith
    exact ⟨t,hi,(div_eq_iff (denom hi).ne').mpr (sub_eq_zero.mp he)⟩

def src (t : ℝ) := 1 / Real.sqrt (1+t^4)
def dst (x : ℝ) := 1 / Real.sqrt ((1+x^2)*(1+2*x^2))

theorem pull {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    |dz t| • dst (z t) = Real.sqrt 2 * src t := by
  have h := (denom ht).ne'
  have hy : 0 < Real.sqrt (1+t^4) := by positivity
  have hw : 0 < w t (Real.sqrt (1+t^4)) := by unfold w; positivity
  have he := target h (Real.sq_sqrt (by positivity : 0 ≤ 1+t^4))
  have hd := differential h hy.ne'
  rw [(derivative h).deriv] at hd
  unfold dst src
  rw [← he, Real.sqrt_sq hw.le, abs_of_nonneg (by unfold dz; positivity : 0 ≤ dz t), smul_eq_mul]
  simpa only [mul_one_div] using hd

theorem period : (∫ x in Set.Ioi (0:ℝ), dst x) =
    Real.sqrt 2 * ∫ t in Set.Ioo (0:ℝ) 1, src t := by
  rw [← image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (f' := dz) (fun t ht => (derivative (denom ht).ne').hasDerivWithinAt) inj dst,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioo (fun _ ht => pull ht)

theorem convergence : IntegrableOn dst (Set.Ioi (0:ℝ)) := by
  rw [← image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (f' := dz) (fun t ht => (derivative (denom ht).ne').hasDerivWithinAt) inj dst]
  have hc : Continuous (fun t => Real.sqrt 2 * src t) := by
    unfold src
    fun_prop (disch := intro x; positivity)
  have hi := (hc.integrableOn_Icc (μ := volume) (a := (0:ℝ)) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  exact hi.congr_fun (fun _ ht => (pull ht).symm) measurableSet_Ioo

def pot (a x : ℝ) := a^2 / (x^2 + a^2)^2

theorem fourth {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    Real.sqrt (Real.sqrt ((pot a (a*x) / pot a 0) * (pot (a*c) (a*x) / pot (a*c) 0))) =
      c / Real.sqrt ((1+x^2)*(x^2+c^2)) := by
  have he : (pot a (a*x) / pot a 0) * (pot (a*c) (a*x) / pot (a*c) 0) =
      (c^2 / ((1+x^2)*(x^2+c^2)))^2 := by
    unfold pot
    field_simp
    ring
  rw [he, Real.sqrt_sq (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hc.le]

theorem orbit {a b c : ℝ} (ha : 0 < a) (hc : 0 < c) (h : c^2 = 1-b^2) (x : ℝ) :
    b / Real.sqrt ((1+x^2)*(1+x^2-b^2)) =
      b/c * Real.sqrt (Real.sqrt ((pot a (a*x) / pot a 0) * (pot (a*c) (a*x) / pot (a*c) 0))) := by
  rw [fourth ha hc, show 1+x^2-b^2 = x^2+c^2 by linarith]
  field_simp

theorem amplitude {b c K T Z A : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hA : A = b*K) (hT : T = c*K) (hZ : T = Real.sqrt (2*Real.pi/5)*c*Z) :
    Z = Real.sqrt (5/(2*Real.pi)) * (A/b) ∧ A = b/c*T := by
  have hπ := Real.pi_pos
  have he : Real.sqrt (5/(2*Real.pi)) * Real.sqrt (2*Real.pi/5) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show 5/(2*Real.pi)*(2*Real.pi/5) = 1 by field_simp, Real.sqrt_one]
  have hK : K = Real.sqrt (2*Real.pi/5)*Z := by
    apply mul_left_cancel₀ hc.ne'
    rw [← hT, hZ]; ring
  constructor
  · rw [hA, mul_div_cancel_left₀ _ hb.ne', hK, ← mul_assoc, he, one_mul]
  · rw [hA,hT]; field_simp

theorem critical {A F : ℝ} (h : A = Real.sqrt (Real.pi/5) * F^2) :
    F^2 = Real.sqrt (5/Real.pi) * A := by
  have hp := Real.pi_pos
  rw [h, ← mul_assoc, ← Real.sqrt_mul (by positivity),
    show 5/Real.pi * (Real.pi/5) = 1 by field_simp, Real.sqrt_one, one_mul]

theorem vacuum {A F : ℝ} (h : A = Real.sqrt (Real.pi/5) * F^2)
    (p : ℕ → ℝ) (hv : Tendsto (fun n : ℕ => Real.sqrt n * (p n)^2) atTop (𝓝 (1/F^2))) :
    Tendsto (fun n : ℕ => Real.sqrt n * (p n)^2) atTop (𝓝 (Real.sqrt (Real.pi/5) * (1/A))) := by
  have hp := Real.pi_pos
  rw [h, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity : Real.sqrt (Real.pi/5) ≠ 0)]
  exact hv

theorem special (x : ℝ) :
    (1 / Real.sqrt 2) / Real.sqrt ((1+x^2)*(1+x^2-(1/Real.sqrt 2)^2)) = dst x := by
  unfold dst
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [div_div, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 2
  ring

def jet (k u : ℝ) := (1-k^2)/2*u^2 + (1-2*k^2+5*k^4)/24*u^4

theorem quarticCoeff (k : ℝ) :
    1/24 - k^2/4 + k^4/24 + k^2*(1+k^2)/6 = (1-2*k^2+5*k^4)/24 := by ring

theorem self (u : ℝ) : jet 1 u = u^4/6 := by unfold jet; ring

def limitShape (v l : ℝ) := v^4/40 + 6*l*v^2

def correction (e v l r : ℝ) := -4*l*v^4 + 200*l^2*e^2*v^4 + 3/20*v^6*r

theorem scaled {e k v l r d : ℝ} (he : e ≠ 0) (hk : k^2 = 1-80*l*e^2)
    (hd : d = jet k (e*v) + (e*v)^6*r) :
    3*d/(20*e^4) = limitShape v l + e^2*correction e v l r := by
  rw [hd]
  unfold jet limitShape correction
  rw [show k^4 = (k^2)^2 by ring, hk]
  field_simp
  ring

theorem scalingLimit {α : Type*} {L : Filter α} {e k v l r d : α → ℝ} {x y C : ℝ}
    (he : Tendsto e L (𝓝 0)) (hv : Tendsto v L (𝓝 x)) (hl : Tendsto l L (𝓝 y))
    (hne : ∀ᶠ i in L, e i ≠ 0) (hb : ∀ᶠ i in L, |r i| ≤ C)
    (hk : ∀ᶠ i in L, k i ^ 2 = 1-80*l i*e i^2)
    (hd : ∀ᶠ i in L, d i = jet (k i) (e i*v i) + (e i*v i)^6*r i) :
    Tendsto (fun i => 3*d i/(20*e i^4)) L (𝓝 (limitShape x y)) := by
  have hr : Tendsto (fun i => e i^2 * r i) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) (g := fun i => e i^2*C)
    · filter_upwards [hb] with i hi
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    · simpa using (he.pow 2).mul_const C
  have aux := (((hv.pow 4).div_const 40).add ((hl.const_mul 6).mul (hv.pow 2))).add
    (((he.pow 2).mul (((hl.const_mul (-4)).mul (hv.pow 4)).add
      ((((hl.pow 2).const_mul 200).mul (he.pow 2)).mul (hv.pow 4)))).add
      (((hv.pow 6).const_mul (3/20)).mul hr))
  unfold limitShape
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero, add_zero] at aux
  apply aux.congr'
  filter_upwards [hne,hk,hd] with i hi hki hdi
  rw [scaled hi hki hdi]
  unfold limitShape correction
  ring

end QuarticChart

#print axioms QuarticChart.factors
#print axioms QuarticChart.target
#print axioms QuarticChart.derivative
#print axioms QuarticChart.differential
#print axioms QuarticChart.fiber
#print axioms QuarticChart.denom
#print axioms QuarticChart.inj
#print axioms QuarticChart.image
#print axioms QuarticChart.pull
#print axioms QuarticChart.period
#print axioms QuarticChart.convergence
#print axioms QuarticChart.fourth
#print axioms QuarticChart.orbit
#print axioms QuarticChart.amplitude
#print axioms QuarticChart.critical
#print axioms QuarticChart.vacuum
#print axioms QuarticChart.special
#print axioms QuarticChart.quarticCoeff
#print axioms QuarticChart.self
#print axioms QuarticChart.scaled
#print axioms QuarticChart.scalingLimit
