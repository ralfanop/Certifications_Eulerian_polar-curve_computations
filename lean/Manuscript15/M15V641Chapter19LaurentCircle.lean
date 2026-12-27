import M15V641Chapter19Nonvanishing

/-! Connect the Laurent coefficients of the actual radial kernels to the
signed circular defect and to Mathlib's RiemannHypothesis proposition. -/
open Complex Set Filter MeasureTheory
open scoped Topology
namespace M15V641.Chapter19.LaurentCircle
noncomputable section
open M15V641.Chapter19.Analysis M15V641.Chapter19.Laurent
open M15V641.Chapter19.Continuation M15V641.Chapter19.MomentBridge
open M15V641.Chapter19.RadialCompletion
set_option maxHeartbeats 500000

theorem zeta_scaled_taylor (ρ : ℂ) (hρ : ρ ≠ 1) (m : ℕ)
    (hm : (zeta_analytic hρ).order = m) :
    Tendsto (fun z => riemannZeta (2*z)/(z-ρ/2)^m) (𝓝[≠] (ρ/2))
      (𝓝 ((2:ℂ)^m * iteratedDeriv m riemannZeta ρ/(m.factorial:ℂ))) := by
  obtain ⟨B,hB,hB0,hcoeff,he⟩ := zeta_taylor_factor hρ m hm
  have hc : Tendsto (fun z : ℂ => 2*z) (𝓝 (ρ/2)) (𝓝 ρ) := by
    have h : ContinuousAt (fun z : ℂ => 2*z) (ρ/2) := by fun_prop
    change Tendsto _ _ (𝓝 ((fun z : ℂ => 2*z) (ρ/2))) at h
    simpa only [show (2:ℂ)*(ρ/2)=ρ by ring] using h
  have ht : Tendsto (fun z => (2:ℂ)^m * B (2*z)) (𝓝[≠] (ρ/2)) (𝓝 (2^m*B ρ)) :=
    (tendsto_const_nhds.mul (hB.continuousAt.tendsto.comp hc)).mono_left nhdsWithin_le_nhds
  rw [hcoeff,← mul_div_assoc] at ht
  apply ht.congr'
  filter_upwards [(hc.eventually he).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := ρ/2) (s := ({ρ/2}:Set ℂ)ᶜ)] with z hz hz0
  have hzn : z-ρ/2 ≠ 0 := sub_ne_zero.2 hz0
  simp only [hz,smul_eq_mul,show 2*z-ρ=2*(z-ρ/2) by ring,mul_pow]
  apply (eq_div_iff (pow_ne_zero m hzn)).2
  ring

theorem derivative_recovery (b : ℝ) (hb : 0 ≤ b) (ρ : ℂ) (hρ : ρ ≠ 1)
    (hs : 0 < ρ.re) (hs' : ρ.re < 1) (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    iteratedDeriv m riemannZeta ρ =
      (m.factorial:ℂ)/((2:ℂ)^m*(1-ρ/2)*((b:ℂ)+2-ρ/2)*((b:ℂ)+3-ρ/2)*adjacent b ρ m) := by
  have he : (ρ/2).re = ρ.re/2 := by rw [div_re]; norm_num; ring
  have h1 : (ρ/2).re < 1 := by rw [he]; linarith
  have hz : ρ/2 ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
  have h2 := radial_argument b hb _ h1
  have h2n : ((b:ℂ)+2-ρ/2) ≠ 0 := by intro h; simp [h] at h2
  have h3n : ((b:ℂ)+3-ρ/2) ≠ 0 := by
    intro h; have hh := congrArg Complex.re h; simp [sub_re,add_re] at hh h2; linarith
  have hd := (quotient_leading_derivative hρ m hm (radial_num_analytic b hb _ h1).continuousAt).1
  have hD := adjacent_nonzero b hb ρ hρ hs hs' m hm
  have h := adjacent_explicit b ρ m h2 hz
  have hk : (2:ℂ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hzn : 1-ρ/2 ≠ 0 := sub_ne_zero.2 hz.symm
  have hden : (2:ℂ)^m * iteratedDeriv m riemannZeta ρ *
      ((1-ρ/2)*((b:ℂ)+2-ρ/2)*((b:ℂ)+3-ρ/2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hk hd) (mul_ne_zero (mul_ne_zero hzn h2n) h3n)
  have hh := (eq_div_iff hden).1 h
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hk hzn) h2n) h3n) hD)).2
  linear_combination hh

def L (ρ : ℂ) (m : ℕ) : ℂ := adjacent 0 ρ m / adjacent 1 ρ m

theorem L_rational (ρ : ℂ) (hρ : ρ ≠ 1) (hs : 0 < ρ.re) (hs' : ρ.re < 1)
    (m : ℕ) (hm : (zeta_analytic hρ).order = m) : L ρ m = (8-ρ)/(4-ρ) :=
  (radial_reconstruct ρ hρ hs hs' m hm).1

theorem circle_defect_actual (ρ : ℂ) (hρ : ρ ≠ 1) (hs : 0 < ρ.re) (hs' : ρ.re < 1)
    (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    ‖7*L ρ m-11‖^2-16 = 56*(ρ.re-1/2)/‖2-ρ/2‖^2 := by
  rw [L_rational ρ hρ hs hs' m hm, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  have h : 4-ρ ≠ 0 := by
    intro hz; have hh := congrArg Complex.re hz; simp at hh; linarith
  let N := Complex.normSq (4-ρ)
  have hn : N ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr h)
  have e : 7*((8-ρ)/(4-ρ))-11 = (12+4*ρ)/(4-ρ) := by field_simp; ring
  rw [e, show 2-ρ/2=(4-ρ)/2 by ring,Complex.normSq_div,Complex.normSq_div]
  change Complex.normSq (12+4*ρ)/N-16 = 56*(ρ.re-1/2)/(N/Complex.normSq 2)
  rw [show Complex.normSq (2:ℂ)=4 by norm_num [Complex.normSq_apply]]
  have n1 : Complex.normSq (12+4*ρ) = (12+4*ρ.re)^2+(4*ρ.im)^2 := by
    simp [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,pow_two]
  have n2 : N = (4-ρ.re)^2+ρ.im^2 := by
    dsimp [N]; simp [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pow_two]
  rw [n1]
  field_simp
  nlinarith

theorem circle_iff_actual (ρ : ℂ) (hρ : ρ ≠ 1) (hs : 0 < ρ.re) (hs' : ρ.re < 1)
    (m : ℕ) (hm : (zeta_analytic hρ).order = m) :
    ρ.re = 1/2 ↔ ‖L ρ m-(11:ℂ)/7‖ = 4/7 := by
  have h := circle_defect_actual ρ hρ hs hs' m hm
  rw [show 7*L ρ m-11=7*(L ρ m-(11:ℂ)/7) by ring, norm_mul,
    show ‖(7:ℂ)‖=7 by norm_num] at h
  have hd : ‖2-ρ/2‖^2 ≠ 0 := by
    apply pow_ne_zero
    apply norm_ne_zero_iff.mpr
    intro hz
    have hh := congrArg Complex.re hz
    simp [div_re] at hh
    linarith
  constructor
  · intro hr
    rw [hr,sub_self,mul_zero,zero_div] at h
    nlinarith [norm_nonneg (L ρ m-(11:ℂ)/7)]
  · intro hr
    rw [hr] at h
    norm_num at h
    have h2 : 56*(ρ.re-1/2) = 0 := (div_eq_zero_iff.1 h.symm).resolve_right hd
    linarith

theorem rh_iff_actual_Laurent_circle :
    RiemannHypothesis ↔ ∀ (ρ : ℂ) (hρ : ρ ≠ 1),
      riemannZeta ρ = 0 → (¬∃ n : ℕ, ρ = -2*(n+1)) →
      ∀ m : ℕ, (zeta_analytic hρ).order = m → ‖L ρ m-(11:ℂ)/7‖ = 4/7 := by
  constructor
  · intro h ρ hρ hz ht m hm
    obtain ⟨h0,h1⟩ := nontrivial_zero_strip ρ hz ht hρ
    exact (circle_iff_actual ρ hρ h0 h1 m hm).mp (h ρ hz ht hρ)
  · intro h ρ hz ht hρ
    obtain ⟨h0,h1⟩ := nontrivial_zero_strip ρ hz ht hρ
    obtain ⟨m,hm,_⟩ := zeta_order_exists ρ hρ
    exact (circle_iff_actual ρ hρ h0 h1 m hm).mpr (h ρ hρ hz ht m hm)

end
end M15V641.Chapter19.LaurentCircle

#print axioms M15V641.Chapter19.LaurentCircle.zeta_scaled_taylor
#print axioms M15V641.Chapter19.LaurentCircle.derivative_recovery
#print axioms M15V641.Chapter19.LaurentCircle.L
#print axioms M15V641.Chapter19.LaurentCircle.L_rational
#print axioms M15V641.Chapter19.LaurentCircle.circle_defect_actual
#print axioms M15V641.Chapter19.LaurentCircle.circle_iff_actual
#print axioms M15V641.Chapter19.LaurentCircle.rh_iff_actual_Laurent_circle
