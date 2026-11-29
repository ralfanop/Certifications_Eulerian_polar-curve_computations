import EulerianGrothendieck.AngularIdentity20261129
import EulerianGrothendieck.ModularArithmeticBridge20261129
import EulerianGrothendieck.ModularLerchBridge20261129
import EulerianGrothendieck.QuarticStieltjesLerchClosure20261129

noncomputable section
open Set Filter MeasureTheory
open scoped Interval
namespace Manuscript15.ModularPythagorean20261129
open M12.ModularImaginaryLength M12.ModularArithmeticBridge M12.QuadraticLFive
open M12.AngularIdentity20261129 M12.QuarticStieltjesLerchReflection

theorem triple_exact :
    (2*(z0^2-z1^2),-4*z0*z1,-2*(z0^2+z1^2)) =
    ((3:ℂ),(4:ℂ),(5:ℂ)) := by
  rw [z0_sq,z1_sq,show -4*z0*z1 = -4*(z0*z1) by ring,modular_product]
  norm_num

theorem triple_primitive : (3:ℕ)^2+4^2=5^2 ∧ Nat.gcd (Nat.gcd 3 4) 5=1 := by decide

theorem alpha3_sin : Real.sin alpha3=4/5 := by
  rw [alpha3_omega,omega_half_arctan,Real.sin_arctan]
  rw [show 1+(4/3:ℝ)^2=(5/3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 5/3)]
  norm_num

theorem phase_exact :
    (z1+Complex.I*z0)^2/(z1^2+z0^2)=(3+4*Complex.I)/5 := by
  have h : (z1+Complex.I*z0)^2=z1^2+2*Complex.I*(z0*z1)+Complex.I^2*z0^2 := by ring
  rw [h,z0_sq,z1_sq,modular_product,Complex.I_sq]
  ring

theorem alpha3_phase : Complex.exp ((alpha3:ℂ)*Complex.I)=(3+4*Complex.I)/5 := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,alpha3_cos,alpha3_sin]
  push_cast
  ring

theorem full_displacement_square :
    (ell/(Real.pi:ℂ))^2=z0^2+z1^2 := by
  rw [div_pow,ell_square]
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]

theorem displacement_cosine :
    ((Real.cos alpha3:ℝ):ℂ)=(z1^2-z0^2)/(z1^2+z0^2) ∧
    ((Real.cos alpha3:ℝ):ℂ)=1+(Real.pi:ℂ)^2/ell^2 := by
  rw [alpha3_cos]
  constructor
  · rw [z0_sq,z1_sq]; norm_num
  · rw [ell_square,modular_pair_square]
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp [hp] <;> ring

theorem displacement_sine :
    ((Real.sin alpha3:ℝ):ℂ)=2*z0*z1/(z1^2+z0^2) := by
  rw [alpha3_sin,show 2*z0*z1=2*(z0*z1) by ring,modular_product,z1_sq,z0_sq]
  norm_num

theorem displacement_L_angle :
    ((Real.cos alpha3:ℝ):ℂ)=1-1/2*(Lfive 1/(Real.log golden:ℂ))^2 := by
  have hl : (Real.log golden:ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos golden_bounds.1).ne'
  have h5 : (Real.sqrt 5:ℂ)^2=5 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have hn : (Real.sqrt 5:ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<5)).ne'
  rw [alpha3_cos,Lfive_one]
  push_cast
  have he : (2*(Real.log golden:ℂ)/(Real.sqrt 5:ℂ))/(Real.log golden:ℂ)=2/(Real.sqrt 5:ℂ) := by
    field_simp [hl,hn]
  rw [he,div_pow,h5]
  norm_num

theorem paired_increment_sharp (f g h : ℝ → ℂ) (a C : ℝ)
    (hC : 0 ≤ C)
    (hf : ∀ x ∈ Icc a (a+2), HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc a (a+2), HasDerivAt g (h x) x)
    (hb : ∀ x ∈ Icc a (a+2), ‖h x‖ ≤ C) :
    ‖f (a+5/4) - f (a+7/4) + (1/2:ℝ) • (f (a+1) - f a)‖ ≤
      1/2*C := by
  let F : ℝ → ℂ := fun t =>
    f (a+5/4+t/2) - f (a+5/4) - (1/2:ℝ) • (f (a+t) - f a)
  let G : ℝ → ℂ := fun t => (1/2:ℝ) • (g (a+5/4+t/2) - g (a+t))
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      a+t ∈ Icc a (a+2) ∧ a+5/4+t/2 ∈ Icc a (a+2) := by
    rcases ht with ⟨hl,hu⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hF : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (G t) t := by
    intro t ht
    have hA : HasDerivAt (fun u : ℝ => a+5/4+u/2) (1/2) t := by
      simpa using ((hasDerivAt_id t).div_const 2).const_add (a+5/4)
    have hB : HasDerivAt (fun u : ℝ => a+u) 1 t :=
      (hasDerivAt_id t).const_add a
    have ha := (hf _ (hmem t ht).2).scomp t hA
    have hb' := (hf _ (hmem t ht).1).scomp t hB
    have hd := (ha.sub_const (f (a+5/4))).sub
      ((hb'.sub_const (f a)).const_smul (1/2:ℝ))
    have he : HasDerivAt F (G t) t := by
      convert hd using 1
      · funext u
        simp only [F, Function.comp_def, Pi.sub_apply, Pi.smul_apply]
      · simp [G, smul_sub]
    exact he
  have hG : ∀ t ∈ Icc (0:ℝ) 1, ‖G t‖ ≤ (5/8-t/4)*C := by
    intro t ht
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hg x hx).hasDerivWithinAt) hb (convex_Icc a (a+2))
      (hmem t ht).1 (hmem t ht).2
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    rw [show a+5/4+t/2-(a+t) = 5/4-t/2 by ring,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hm
    change ‖(1/2:ℝ) • (g (a+5/4+t/2)-g (a+t))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith
  have hGc : ContinuousOn G (Icc (0:ℝ) 1) := by
    apply ContinuousOn.congr (f := fun t : ℝ => (1/2:ℝ) • (g (a+5/4+t/2)-g (a+t)))
    · have hc : ContinuousOn g (Icc a (a+2)) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
      exact ((hc.comp (by fun_prop) (fun t ht => (hmem t ht).2)).sub
        (hc.comp (by fun_prop) (fun t ht => (hmem t ht).1))).const_smul (1/2:ℝ)
    · intro t ht; rfl
  have hGi : IntervalIntegrable G volume 0 1 := ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hGc
  have hint : (∫ t in (0:ℝ)..1, G t) = F 1-F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hGi
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at ht
    exact hF t ht
  have h0 : F 0 = 0 := by simp [F]
  rw [h0,sub_zero] at hint
  have hmajor : IntervalIntegrable (fun t : ℝ => (5/8-t/4)*C) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => (5/8-t/4)*C)).intervalIntegrable _ _
  have h01 : ‖F 1‖ ≤ 1/2*C := by
    rw [← hint]
    calc
      ‖∫ t in (0:ℝ)..1, G t‖ ≤ ∫ t in (0:ℝ)..1, ‖G t‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by norm_num)
      _ ≤ ∫ t in (0:ℝ)..1, (5/8-t/4)*C :=
        intervalIntegral.integral_mono_on (by norm_num) hGi.norm hmajor hG
      _ = _ := by
        rw [intervalIntegral.integral_mul_const]
        have hconst : IntervalIntegrable (fun _ : ℝ => (5/8:ℝ)) volume 0 1 :=
          continuous_const.intervalIntegrable _ _
        have hlin : IntervalIntegrable (fun t : ℝ => t/4) volume 0 1 :=
          (by fun_prop : Continuous (fun t : ℝ => t/4)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hconst hlin,intervalIntegral.integral_const,
          intervalIntegral.integral_div]
        change (((1:ℝ)-0)*(5/8)-(∫ t in (0:ℝ)..1, t)/4)*C=1/2*C
        rw [integral_id]
        norm_num <;> ring
  have he : f (a+5/4)-f (a+7/4)+(1/2:ℝ) • (f (a+1)-f a) = -F 1 := by
    unfold F
    rw [show a+5/4+(1:ℝ)/2 = a+7/4 by ring]
    abel
  rw [he, norm_neg]
  exact h01

theorem lerch_increment_sharp (n : ℕ) (hn : 0 < n) (s : ℂ)
    (hs : -1 < s.re) :
    ‖lerchApprox (n+1) s - lerchApprox n s‖ ≤
      (1/2:ℝ)*‖s*(s+1)‖*(n:ℝ)^(-s.re-2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let f : ℝ → ℂ := fun x => (x:ℂ)^(-s)
  let g : ℝ → ℂ := fun x => (-s)*(x:ℂ)^(-s-1)
  let h : ℝ → ℂ := fun x => s*(s+1)*(x:ℂ)^(-s-2)
  let C := ‖s*(s+1)‖*(n:ℝ)^(-s.re-2)
  have hC : 0 ≤ C := by unfold C; positivity
  have hB := paired_increment_sharp f g h (n:ℝ) C hC
    (fun x hx => complex_power_derivative (-s) x (hn'.trans_le hx.1))
    (fun x hx => complex_power_second s x (hn'.trans_le hx.1))
    (fun x hx => complex_power_second_bound s (n:ℝ) x hn' hx.1 hs)
  have he : lerchApprox (n+1) s - lerchApprox n s =
      f ((n:ℝ)+5/4) - f ((n:ℝ)+7/4) +
      (1/2:ℝ) • (f ((n:ℝ)+1) - f (n:ℝ)) := by
    unfold lerchApprox f
    rw [Finset.sum_range_succ]
    push_cast
    rw [exp_log_eq_cpow s ((n:ℝ)+1+1/4) (by positivity),
      exp_log_eq_cpow s ((n:ℝ)+1+3/4) (by positivity),
      exp_log_eq_cpow s ((n:ℝ)+1) (by positivity),
      show Complex.exp (-s * Complex.log (n:ℂ)) = (n:ℂ)^(-s) by
        rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.ne_of_gt hn))]; congr 1; ring,
      show (n:ℝ)+1+1/4 = (n:ℝ)+5/4 by ring,
      show (n:ℝ)+1+3/4 = (n:ℝ)+7/4 by ring]
    simp only [Complex.real_smul]
    push_cast
    ring
  rw [he]
  unfold C at hB
  convert hB using 1 <;> ring

end Manuscript15.ModularPythagorean20261129
#print axioms Manuscript15.ModularPythagorean20261129.triple_exact
#print axioms Manuscript15.ModularPythagorean20261129.triple_primitive
#print axioms Manuscript15.ModularPythagorean20261129.alpha3_sin
#print axioms Manuscript15.ModularPythagorean20261129.phase_exact
#print axioms Manuscript15.ModularPythagorean20261129.alpha3_phase
#print axioms Manuscript15.ModularPythagorean20261129.full_displacement_square
#print axioms Manuscript15.ModularPythagorean20261129.displacement_cosine
#print axioms Manuscript15.ModularPythagorean20261129.displacement_sine
#print axioms Manuscript15.ModularPythagorean20261129.displacement_L_angle
#print axioms Manuscript15.ModularPythagorean20261129.paired_increment_sharp
#print axioms Manuscript15.ModularPythagorean20261129.lerch_increment_sharp
