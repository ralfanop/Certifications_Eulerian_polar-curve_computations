import Mathlib
import EulerianGrothendieck.ModularImaginaryLength20261129

/-! M15 §7.11, equations (336)–(345).
The entire-function series is indexed from zero, with exponent n+1.
The convexity statement below verifies the actual analytic criterion, not
an assertion about the original polar curve. -/
noncomputable section
open Set Filter
open scoped Topology
namespace Manuscript15.ModularRabotnov20261129

def term (n : ℕ) (w : ℂ) : ℂ :=
  w^(n+1)/((4:ℂ)^n * ((2*n+1).factorial:ℂ))
def FE (w : ℂ) : ℂ := ∑' n : ℕ, term n w
def CH (w : ℂ) : ℂ :=
  ∑' n : ℕ, w^n/((4:ℂ)^n*((2*n).factorial:ℂ))

theorem FE_hasSum_square (t : ℂ) :
    HasSum (fun n => term n (t^2)) (2*t*Complex.sinh (t/2)) := by
  have h := (Complex.hasSum_sinh (t/2)).mul_left (2*t)
  convert h using 1
  funext n
  unfold term
  have hf : (((2*n+1).factorial:ℕ):ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (2*n+1)
  have hp : (4:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2:ℂ)^(2*n+1)=4^n*2 := by
    rw [pow_succ,pow_mul]
    norm_num
  have ht : (t^2)^(n+1)=t^(2*n+1)*t := by
    rw [← pow_mul,← pow_succ]
    congr 1
    omega
  rw [div_pow,h2,ht]
  field_simp [hf,hp] <;> ring

theorem FE_square (t : ℂ) :
    FE (t^2)=2*t*Complex.sinh (t/2) :=
  (FE_hasSum_square t).tsum_eq

theorem FE_summable (w : ℂ) : Summable (fun n => term n w) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < (2:ℕ))
  rw [← ht]
  exact (FE_hasSum_square t).summable

theorem FE_zero : FE 0=0 := by simp [FE,term]

theorem CH_square (t : ℂ) : CH (t^2)=Complex.cosh (t/2) := by
  rw [Complex.cosh_eq_tsum,CH]
  apply tsum_congr
  intro n
  simp only [div_pow,pow_mul]
  norm_num
  <;> rw [div_div]

theorem FE_dilation (w : ℂ) : FE (4*w)=4*FE w*CH w := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < (2:ℕ))
  rw [← ht,show (4:ℂ)*t^2=(2*t)^2 by ring,FE_square,FE_square,CH_square,
      show 2*t/2=2*(t/2) by ring,Complex.sinh_two_mul]
  ring

def rE (z : ℂ) : ℂ := if z=0 then 1 else Complex.sin (z/2)/(z/2)

theorem FE_profile (t : ℂ) : FE (t^2)=t^2*rE (Complex.I*t) := by
  by_cases ht : t=0
  · simp [ht,FE_zero]
  have hi : Complex.I*t ≠ 0 := mul_ne_zero Complex.I_ne_zero ht
  rw [FE_square,rE,if_neg hi,show Complex.I*t/2=(t/2)*Complex.I by ring,
    Complex.sin_mul_I]
  field_simp [ht,Complex.I_ne_zero] <;> ring

def Rone (beta w : ℂ) : ℂ :=
  ∑' n : ℕ, beta^n*w^(n+1)/((2*n+1).factorial:ℂ)

theorem FE_rescale (rho w : ℂ) (hr : rho ≠ 0) :
    FE (rho*w)/rho=Rone (rho/4) w := by
  rw [FE,Rone,← tsum_div_const]
  apply tsum_congr
  intro n
  unfold term
  rw [mul_pow,div_pow,pow_succ rho]
  field_simp [hr] <;> ring

def u (n : ℕ) : ℝ := ((n:ℝ)+2)^2/((2*n+3).factorial:ℝ)

theorem u_nonneg (n : ℕ) : 0 ≤ u n := by unfold u; positivity

theorem u_zero : u 0=2/3 := by norm_num [u]

theorem u_ratio (n : ℕ) : u (n+1) ≤ (9/80:ℝ)*u n := by
  unfold u
  rw [show 2*(n+1)+3=(2*n+3)+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have hd : (0:ℝ) < ((2*n+3).factorial:ℝ) := by positivity
  have h : 0 ≤ 9*((n:ℝ)+2)^2*(2*n+4)*(2*n+5)-80*((n:ℝ)+3)^2 := by
    rw [show 9*((n:ℝ)+2)^2*(2*n+4)*(2*n+5)-80*((n:ℝ)+3)^2 =
      36*(n:ℝ)^4+306*(n:ℝ)^3+892*(n:ℝ)^2+888*(n:ℝ) by ring]
    positivity
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hd).2
  have h' : ((n:ℝ)+3)^2 ≤ (9/80:ℝ)*((n:ℝ)+2)^2*(2*n+4)*(2*n+5) := by
    nlinarith only [h]
  convert mul_le_mul_of_nonneg_right h' hd.le using 1 <;> ring

theorem u_geometric (n : ℕ) : u n ≤ (2/3:ℝ)*(9/80:ℝ)^n := by
  induction n with
  | zero => simp [u_zero]
  | succ n ih =>
    calc
      u (n+1) ≤ (9/80:ℝ)*u n := u_ratio n
      _ ≤ (9/80:ℝ)*((2/3:ℝ)*(9/80:ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem u_summable : Summable u := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_abs_lt_one (by norm_num : |(9/80:ℝ)|<1)).mul_left (2/3:ℝ))
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (u_nonneg n)]
  exact u_geometric n

theorem u_sum_bound : (∑' n, u n) ≤ 160/213 := by
  have hg := (hasSum_geometric_of_abs_lt_one (by norm_num : |(9/80:ℝ)|<1)).mul_left (2/3:ℝ)
  have h := u_summable.tsum_le_tsum u_geometric hg.summable
  rw [hg.tsum_eq] at h
  norm_num at h
  exact h

theorem criterion_from_bound (d e : ℂ) (h : ‖d-1‖+‖e‖ ≤ 160/213) :
    d ≠ 0 ∧ 0 < (1+e/d).re := by
  have h1 : (1:ℝ) ≤ ‖d-1‖+‖d‖ := by
    have hb := norm_sub_le d (d-1)
    rw [show d-(d-1)=1 by ring,norm_one] at hb
    linarith
  have he : ‖e‖ < ‖d‖ := by linarith
  have hd : d ≠ 0 := by
    intro heq
    rw [heq,norm_zero] at he
    exact (not_lt_of_ge (norm_nonneg _)) he
  refine ⟨hd,?_⟩
  have hq : ‖e/d‖ < 1 := by
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hd)]
    exact he
  have hre := Complex.abs_re_le_norm (e/d)
  rw [Complex.add_re,Complex.one_re]
  linarith [(abs_le.mp hre).1]


def ctail (n : ℕ) : ℂ := 1/((4:ℂ)^(n+1)*((2*n+3).factorial:ℂ))
def tail (n : ℕ) (w : ℂ) : ℂ := ctail n*w^(n+2)
def dtail (n : ℕ) (w : ℂ) : ℂ := ctail n*(n+2)*w^(n+1)
def ddtail (n : ℕ) (w : ℂ) : ℂ := ctail n*(n+2)*(n+1)*w^n

theorem tail_eq (n : ℕ) (w : ℂ) : tail n w=term (n+1) w := by
  unfold tail ctail term
  rw [show 2*(n+1)+1=2*n+3 by omega]
  ring

theorem FE_eq_tail (w : ℂ) : FE w=w+∑' n, tail n w := by
  unfold FE
  rw [(FE_summable w).tsum_eq_zero_add]
  simp only [tail_eq,term,pow_zero,pow_one,one_mul,Nat.zero_add,Nat.mul_zero,Nat.factorial_one,Nat.cast_one,div_one]

theorem tail_deriv (n : ℕ) (w : ℂ) : HasDerivAt (tail n) (dtail n w) w := by
  convert (hasDerivAt_pow (n+2) w).const_mul (ctail n) using 1
  · rfl
  · simp [dtail,Nat.cast_add,Nat.cast_ofNat,mul_assoc]

theorem dtail_deriv (n : ℕ) (w : ℂ) : HasDerivAt (dtail n) (ddtail n w) w := by
  convert (hasDerivAt_pow (n+1) w).const_mul (ctail n*(n+2)) using 1
  · rfl
  · simp [ddtail,Nat.cast_add,mul_assoc]

theorem norm_ctail (n : ℕ) : ‖ctail n‖=1/((4:ℝ)^(n+1)*((2*n+3).factorial:ℝ)) := by
  simp [ctail,norm_div,norm_mul,norm_pow,Complex.norm_natCast]

def m1 (n : ℕ) : ℝ := ((n:ℝ)+2)/((2*n+3).factorial:ℝ)
def m2 (n : ℕ) : ℝ := ((n:ℝ)+2)*((n:ℝ)+1)/((2*n+3).factorial:ℝ)

theorem majorant_split (n : ℕ) : m1 n+m2 n=u n := by
  unfold m1 m2 u
  ring

theorem majorant1_summable : Summable m1 := by
  apply Summable.of_norm_bounded u_summable
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold m1; positivity),← majorant_split]
  have h : 0 ≤ m2 n := by unfold m2; positivity
  linarith

theorem majorant2_summable : Summable m2 := by
  apply Summable.of_norm_bounded u_summable
  intro n
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold m2; positivity),← majorant_split]
  have h : 0 ≤ m1 n := by unfold m1; positivity
  linarith

theorem dtail_bound (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 4) : ‖dtail n w‖ ≤ m1 n := by
  unfold dtail
  rw [norm_mul,norm_mul,norm_ctail,norm_pow]
  have hn : ‖(n+2:ℂ)‖=(n:ℝ)+2 := by
    first | simpa only [Nat.cast_add,Nat.cast_ofNat] using (Complex.norm_natCast (n+2)) | simpa only [Nat.cast_add,Nat.cast_ofNat] using (Complex.norm_natCast (n+1))
  rw [hn]
  calc
    _ ≤ (1/((4:ℝ)^(n+1)*((2*n+3).factorial:ℝ)))*((n:ℝ)+2)*4^(n+1) := by
      gcongr
    _ = m1 n := by
      unfold m1
      field_simp <;> ring

theorem ddtail_bound (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 4) : ‖ddtail n w‖ ≤ m2 n/4 := by
  unfold ddtail
  rw [norm_mul,norm_mul,norm_mul,norm_ctail,norm_pow]
  have hn : ‖(n+2:ℂ)‖=(n:ℝ)+2 := by
    first | simpa only [Nat.cast_add,Nat.cast_ofNat] using (Complex.norm_natCast (n+2)) | simpa only [Nat.cast_add,Nat.cast_ofNat] using (Complex.norm_natCast (n+1))
  have hn' : ‖(n+1:ℂ)‖=(n:ℝ)+1 := by
    first | simpa only [Nat.cast_add,Nat.cast_ofNat] using (Complex.norm_natCast (n+2)) | simpa only [Nat.cast_add,Nat.cast_ofNat] using (Complex.norm_natCast (n+1))
  rw [hn,hn']
  calc
    _ ≤ (1/((4:ℝ)^(n+1)*((2*n+3).factorial:ℝ)))*((n:ℝ)+2)*((n:ℝ)+1)*4^n := by
      gcongr
    _ = m2 n/4 := by
      unfold m2
      rw [pow_succ]
      field_simp <;> ring

theorem FE_deriv (w : ℂ) (hw : ‖w‖ < 4) :
    HasDerivAt FE (1+∑' n, dtail n w) w := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := tail) (g' := dtail)
    (t := Metric.ball (0:ℂ) 4) (y₀ := (0:ℂ)) majorant1_summable
    Metric.isOpen_ball (convex_ball (0:ℂ) 4).isPreconnected
    (fun n y _ => tail_deriv n y)
    (fun n y hy => dtail_bound n y (by
      have hh : ‖y‖ < 4 := by simpa [Metric.mem_ball,dist_zero_right] using hy
      exact hh.le))
    (by simp) (by simp [tail]) (by simpa [Metric.mem_ball,dist_zero_right] using hw)
  have hd := (hasDerivAt_id w).add h
  convert hd using 1
  funext z
  exact FE_eq_tail z

theorem FE_second (w : ℂ) (hw : ‖w‖ < 4) :
    HasDerivAt (deriv FE) (∑' n, ddtail n w) w := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := dtail) (g' := ddtail)
    (t := Metric.ball (0:ℂ) 4) (y₀ := (0:ℂ)) (majorant2_summable.div_const 4)
    Metric.isOpen_ball (convex_ball (0:ℂ) 4).isPreconnected
    (fun n y _ => dtail_deriv n y)
    (fun n y hy => ddtail_bound n y (by
      have hh : ‖y‖ < 4 := by simpa [Metric.mem_ball,dist_zero_right] using hy
      exact hh.le))
    (by simp) (by simp [dtail]) (by simpa [Metric.mem_ball,dist_zero_right] using hw)
  have hc := h.const_add 1
  apply hc.congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds w (by linarith : 0 < 4-‖w‖)] with z hz
  have hz' : ‖z‖ < 4 := by
    have hnorm : ‖z-w‖ < 4-‖w‖ := by simpa [Metric.mem_ball,dist_eq_norm] using hz
    have htri := norm_add_le (z-w) w
    rw [sub_add_cancel] at htri
    linarith
  exact (FE_deriv z hz').deriv

theorem actual_derivative_bound (w : ℂ) (hw : ‖w‖ < 4) :
    ‖deriv FE w-1‖+‖w*deriv (deriv FE) w‖ ≤ 160/213 := by
  rw [(FE_deriv w hw).deriv,(FE_second w hw).deriv,add_sub_cancel_left,norm_mul]
  have h1 := tsum_of_norm_bounded majorant1_summable.hasSum
    (fun n => dtail_bound n w hw.le)
  have h2 := tsum_of_norm_bounded (majorant2_summable.div_const 4).hasSum
    (fun n => ddtail_bound n w hw.le)
  rw [tsum_div_const] at h2
  have h3 : ‖w‖*‖∑' n, ddtail n w‖ ≤ ∑' n, m2 n := by
    calc
      _ ≤ 4*‖∑' n, ddtail n w‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)
      _ ≤ _ := by linarith
  have hs := majorant1_summable.tsum_add majorant2_summable
  simp only [majorant_split] at hs
  linarith [u_sum_bound]

theorem actual_convexity_criterion (w : ℂ) (hw : ‖w‖ < 4) :
    deriv FE w ≠ 0 ∧ 0 < (1+w*deriv (deriv FE) w/deriv FE w).re :=
  criterion_from_bound _ _ (actual_derivative_bound w hw)


open M12.ModularImaginaryLength

theorem FE_half :
    FE (1/2)=rE z0/2 := by
  have hs : ((Real.sqrt 2:ℂ)⁻¹)^2=1/2 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have h := FE_profile ((Real.sqrt 2:ℂ)⁻¹)
  rw [hs,show Complex.I*(Real.sqrt 2:ℂ)⁻¹=z0 by simp [z0,div_eq_mul_inv]] at h
  calc
    FE (1/2)= (1/2)*rE z0 := h
    _ = _ := by ring

theorem FE_two : FE 2=2*rE z1 := by
  have hs : (Real.sqrt 2:ℂ)^2=2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have h := FE_profile (Real.sqrt 2:ℂ)
  rw [hs] at h
  exact h

theorem sqrt8_eq : Real.sqrt 8=2*Real.sqrt 2 := by
  rw [show (8:ℝ)=4*2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
  norm_num

theorem FE_half_pos : 0 < (FE (1/2)).re := by
  have h : (0:ℝ)<(Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (by norm_num))
  have hs : ((Real.sqrt 2:ℂ)⁻¹)^2=1/2 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  rw [← hs,FE_square]
  have he : 2*(Real.sqrt 2:ℂ)⁻¹*Complex.sinh ((Real.sqrt 2:ℂ)⁻¹/2)=
      ((2*(Real.sqrt 2)⁻¹*Real.sinh ((Real.sqrt 2)⁻¹/2):ℝ):ℂ) := by
    push_cast
    simp
  rw [he,Complex.ofReal_re]
  exact mul_pos (by positivity) (Real.sinh_pos_iff.mpr (by positivity))

theorem FE_half_ne : FE (1/2)≠0 := by
  intro h
  have hp := FE_half_pos
  rw [h,Complex.zero_re] at hp
  exact (lt_irrefl 0) hp

theorem modular_rabotnov_ratio :
    FE 2/(4*FE (1/2))=Complex.cosh (1/(Real.sqrt 8:ℂ)) ∧
    rE z1/rE z0=Complex.cosh (1/(Real.sqrt 8:ℂ)) := by
  have hs : ((Real.sqrt 2:ℂ)⁻¹)^2=1/2 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hc : CH (1/2)=Complex.cosh (1/(Real.sqrt 8:ℂ)) := by
    rw [← hs,CH_square,sqrt8_eq,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hd := FE_dilation (1/2)
  rw [show (4:ℂ)*(1/2)=2 by norm_num,hc] at hd
  have hr : FE 2/(4*FE (1/2))=Complex.cosh (1/(Real.sqrt 8:ℂ)) := by
    apply (div_eq_iff (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) FE_half_ne)).2
    rw [hd]
    ring
  refine ⟨hr,?_⟩
  rw [FE_half,FE_two] at hr
  have hn : rE z0≠0 := by
    intro hz
    apply FE_half_ne
    rw [FE_half,hz,zero_div]
  calc
    rE z1/rE z0 = (2*rE z1)/(4*(rE z0/2)) := by field_simp [hn] <;> ring
    _ = _ := hr

end Manuscript15.ModularRabotnov20261129

#print axioms Manuscript15.ModularRabotnov20261129.FE_hasSum_square
#print axioms Manuscript15.ModularRabotnov20261129.FE_square
#print axioms Manuscript15.ModularRabotnov20261129.FE_summable
#print axioms Manuscript15.ModularRabotnov20261129.FE_zero
#print axioms Manuscript15.ModularRabotnov20261129.CH_square
#print axioms Manuscript15.ModularRabotnov20261129.FE_dilation
#print axioms Manuscript15.ModularRabotnov20261129.FE_profile
#print axioms Manuscript15.ModularRabotnov20261129.FE_rescale
#print axioms Manuscript15.ModularRabotnov20261129.u_nonneg
#print axioms Manuscript15.ModularRabotnov20261129.u_zero
#print axioms Manuscript15.ModularRabotnov20261129.u_ratio
#print axioms Manuscript15.ModularRabotnov20261129.u_geometric
#print axioms Manuscript15.ModularRabotnov20261129.u_summable
#print axioms Manuscript15.ModularRabotnov20261129.u_sum_bound
#print axioms Manuscript15.ModularRabotnov20261129.criterion_from_bound
#print axioms Manuscript15.ModularRabotnov20261129.tail_eq
#print axioms Manuscript15.ModularRabotnov20261129.FE_eq_tail
#print axioms Manuscript15.ModularRabotnov20261129.tail_deriv
#print axioms Manuscript15.ModularRabotnov20261129.dtail_deriv
#print axioms Manuscript15.ModularRabotnov20261129.norm_ctail
#print axioms Manuscript15.ModularRabotnov20261129.majorant_split
#print axioms Manuscript15.ModularRabotnov20261129.majorant1_summable
#print axioms Manuscript15.ModularRabotnov20261129.majorant2_summable
#print axioms Manuscript15.ModularRabotnov20261129.dtail_bound
#print axioms Manuscript15.ModularRabotnov20261129.ddtail_bound
#print axioms Manuscript15.ModularRabotnov20261129.FE_deriv
#print axioms Manuscript15.ModularRabotnov20261129.FE_second
#print axioms Manuscript15.ModularRabotnov20261129.actual_derivative_bound
#print axioms Manuscript15.ModularRabotnov20261129.actual_convexity_criterion
#print axioms Manuscript15.ModularRabotnov20261129.FE_half
#print axioms Manuscript15.ModularRabotnov20261129.FE_two
#print axioms Manuscript15.ModularRabotnov20261129.sqrt8_eq
#print axioms Manuscript15.ModularRabotnov20261129.FE_half_pos
#print axioms Manuscript15.ModularRabotnov20261129.FE_half_ne
#print axioms Manuscript15.ModularRabotnov20261129.modular_rabotnov_ratio
