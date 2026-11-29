import Mathlib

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
  have hf : (((2*n+1).factorial:ℕ):ℂ) ≠ 0 := by positivity
  have hp : (2:ℂ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [div_pow, pow_succ, pow_mul, show 2*n+1=2*n+1 by rfl]
  simp only [pow_add,pow_one,pow_mul]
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

theorem u_zero : u 0=2/3 := by norm_num [u,Nat.factorial]

theorem u_ratio (n : ℕ) : u (n+1) ≤ (9/80:ℝ)*u n := by
  unfold u
  rw [show 2*(n+1)+3=(2*n+3)+1+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
  push_cast
  have hd : (0:ℝ) < ((2*n+3).factorial:ℝ) := by positivity
  have h : 0 ≤ 9*((n:ℝ)+2)^2*(2*n+4)*(2*n+5)-80*((n:ℝ)+3)^2 := by
    rw [show 9*((n:ℝ)+2)^2*(2*n+4)*(2*n+5)-80*((n:ℝ)+3)^2 =
      36*(n:ℝ)^4+306*(n:ℝ)^3+892*(n:ℝ)^2+888*(n:ℝ) by ring]
    positivity
  apply (le_div_iff₀ (by positivity : 0 < ((2*n+3).factorial:ℝ))).2
  field_simp [hd.ne'] <;> nlinarith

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
