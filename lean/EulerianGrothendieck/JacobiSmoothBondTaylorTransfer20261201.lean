import EulerianGrothendieck.RecurrenceAllOrder20261127
import Mathlib.Analysis.Calculus.Taylor

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 1000000

noncomputable section
open Finset Set
namespace M12SmoothBondTaylorTransfer
open M12RecurrenceAllOrder

def ordinaryTaylor (f : ℝ → ℝ) (n : ℕ) (a x : ℝ) : ℝ :=
  ∑ d ∈ range (n+1), ((x-a)^d/(d.factorial:ℝ))*iteratedDeriv d f a

/-- Genuine global Taylor estimate of a smooth real profile, with the
ordinary iterated derivatives used by the manuscript's bond jets. -/
theorem ordinaryTaylor_remainder (f : ℝ → ℝ) (n : ℕ) (a x C : ℝ)
    (hC : 0 ≤ C) (hf : ContDiff ℝ (n+1:ℕ) f)
    (hb : ∀ y, |iteratedDeriv (n+1) f y| ≤ C) :
    |f x-ordinaryTaylor f n a x| ≤ C*|x-a|^(n+1)/((n+1).factorial:ℝ) := by
  by_cases hx : a=x
  · subst x
    unfold ordinaryTaylor
    rw [Finset.sum_range_succ']
    simp [zero_pow (Nat.succ_ne_zero _),iteratedDeriv_zero]
  · obtain ⟨y,hy,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n:=n) hx hf.contDiffOn
    have hpoly : taylorWithinEval f n (uIcc a x) a x = ordinaryTaylor f n a x := by
      rw [taylor_within_apply]
      unfold ordinaryTaylor
      apply Finset.sum_congr rfl
      intro d hd
      have hdiff : ContDiffAt ℝ d f a := hf.contDiffAt.of_le (by
        have := Finset.mem_range.mp hd
        exact_mod_cast (show d ≤ n+1 by omega))
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx) hdiff left_mem_uIcc]
      simp only [smul_eq_mul,div_eq_mul_inv]
      ring
    rw [← hpoly,he,abs_div,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ ((n+1).factorial:ℝ))]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb y) (by positivity)) (by positivity)

/-- Reindexing the exact triangular double sum by total Taylor degree.
No infinite series is used. -/
theorem triangular_sum (F : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ range N, ∑ d ∈ range (N-k), F k d) =
      ∑ q ∈ range N, ∑ k ∈ range (q+1), F k (q-k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have he : (∑ k ∈ range N, ∑ d ∈ range (N+1-k), F k d) =
        (∑ k ∈ range N, ∑ d ∈ range (N-k), F k d) +
          ∑ k ∈ range N, F k (N-k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show N+1-k=N-k+1 by omega,Finset.sum_range_succ]
    calc
      _ = (∑ k ∈ range N, ∑ d ∈ range (N+1-k), F k d) +
          ∑ d ∈ range (N+1-N), F N d := by rw [Finset.sum_range_succ]
      _ = (∑ q ∈ range N, ∑ k ∈ range (q+1), F k (q-k)) +
          ((∑ k ∈ range N, F k (N-k))+F N 0) := by
        rw [he,ih,show N+1-N=1 by omega,Finset.sum_range_one]
        abel
      _ = _ := by
        rw [Finset.sum_range_succ]
        congr 1
        rw [Finset.sum_range_succ,Nat.sub_self]

def smoothBond (b : ℕ → ℝ → ℝ) (N : ℕ) (α h : ℝ) (m : ℤ) : ℝ :=
  ∑ k ∈ range N, h^k*b k (α+(m:ℝ)*h)

def profileJet (b : ℕ → ℝ → ℝ) (α : ℝ) (q d : ℕ) : ℝ :=
  iteratedDeriv d (b q) α

def bondTaylor (b : ℕ → ℝ → ℝ) (N : ℕ) (α h : ℝ) (m : ℤ) : ℝ :=
  ∑ q ∈ range N, h^q*localBond (profileJet b α) q m

theorem bondTaylor_exact (b : ℕ → ℝ → ℝ) (N : ℕ) (α h : ℝ) (m : ℤ) :
    bondTaylor b N α h m =
      ∑ k ∈ range N, h^k*∑ d ∈ range (N-k),
        (((m:ℝ)*h)^d/(d.factorial:ℝ))*iteratedDeriv d (b k) α := by
  let F := fun k d : ℕ =>
    h^(k+d)*((m:ℝ)^d/(d.factorial:ℝ))*iteratedDeriv d (b k) α
  calc
    _ = ∑ q ∈ range N, ∑ k ∈ range (q+1), F k (q-k) := by
      unfold bondTaylor localBond
      apply Finset.sum_congr rfl
      intro q hq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      unfold F profileJet
      rw [show k+(q-k)=q by omega]
      ring
    _ = ∑ k ∈ range N, ∑ d ∈ range (N-k), F k d :=
      (triangular_sum F N).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      unfold F
      rw [pow_add,mul_pow]
      ring

/-- The actual smooth approximate bond satisfies the literal manuscript
Taylor array with an explicit h^N polynomial-growth error. The bound is
global in the integer displacement and uniform in the center. -/
theorem smoothBond_taylor_uniform (b : ℕ → ℝ → ℝ) (N : ℕ)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k)
    (hs : ∀ k, ContDiff ℝ ⊤ (b k))
    (hder : ∀ k < N, ∀ x, |iteratedDeriv (N-k) (b k) x| ≤ A k)
    (α h : ℝ) (hh : 0 ≤ h) (m : ℤ) :
    |smoothBond b N α h m-bondTaylor b N α h m| ≤
      h^N*(∑ k ∈ range N, A k)*(1+|(m:ℝ)|)^N := by
  rw [bondTaylor_exact]
  unfold smoothBond
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_range.mp hk
  let n := N-k-1
  have hn : n+1=N-k := by dsimp [n]; omega
  have he := ordinaryTaylor_remainder (b k) n α (α+(m:ℝ)*h) (A k)
    (hA k) ((hs k).of_le le_top) (by rw [hn]; exact hder k hk')
  unfold ordinaryTaylor at he
  rw [hn,show α+(m:ℝ)*h-α=(m:ℝ)*h by ring] at he
  rw [← mul_sub,abs_mul,abs_pow,abs_of_nonneg hh]
  calc
    _ ≤ h^k*(A k*|(m:ℝ)*h|^(N-k)/((N-k).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left he (pow_nonneg hh _)
    _ = h^N*A k*(|(m:ℝ)|^(N-k)/((N-k).factorial:ℝ)) := by
      rw [abs_mul,abs_of_nonneg hh,mul_pow]
      have hp : h^k*h^(N-k)=h^N := by rw [← pow_add,show k+(N-k)=N by omega]
      calc
        _ = (h^k*h^(N-k))*A k*(|(m:ℝ)|^(N-k)/((N-k).factorial:ℝ)) := by ring
        _ = _ := by rw [hp]
    _ ≤ h^N*A k*(1+|(m:ℝ)|)^N := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hh _) (hA k))
      have hfac : (1:ℝ) ≤ ((N-k).factorial:ℝ) := by
        exact_mod_cast Nat.factorial_pos (N-k)
      have hp : |(m:ℝ)|^(N-k) ≤ (1+|(m:ℝ)|)^N := by
        calc
          _ ≤ (1+|(m:ℝ)|)^(N-k) :=
            pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
          _ ≤ _ := pow_le_pow_right₀ (by linarith [abs_nonneg (m:ℝ)]) (by omega)
      exact (div_le_self (by positivity) hfac).trans hp

/-- Elementary power estimate underlying the all-order weighted Schur
bound. The exponent p is arbitrary, rather than fixed at first order. -/
theorem power_difference_le (Q : ℝ) (hQ : 1 ≤ Q) (p : ℕ) :
    Q^p-1 ≤ (p:ℝ)*(Q-1)*Q^(p-1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    by_cases hp : p=0
    · subst p; simp
    · have hq : 0 ≤ Q := zero_le_one.trans hQ
      have hp1 : p-1+1=p := by omega
      have hmul := mul_le_mul_of_nonneg_left ih hq
      have hpw : 1 ≤ Q^p := one_le_pow₀ hQ
      have haux := mul_le_mul_of_nonneg_left hpw (sub_nonneg.mpr hQ)
      calc
        _ = Q*(Q^p-1)+(Q-1) := by rw [pow_succ']; ring
        _ ≤ Q*((p:ℝ)*(Q-1)*Q^(p-1))+(Q-1) := add_le_add_right hmul _
        _ = (p:ℝ)*(Q-1)*Q^p+(Q-1) := by
          have he : Q^(p-1)*Q=Q^p := by rw [← pow_succ, hp1]
          calc
            _ = (p:ℝ)*(Q-1)*(Q^(p-1)*Q)+(Q-1) := by ring
            _ = _ := by rw [he]
        _ ≤ (p:ℝ)*(Q-1)*Q^p+(Q-1)*Q^p := by rw [mul_one] at haux; linarith only [haux]
        _ = _ := by rw [Nat.add_sub_cancel]; push_cast; ring

theorem power_ratio_bound (Q : ℝ) (hQ : 1 ≤ Q) (p : ℕ) (hp : 2 ≤ p) :
    (Q^p-1)^2/Q^p ≤ (p:ℝ)^2*(Q-1)^2*Q^(p-2) := by
  have hpos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ
  have ha : 0 ≤ Q^p-1 := sub_nonneg.mpr (one_le_pow₀ hQ)
  have hb : Q^p-1 ≤ (p:ℝ)*(Q-1)*Q^(p-1) := power_difference_le Q hQ p
  apply (div_le_iff₀ (pow_pos hpos p)).2
  calc
    _ ≤ ((p:ℝ)*(Q-1)*Q^(p-1))^2 := pow_le_pow_left₀ ha hb 2
    _ = _ := by
      rw [mul_pow,mul_pow,← pow_mul,show (p-1)*2=(p-2)+p by omega,pow_add]
      ring

/-- Exact weighted transfer from the coercive quadratic form and the
residual estimate, using a pointwise Young inequality. -/
theorem weighted_transfer_all_orders (W : Finset ℤ) (j : ℤ)
    (hj : j ∈ W) (w d r : ℤ → ℝ) (hw : ∀ k ∈ W, 0 ≤ w k)
    (hwj : w j=1) (μ D h : ℝ) (hμ : 0 < μ) (hD : 0 ≤ D)
    (hh : 0 ≤ h) (N : ℕ)
    (hco : (μ/2)*(∑ k ∈ W, w k*(d k)^2) ≤ ∑ k ∈ W, w k*d k*r k)
    (hr : (∑ k ∈ W, w k*(r k)^2) ≤ D^2*h^(2*N)) :
    |d j| ≤ 2*D/μ*h^N := by
  let E := ∑ k ∈ W, w k*(d k)^2
  let F := ∑ k ∈ W, w k*(r k)^2
  have hy (k : ℤ) (hk : k ∈ W) :
      w k*d k*r k ≤ (μ/4)*(w k*(d k)^2)+(1/μ)*(w k*(r k)^2) := by
    have hp : d k*r k ≤ (μ^2*(d k)^2/4+(r k)^2)/μ := by
      apply (le_div_iff₀ hμ).2
      nlinarith [sq_nonneg (μ*d k/2-r k)]
    have hp' := mul_le_mul_of_nonneg_left hp (hw k hk)
    calc
      _ = w k*(d k*r k) := by ring
      _ ≤ _ := hp'
      _ = _ := by field_simp [ne_of_gt hμ] <;> ring
  have hs := Finset.sum_le_sum (s:=W) hy
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hs
  change (μ/2)*E ≤ _ at hco
  change (∑ k ∈ W, w k*d k*r k) ≤ (μ/4)*E+(1/μ)*F at hs
  change F ≤ D^2*h^(2*N) at hr
  have hE : (μ/4)*E ≤ F/μ := by
    rw [one_div_mul_eq_div] at hs
    linarith [hco.trans hs]
  have hm := mul_le_mul_of_nonneg_right hE (show 0 ≤ 4*μ by positivity)
  have he : (μ/4)*E*(4*μ)=E*μ^2 := by ring
  have hf : F/μ*(4*μ)=4*F := by field_simp [ne_of_gt hμ] <;> ring
  rw [he,hf] at hm
  have hc : (d j)^2 ≤ E := by
    have ha := Finset.single_le_sum (f:=fun k => w k*(d k)^2)
      (fun k hk => mul_nonneg (hw k hk) (sq_nonneg _)) hj
    simpa [hwj,E] using ha
  have hsq : (d j)^2*μ^2 ≤ 4*(D^2*h^(2*N)) :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg μ)).trans
      (hm.trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
  have hsq' : |d j|^2 ≤ (2*D/μ*h^N)^2 := by
    rw [sq_abs]
    -- multiply the desired inequality by the positive squared coercivity
    have hiden : (2*D/μ*h^N)^2*μ^2=4*(D^2*h^(2*N)) := by
      rw [show 2*N=N*2 by omega,pow_mul]
      field_simp [ne_of_gt hμ]
      ring
    rw [← hiden] at hsq
    exact le_of_mul_le_mul_right hsq (pow_pos hμ 2)
  nlinarith [abs_nonneg (d j),show 0 ≤ 2*D/μ*h^N by positivity]

end M12SmoothBondTaylorTransfer
#print axioms M12SmoothBondTaylorTransfer.ordinaryTaylor_remainder
#print axioms M12SmoothBondTaylorTransfer.triangular_sum
#print axioms M12SmoothBondTaylorTransfer.bondTaylor_exact
#print axioms M12SmoothBondTaylorTransfer.smoothBond_taylor_uniform
#print axioms M12SmoothBondTaylorTransfer.power_difference_le
#print axioms M12SmoothBondTaylorTransfer.power_ratio_bound
#print axioms M12SmoothBondTaylorTransfer.weighted_transfer_all_orders
