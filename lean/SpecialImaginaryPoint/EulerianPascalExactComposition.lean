import SpecialImaginaryPoint.EulerianPascalPadicTail

open scoped BigOperators
open Filter Topology
noncomputable section
namespace Manuscript14PascalPadic
variable {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 4000000

def cCoeff (k : ℕ) : ℚ_[p] := greenCoeff k / (16:ℚ_[p])^k

def ratioA (P : ℚ_[p]) (j : ℕ) : ℚ_[p] :=
  (1-(P/(2*(j:ℚ_[p])+1))^2)/(1-P/((j:ℚ_[p])+1))

def ratioD (P : ℚ_[p]) (j : ℕ) : ℚ_[p] :=
  (1-P/(2*(j:ℚ_[p])+1))*(1-3*(P/(2*(j:ℚ_[p])+1)))/(1-P/((j:ℚ_[p])+1))

theorem cCoeff_succ (k : ℕ) :
    cCoeff (p := p) (k+1) =
      cCoeff k * (2*(k:ℚ_[p])+1)^2/(4*((k:ℚ_[p])+1)^2) := by
  have h : ((k:ℚ_[p])+1)*(Nat.centralBinom (k+1):ℚ_[p]) =
      2*(2*(k:ℚ_[p])+1)*(Nat.centralBinom k:ℚ_[p]) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hk : (k:ℚ_[p])+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have h' : (Nat.centralBinom (k+1):ℚ_[p]) =
      2*(2*(k:ℚ_[p])+1)*(Nat.centralBinom k:ℚ_[p])/((k:ℚ_[p])+1) :=
    (eq_div_iff hk).2 (by rw [mul_comm]; exact h)
  unfold cCoeff greenCoeff
  simp only [← Nat.centralBinom_eq_two_mul_choose,pow_succ]
  rw [h']
  field_simp [hk]
  ring

theorem coeff_product_A (P : ℚ_[p]) (k : ℕ)
    (h : ∀ j < k, (j:ℚ_[p])+1 ≠ P) :
    aCoeff P k = cCoeff k * ∏ j ∈ Finset.range k, ratioA P j := by
  induction k with
  | zero => simp [aCoeff,cCoeff,greenCoeff]
  | succ k ih =>
    rw [aCoeff,Finset.prod_range_succ,← aCoeff,ih (fun j hj => h j (by omega)),
      cCoeff_succ,Finset.prod_range_succ]
    have h1 : (k:ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2 : 2*(k:ℚ_[p])+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
    have h3 : (k:ℚ_[p])+1-P ≠ 0 := sub_ne_zero.mpr (h k (by omega))
    have h4 : 1-P/((k:ℚ_[p])+1) ≠ 0 := by
      intro he
      have hh := sub_eq_zero.mp he
      exact (h k (by omega)) (by rw [eq_div_iff h1] at hh; simpa using hh)
    unfold ratioA
    field_simp [h1,h2,h3,h4]
    ring

theorem coeff_product_D (P : ℚ_[p]) (k : ℕ)
    (h : ∀ j < k, (j:ℚ_[p])+1 ≠ P) :
    bCoeff P k = cCoeff k * ∏ j ∈ Finset.range k, ratioD P j := by
  induction k with
  | zero => simp [bCoeff,cCoeff,greenCoeff]
  | succ k ih =>
    rw [bCoeff,Finset.prod_range_succ,← bCoeff,ih (fun j hj => h j (by omega)),
      cCoeff_succ,Finset.prod_range_succ]
    have h1 : (k:ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h2 : 2*(k:ℚ_[p])+1 ≠ 0 := by exact_mod_cast (show 2*k+1 ≠ 0 by omega)
    have h3 : (k:ℚ_[p])+1-P ≠ 0 := sub_ne_zero.mpr (h k (by omega))
    have h4 : 1-P/((k:ℚ_[p])+1) ≠ 0 := by
      intro he
      have hh := sub_eq_zero.mp he
      exact (h k (by omega)) (by rw [eq_div_iff h1] at hh; simpa using hh)
    unfold ratioD
    field_simp [h1,h2,h3,h4]
    ring

theorem norm_two_unit (hpodd : 2 < p) : ‖(2:ℚ_[p])‖=1 := by
  have hp : p.Prime := Fact.out
  have h : p.Coprime 2 := by
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact (not_le_of_gt hpodd) (Nat.le_of_dvd (by decide) hd)
  simpa using (Padic.norm_natCast_eq_one_iff (p:=p) (n:=2)).2 h

theorem norm_sixteen_unit (hpodd : 2 < p) : ‖(16:ℚ_[p])‖=1 := by
  rw [show (16:ℚ_[p])=(2:ℚ_[p])^4 by norm_num,norm_pow,norm_two_unit hpodd,one_pow]

theorem cCoeff_norm_le (hpodd : 2 < p) (k : ℕ) : ‖cCoeff (p:=p) k‖≤1 := by
  rw [cCoeff,norm_div,norm_pow,norm_sixteen_unit hpodd,one_pow,div_one]
  exact greenCoeff_norm_le_one k

theorem prime_ratio_norm_le (n a s : ℕ) (ha : a ≠ 0)
    (hs : padicValNat p a ≤ s) (hsn : s < n) :
    ‖(p:ℚ_[p])^n/(a:ℚ_[p])‖ ≤ ‖(p:ℚ_[p])‖^(n-s) := by
  have hp : p.Prime := Fact.out
  have ha' : (a:ℚ_[p]) ≠ 0 := by exact_mod_cast ha
  have hpos : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hle : (1:ℝ)≤p := by exact_mod_cast hp.one_lt.le
  rw [norm_div,Padic.norm_p_pow,Padic.norm_eq_zpow_neg_valuation ha',
    Padic.valuation_natCast,Padic.norm_p,← zpow_sub₀ hpos.ne']
  rw [← inv_pow,← zpow_natCast,← zpow_neg]
  apply zpow_le_zpow_right₀ hle
  omega

/-- The terminating range guarantees that neither Pfaff denominator
is divisible by a power as large as P. -/
theorem terminating_index_bounds (hpodd : 2<p) (n k j : ℕ)
    (hk : k≤(p^n-1)/2) (hj : j<k) :
    padicValNat p (2*j+1) ≤ min (k-1) (n-1) ∧
      padicValNat p (j+1) ≤ min (k-1) (n-1) := by
  have hp : p.Prime := Fact.out
  have hP : 0<p^n := pow_pos hp.pos _
  have ho : 2*j+1<p^n := by omega
  have hc : j+1<p^n := by omega
  exact ⟨le_min (le_trans (odd_denominator_valuation hpodd j) (by omega))
      (by have := nat_valuation_lt_of_lt_pow (p:=p) (by omega : 2*j+1≠0) ho; omega),
    le_min (le_trans (consecutive_denominator_valuation hpodd j) (by omega))
      (by have := nat_valuation_lt_of_lt_pow (p:=p) (by omega : j+1≠0) hc; omega)⟩

theorem terminating_coeff_errors (hpodd : 2<p) (n k : ℕ) (hn : 0<n)
    (hk : k≤(p^n-1)/2) :
    ‖aCoeff ((p:ℚ_[p])^n) k-cCoeff k‖ ≤ ‖(p:ℚ_[p])‖^(n-min (k-1) (n-1)) ∧
    ‖bCoeff ((p:ℚ_[p])^n) k-cCoeff k‖ ≤ ‖(p:ℚ_[p])‖^(n-min (k-1) (n-1)) := by
  let P : ℚ_[p] := (p:ℚ_[p])^n
  let s := min (k-1) (n-1)
  let δ := ‖(p:ℚ_[p])‖^(n-s)
  have hs : s<n := by dsimp [s]; omega
  have hδ : 0≤δ := by positivity
  have hδ1 : δ<1 := pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by omega)
  have hrat : ∀ j<k, ‖P/(2*(j:ℚ_[p])+1)‖≤δ ∧ ‖P/((j:ℚ_[p])+1)‖≤δ := by
    intro j hj
    have hb := terminating_index_bounds hpodd n k j hk hj
    constructor
    · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
        prime_ratio_norm_le (p:=p) n (2*j+1) s (by omega) hb.1 hs
    · simpa only [Nat.cast_add,Nat.cast_one] using
        prime_ratio_norm_le (p:=p) n (j+1) s (by omega) hb.2 hs
  have hden : ∀ j<k, (j:ℚ_[p])+1≠P := by
    intro j hj he
    have hne : (j:ℚ_[p])+1≠0 := by exact_mod_cast Nat.succ_ne_zero j
    have hh := (hrat j hj).2
    rw [← he,div_self hne,norm_one] at hh
    exact (not_le_of_gt hδ1) hh
  have ha := product_error_norm_le hδ hδ1.le (ratioA P) k
    (fun j hj => pfaff_ratio_a_bound _ _ hδ hδ1 (hrat j hj).1 (hrat j hj).2)
  have hd := product_error_norm_le hδ hδ1.le (ratioD P) k
    (fun j hj => pfaff_ratio_b_bound _ _ hδ hδ1 (hrat j hj).1 (hrat j hj).2)
  rw [coeff_product_A P k hden,coeff_product_D P k hden]
  constructor
  · rw [← mul_sub_one,norm_mul]
    exact (mul_le_mul (cCoeff_norm_le hpodd k) ha (norm_nonneg _) zero_le_one).trans (by simp)
  · rw [← mul_sub_one,norm_mul]
    exact (mul_le_mul (cCoeff_norm_le hpodd k) hd (norm_nonneg _) zero_le_one).trans (by simp)

theorem terminating_coeff_integral (hpodd : 2<p) (n k : ℕ) (hn : 0<n)
    (hk : k≤(p^n-1)/2) :
    ‖aCoeff ((p:ℚ_[p])^n) k‖≤1 ∧ ‖bCoeff ((p:ℚ_[p])^n) k‖≤1 := by
  have h := terminating_coeff_errors hpodd n k hn hk
  have hδ : ‖(p:ℚ_[p])‖^(n-min (k-1) (n-1))≤1 :=
    pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
  constructor
  · have ha := Padic.nonarchimedean
      (aCoeff ((p:ℚ_[p])^n) k-cCoeff k) (cCoeff k)
    rw [sub_add_cancel] at ha
    exact ha.trans (max_le (h.1.trans hδ) (cCoeff_norm_le hpodd k))
  · have ha := Padic.nonarchimedean
      (bCoeff ((p:ℚ_[p])^n) k-cCoeff k) (cCoeff k)
    rw [sub_add_cancel] at ha
    exact ha.trans (max_le (h.2.trans hδ) (cCoeff_norm_le hpodd k))

/-- Norm form of the higher-coefficient estimate, independent of a
tail-bound hypothesis. -/
theorem higher_term_error (hpodd : 2<p) (n k : ℕ) (hn : 0<n) (hk2 : 2≤k)
    (hk : k≤(p^n-1)/2) (z : ℚ_[p])
    (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    ‖(aCoeff ((p:ℚ_[p])^n) k-cCoeff k)*z^k‖≤‖(p:ℚ_[p])‖^(n+1)*‖z‖ ∧
    ‖(bCoeff ((p:ℚ_[p])^n) k-cCoeff k)*z^k‖≤‖(p:ℚ_[p])‖^(n+1)*‖z‖ := by
  let s := min (k-1) (n-1)
  let r := ‖(p:ℚ_[p])‖
  have hr : 0≤r := norm_nonneg _
  have hr1 : r≤1 := Padic.norm_p_lt_one.le
  have hs : s<n := by dsimp [s]; omega
  have hp : ‖z‖^(k-1)≤r^(2*(k-1)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hpow : r^(n-s+2*(k-1))≤r^(n+1) := by
    apply pow_le_pow_right_of_le_one₀ hr hr1
    dsimp [s]
    omega
  have hb : r^(n-s)*‖z‖^k≤r^(n+1)*‖z‖ := by
    rw [show k=(k-1)+1 by omega,pow_succ,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (norm_nonneg _)).trans ?_
    rw [← pow_add]
    exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  have h := terminating_coeff_errors hpodd n k hn hk
  constructor <;> rw [norm_mul,norm_pow]
  · exact (mul_le_mul_of_nonneg_right h.1 (by positivity)).trans hb
  · exact (mul_le_mul_of_nonneg_right h.2 (by positivity)).trans hb

def gaussF (z : ℚ_[p]) : ℚ_[p] := ∑' k : ℕ, cCoeff k*z^k

theorem gaussF_summable (hpodd : 2<p) (z : ℚ_[p]) (hz : ‖z‖<1) :
    Summable (fun k : ℕ => cCoeff k*z^k) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro k
  rw [norm_mul,norm_pow]
  simpa using mul_le_mul_of_nonneg_right (cCoeff_norm_le hpodd k) (pow_nonneg (norm_nonneg z) k)

theorem gaussF_tail (hpodd : 2<p) (z : ℚ_[p]) (hz : ‖z‖<1) (N : ℕ) :
    ‖gaussF z-∑ k ∈ Finset.range N, cCoeff k*z^k‖≤‖z‖^N := by
  let f : ℕ → ℚ_[p] := fun k => cCoeff (k+N)*z^(k+N)
  have hs : Summable f := (summable_nat_add_iff N).2 (gaussF_summable hpodd z hz)
  have h := (gaussF_summable hpodd z hz).sum_add_tsum_nat_add N
  change (∑ k ∈ Finset.range N, cCoeff k*z^k)+(∑' k, f k)=gaussF z at h
  rw [← h,add_sub_cancel_left]
  apply tail_limit_norm_le f _ (by positivity) _ hs.hasSum.tendsto_sum_nat
  intro k
  unfold f
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_right (cCoeff_norm_le hpodd (k+N)) (by positivity)).trans ?_
  rw [one_mul,pow_add]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg z) hz.le : ‖z‖^k≤1) (pow_nonneg (norm_nonneg z) N)

theorem gaussF_green_substitution (q : ℚ_[p]) : gaussF (16*q^2)=greenR q := by
  unfold gaussF greenR
  apply tsum_congr
  intro k
  unfold cCoeff
  rw [mul_pow,← pow_mul]
  have h : (16:ℚ_[p])^k≠0 := pow_ne_zero _ (by norm_num)
  field_simp [h]

/-- Explicit unconditional bound on the terminating degree. -/
theorem terminating_degree_ge (hpodd : 2<p) (n : ℕ) : n≤(p^n-1)/2 := by
  have h : 2*n+1≤p^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (show 2*(n+1)+1≤(2*n+1)*p by nlinarith).trans (Nat.mul_le_mul_right p ih)
  omega

end Manuscript14PascalPadic
#print axioms Manuscript14PascalPadic.cCoeff_succ
#print axioms Manuscript14PascalPadic.coeff_product_A
#print axioms Manuscript14PascalPadic.coeff_product_D
#print axioms Manuscript14PascalPadic.norm_two_unit
#print axioms Manuscript14PascalPadic.norm_sixteen_unit
#print axioms Manuscript14PascalPadic.cCoeff_norm_le
#print axioms Manuscript14PascalPadic.prime_ratio_norm_le
#print axioms Manuscript14PascalPadic.terminating_index_bounds
#print axioms Manuscript14PascalPadic.terminating_coeff_errors
#print axioms Manuscript14PascalPadic.terminating_coeff_integral
#print axioms Manuscript14PascalPadic.higher_term_error
#print axioms Manuscript14PascalPadic.gaussF_summable
#print axioms Manuscript14PascalPadic.gaussF_tail
#print axioms Manuscript14PascalPadic.gaussF_green_substitution
#print axioms Manuscript14PascalPadic.terminating_degree_ge
