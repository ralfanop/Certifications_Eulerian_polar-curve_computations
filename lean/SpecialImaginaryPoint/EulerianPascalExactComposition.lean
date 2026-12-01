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
    field_simp [h1,h2,h3,h4] <;> ring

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
    field_simp [h1,h2,h3,h4] <;> ring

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
  rw [inv_pow,← zpow_natCast,← zpow_neg]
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
    · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,P,δ] using
        prime_ratio_norm_le (p:=p) n (2*j+1) s (by omega) hb.1 hs
    · simpa only [Nat.cast_add,Nat.cast_one,P,δ] using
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
    exact (mul_le_mul (cCoeff_norm_le hpodd k) ha (norm_nonneg _) zero_le_one).trans (by change 1*δ ≤ δ; rw [one_mul])
  · rw [← mul_sub_one,norm_mul]
    exact (mul_le_mul (cCoeff_norm_le hpodd k) hd (norm_nonneg _) zero_le_one).trans (by change 1*δ ≤ δ; rw [one_mul])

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
private theorem pow_antitone_unit {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    {a b : ℕ} (hab : a ≤ b) : r^b ≤ r^a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (pow_le_one₀ hr hr1 : r^d ≤ 1) (pow_nonneg hr a)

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
    apply pow_antitone_unit hr hr1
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

theorem cCoeff_zero : cCoeff (p:=p) 0=1 := by simp [cCoeff,greenCoeff]
theorem cCoeff_one : cCoeff (p:=p) 1=1/4 := by norm_num [cCoeff,greenCoeff,Nat.choose]

/-- The finite coefficient remainder is derived by separating degrees 0 and 1. -/
theorem finite_linear_remainder (f g : ℕ → ℚ_[p]) (N : ℕ) (hN : 2≤N)
    (z : ℚ_[p]) (h0 : f 0=g 0) (δ : ℝ) (hδ : 0≤δ)
    (h : ∀ k, 2≤k → k<N → ‖(f k-g k)*z^k‖≤δ) :
    ‖(∑ k ∈ Finset.range N, f k*z^k)-(∑ k ∈ Finset.range N, g k*z^k)-
       (f 1-g 1)*z‖≤δ := by
  let d : ℕ → ℚ_[p] := fun k => (f k-g k)*z^k
  have he : (∑ k ∈ Finset.range N, f k*z^k)-(∑ k ∈ Finset.range N, g k*z^k) =
      ∑ k ∈ Finset.range N, d k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact (sub_mul _ _ _).symm
  have hs := Finset.sum_range_add d 2 (N-2)
  rw [show 2+(N-2)=N by omega] at hs
  rw [he,hs]
  have hfirst : (∑ k ∈ Finset.range 2, d k) = (f 1-g 1)*z := by
    norm_num [Finset.sum_range_succ,d,h0]
  rw [hfirst,add_sub_cancel_left]
  have hmask : (∑ k ∈ Finset.range (N-2), d (2+k)) =
      ∑ k ∈ Finset.range (N-2), (if k<N-2 then d (2+k) else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (Finset.mem_range.mp hk)]
  rw [hmask]
  apply partial_sum_norm_le _ hδ
  intro k
  split
  · exact h (2+k) (by omega) (by omega)
  · simpa using hδ

def aPoly (n : ℕ) (z : ℚ_[p]) : ℚ_[p] :=
  ∑ k ∈ Finset.range ((p^n-1)/2+1), aCoeff ((p:ℚ_[p])^n) k*z^k

def dPoly (n : ℕ) (z : ℚ_[p]) : ℚ_[p] :=
  ∑ k ∈ Finset.range ((p^n-1)/2+1), bCoeff ((p:ℚ_[p])^n) k*z^k

theorem padic_radius_pos : 0<‖(p:ℚ_[p])‖ := by
  have hp : p.Prime := Fact.out
  exact norm_pos_iff.mpr (by exact_mod_cast hp.ne_zero)

theorem small_disk_norm_lt_one (z : ℚ_[p]) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) : ‖z‖<1 :=
  hz.trans_lt (pow_lt_one₀ (norm_nonneg _) Padic.norm_p_lt_one (by decide : 2≠0))

theorem small_disk_norm_le_radius (z : ℚ_[p]) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    ‖z‖≤‖(p:ℚ_[p])‖ := by
  have hr := Padic.norm_p_lt_one (p:=p)
  exact hz.trans (by nlinarith [norm_nonneg (p:ℚ_[p])])

theorem truncation_tail_bound (hpodd : 2<p) (n : ℕ) (hn : 0<n)
    (z : ℚ_[p]) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    ‖z‖^((p^n-1)/2+1)≤‖(p:ℚ_[p])‖^(n+1)*‖z‖ := by
  let m := (p^n-1)/2
  let r := ‖(p:ℚ_[p])‖
  have hm : n ≤ m := terminating_degree_ge hpodd n
  have hr : 0≤r := norm_nonneg _
  have h1 : r≤1 := Padic.norm_p_lt_one.le
  have hpow : ‖z‖^m ≤ r^(2*m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have hpow' : r^(2*m) ≤ r^(n+1) :=
    pow_antitone_unit hr h1 (by omega)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (hpow.trans hpow') (norm_nonneg _)

theorem a_linear_bound (hpodd : 2<p) (n : ℕ) (hn : 0<n)
    (z : ℚ_[p]) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    ‖aPoly n z-gaussF z-(p:ℚ_[p])^n*z/4‖≤‖(p:ℚ_[p])‖^(n+1)*‖z‖ := by
  let N := (p^n-1)/2+1
  let P : ℚ_[p] := (p:ℚ_[p])^n
  let δ := ‖(p:ℚ_[p])‖^(n+1)*‖z‖
  have hN : 2≤N := by have := terminating_degree_ge hpodd n; dsimp [N]; omega
  have hP : P≠1 := by
    intro h
    have hh : p^n=1 := by
      dsimp [P] at h
      exact_mod_cast h
    have hh' := terminating_degree_ge hpodd n
    omega
  have hlin : (aCoeff P 1-cCoeff 1)*z=P*z/4 := by
    rw [aCoeff_one P hP,cCoeff_one]
    ring
  have hf := finite_linear_remainder (aCoeff P) (cCoeff (p:=p)) N hN z
    (by simp [aCoeff,cCoeff_zero]) δ (by positivity)
    (fun k hk hkN => (higher_term_error hpodd n k hn hk (by dsimp [N] at hkN; omega) z hz).1)
  rw [hlin] at hf
  have ht := (gaussF_tail hpodd z (small_disk_norm_lt_one z hz) N).trans
    (truncation_tail_bound hpodd n hn z hz)
  let S : ℚ_[p] := ∑ k ∈ Finset.range N, cCoeff k*z^k
  have he : aPoly n z-gaussF z-P*z/4 =
      (aPoly n z-S-P*z/4)+(-(gaussF z-S)) := by ring
  rw [he]
  exact (Padic.nonarchimedean _ _).trans (max_le hf (by simpa only [norm_neg] using ht))

theorem d_linear_bound (hpodd : 2<p) (n : ℕ) (hn : 0<n)
    (z : ℚ_[p]) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    ‖dPoly n z-gaussF z-(-3*(p:ℚ_[p])^n*z/4)‖≤‖(p:ℚ_[p])‖^(n+1)*‖z‖ := by
  let N := (p^n-1)/2+1
  let P : ℚ_[p] := (p:ℚ_[p])^n
  let δ := ‖(p:ℚ_[p])‖^(n+1)*‖z‖
  have hN : 2≤N := by have := terminating_degree_ge hpodd n; dsimp [N]; omega
  have hP : P≠1 := by
    intro h
    have hh : p^n=1 := by
      dsimp [P] at h
      exact_mod_cast h
    have hh' := terminating_degree_ge hpodd n
    omega
  have hlin : (bCoeff P 1-cCoeff 1)*z= -3*P*z/4 := by
    rw [bCoeff_one P hP,cCoeff_one]
    ring
  have hf := finite_linear_remainder (bCoeff P) (cCoeff (p:=p)) N hN z
    (by simp [bCoeff,cCoeff_zero]) δ (by positivity)
    (fun k hk hkN => (higher_term_error hpodd n k hn hk (by dsimp [N] at hkN; omega) z hz).2)
  rw [hlin] at hf
  have ht := (gaussF_tail hpodd z (small_disk_norm_lt_one z hz) N).trans
    (truncation_tail_bound hpodd n hn z hz)
  let S : ℚ_[p] := ∑ k ∈ Finset.range N, cCoeff k*z^k
  have he : dPoly n z-gaussF z-(-3*P*z/4) =
      (dPoly n z-S-(-3*P*z/4))+(-(gaussF z-S)) := by ring
  rw [he]
  exact (Padic.nonarchimedean _ _).trans (max_le hf (by simpa only [norm_neg] using ht))

theorem gaussF_near_one (hpodd : 2<p) (z : ℚ_[p]) (hz : ‖z‖<1) :
    ‖gaussF z-1‖≤‖z‖ := by
  simpa [Finset.sum_range_succ,cCoeff_zero] using gaussF_tail hpodd z hz 1

theorem dPoly_near_one (hpodd : 2<p) (n : ℕ) (hn : 0<n) (z : ℚ_[p])
    (hz : ‖z‖<1) : ‖dPoly n z-1‖≤‖z‖ := by
  let m := (p^n-1)/2
  let f : ℕ → ℚ_[p] := fun k => bCoeff ((p:ℚ_[p])^n) k*z^k
  have he : dPoly n z-1=∑ k ∈ Finset.range m, f (1+k) := by
    unfold dPoly
    change (∑ k ∈ Finset.range (m+1), f k)-1=_
    rw [Nat.add_comm m 1,Finset.sum_range_add]
    simp [f,bCoeff]
  rw [he]
  have hm : (∑ k ∈ Finset.range m, f (1+k)) =
      ∑ k ∈ Finset.range m, if k < m then f (1+k) else 0 := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [if_pos (Finset.mem_range.mp hk)]
  rw [hm]
  apply partial_sum_norm_le _ (norm_nonneg z)
  intro k
  split
  next hk =>
    unfold f
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right
      (terminating_coeff_integral hpodd n (1+k) hn (by change k < (p^n-1)/2 at hk; omega)).2 (by positivity)).trans ?_
    rw [one_mul,pow_add,pow_one]
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (norm_nonneg z) hz.le : ‖z‖^k≤1) (norm_nonneg z)
  next _ => simp

/-- The strict tail bound is established from the literal coefficient products,
the actual convergent infinite series and the finite polynomial sums. -/
theorem exact_pascal_error_bound (hpodd : 2<p) (n : ℕ) (hn : 0<n)
    (z : ℚ_[p]) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    ‖casperU n z-gaussF z^2-(-((p:ℚ_[p])^n)*z/2)‖≤
      ‖(p:ℚ_[p])‖^(n+1)*‖z‖ := by
  let P : ℚ_[p] := (p:ℚ_[p])^n
  let A := aPoly n z
  let D := dPoly n z
  let F := gaussF z
  let L := P*z/4
  let M := -3*P*z/4
  let r := ‖(p:ℚ_[p])‖
  let δ := r^(n+1)*‖z‖
  have hz1 := small_disk_norm_lt_one z hz
  have hzr := small_disk_norm_le_radius z hz
  have hF := gaussF_near_one hpodd z hz1
  have hD := dPoly_near_one hpodd n hn z hz1
  have hAerr : ‖A-F-L‖≤δ := a_linear_bound hpodd n hn z hz
  have hDerr : ‖D-F-M‖≤δ := d_linear_bound hpodd n hn z hz
  have hFnorm : ‖F‖≤1 := by
    have h := Padic.nonarchimedean (F-1) (1:ℚ_[p])
    rw [sub_add_cancel,norm_one] at h
    exact h.trans (max_le (hF.trans hz1.le) le_rfl)
  have hDnorm : ‖D‖≤1 := by
    have h := Padic.nonarchimedean (D-1) (1:ℚ_[p])
    rw [sub_add_cancel,norm_one] at h
    exact h.trans (max_le (hD.trans hz1.le) le_rfl)
  have h4 : ‖(4:ℚ_[p])‖=1 := by
    rw [show (4:ℚ_[p])=(2:ℚ_[p])^2 by norm_num,norm_pow,norm_two_unit hpodd,one_pow]
  have hL : ‖L‖=r^n*‖z‖ := by
    unfold L P r
    rw [norm_div,norm_mul,norm_pow,h4,div_one]
  have hM : ‖M‖≤r^n*‖z‖ := by
    unfold M P r
    rw [norm_div,h4,div_one,norm_mul,norm_mul,norm_neg,norm_pow]
    have h3 : ‖(3:ℚ_[p])‖≤1 := by simpa using natural_norm_le_one (p:=p) 3
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right h3 (pow_nonneg (norm_nonneg (p:ℚ_[p])) n))
      (norm_nonneg z)
  have hsmall : (r^n*‖z‖)*‖z‖≤δ := by
    calc
      _ ≤ (r^n*r)*‖z‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hzr (by positivity)) (norm_nonneg _)
      _ = δ := by rw [← pow_succ]
  have h1 : ‖(A-F-L)*D‖≤δ := by
    rw [norm_mul]
    exact (mul_le_mul hAerr hDnorm (norm_nonneg _) (by positivity)).trans (by simp)
  have h2 : ‖F*(D-F-M)‖≤δ := by
    rw [norm_mul]
    exact (mul_le_mul hFnorm hDerr (norm_nonneg _) zero_le_one).trans (by change 1*δ ≤ δ; rw [one_mul])
  have h3 : ‖L*(D-1)‖≤δ := by
    rw [norm_mul,hL]
    exact (mul_le_mul_of_nonneg_left hD (by positivity)).trans hsmall
  have h4' : ‖F*M-M‖≤δ := by
    rw [← sub_one_mul,norm_mul]
    exact (mul_le_mul hF hM (norm_nonneg _) (norm_nonneg _)).trans
      (by simpa only [mul_comm] using hsmall)
  have hEq : casperU n z-gaussF z^2-(-P*z/2) =
      ((A-F-L)*D+F*(D-F-M))+(L*(D-1)+(F*M-M)) := by
    unfold casperU A D aPoly dPoly F L M
    ring
  rw [hEq]
  exact (Padic.nonarchimedean _ _).trans (max_le
    ((Padic.nonarchimedean _ _).trans (max_le h1 h2))
    ((Padic.nonarchimedean _ _).trans (max_le h3 h4')))

/-- Unconditional exact valuation for every nonzero z in the smaller disk.
No tail estimate is an assumption of this final declaration. -/
theorem exact_pascal_valuation_z (hpodd : 2<p) (n : ℕ) (hn : 0<n)
    (z : ℚ_[p]) (hz0 : z≠0) (hz : ‖z‖≤‖(p:ℚ_[p])‖^2) :
    (casperU n z-gaussF z^2).valuation=(n:ℤ)+z.valuation := by
  let P : ℚ_[p] := (p:ℚ_[p])^n
  let a : ℚ_[p] := -P*z/2
  let e := casperU n z-gaussF z^2-a
  have hp : p.Prime := Fact.out
  have hp0 : (p:ℚ_[p])≠0 := by exact_mod_cast hp.ne_zero
  have hP0 : P≠0 := pow_ne_zero _ hp0
  have ha0 : a≠0 := div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hP0) hz0) (by norm_num)
  have ha : ‖a‖=‖(p:ℚ_[p])‖^n*‖z‖ := by
    unfold a P
    rw [norm_div,norm_mul,norm_neg,norm_pow,norm_two_unit hpodd,div_one]
  have hs : ‖e‖<‖a‖ := by
    rw [ha]
    refine (exact_pascal_error_bound hpodd n hn z hz).trans_lt ?_
    rw [pow_succ]
    have hpos : 0<‖(p:ℚ_[p])‖^n := pow_pos padic_radius_pos _
    exact mul_lt_mul_of_pos_right
      (by simpa using mul_lt_mul_of_pos_left (Padic.norm_p_lt_one (p:=p)) hpos) (norm_pos_iff.mpr hz0)
  have h := valuation_add_small ha0 hs
  have he : a+e=casperU n z-gaussF z^2 := by dsimp [e]; ring
  rw [he] at h
  have hv : a.valuation=(P*z).valuation := by
    apply valuation_eq_of_norm_eq ha0 (mul_ne_zero hP0 hz0)
    rw [ha,norm_mul]
    simp [P,norm_pow]
  rw [h,hv,Padic.valuation_mul hP0 hz0]
  unfold P
  rw [Padic.valuation_pow,Padic.valuation_p,mul_one]

theorem exact_pascal_valuation_q (hpodd : 2<p) (n : ℕ) (hn : 0<n)
    (q : ℚ_[p]) (hq0 : q≠0) (hq : ‖q‖≤‖(p:ℚ_[p])‖) :
    (casperU n (16*q^2)-greenR q^2).valuation=(n:ℤ)+2*q.valuation := by
  have hz0 : (16:ℚ_[p])*q^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hq0)
  have hz : ‖(16:ℚ_[p])*q^2‖≤‖(p:ℚ_[p])‖^2 := by
    rw [norm_mul,norm_sixteen_unit hpodd,one_mul,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg q) hq _
  have hv : ((16:ℚ_[p])*q^2).valuation=(q^2).valuation := by
    apply valuation_eq_of_norm_eq hz0 (pow_ne_zero _ hq0)
    rw [norm_mul,norm_sixteen_unit hpodd,one_mul]
  have h := exact_pascal_valuation_z hpodd n hn (16*q^2) hz0 hz
  rw [gaussF_green_substitution,hv,Padic.valuation_pow] at h
  simpa [mul_comm] using h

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

#print axioms Manuscript14PascalPadic.cCoeff_zero
#print axioms Manuscript14PascalPadic.cCoeff_one
#print axioms Manuscript14PascalPadic.finite_linear_remainder
#print axioms Manuscript14PascalPadic.padic_radius_pos
#print axioms Manuscript14PascalPadic.small_disk_norm_lt_one
#print axioms Manuscript14PascalPadic.small_disk_norm_le_radius
#print axioms Manuscript14PascalPadic.truncation_tail_bound
#print axioms Manuscript14PascalPadic.a_linear_bound
#print axioms Manuscript14PascalPadic.d_linear_bound
#print axioms Manuscript14PascalPadic.gaussF_near_one
#print axioms Manuscript14PascalPadic.dPoly_near_one
#print axioms Manuscript14PascalPadic.exact_pascal_error_bound
#print axioms Manuscript14PascalPadic.exact_pascal_valuation_z
#print axioms Manuscript14PascalPadic.exact_pascal_valuation_q
