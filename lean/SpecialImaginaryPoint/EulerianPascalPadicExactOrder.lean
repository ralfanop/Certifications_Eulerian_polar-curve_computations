import SpecialImaginaryPoint.EulerianPascalPadicRemainder
import SpecialImaginaryPoint.EulerianPascalPadicParameterBounds

/-! M14.130, Theorem 8.12 and (264)–(272). Compose the actual
coefficient products, p-power estimates and convergent Green tail.
No residual or coefficient estimate is assumed in the terminal statements. -/
open scoped BigOperators
open Filter Topology
namespace Manuscript14PascalPadic
variable {p : ℕ} [Fact p.Prime]
noncomputable section
set_option maxHeartbeats 4000000

theorem coeff_error_bound (hpodd : 2 < p) (n k : ℕ)
    (hk : 0 < k) (hm : k ≤ (p^n-1)/2) :
    let s := Nat.log p (2*k-1)
    ‖aCoeff ((p:ℚ_[p])^n) k-cCoeff k‖ ≤ (p:ℝ)^((s:ℤ)-(n:ℤ)) ∧
    ‖bCoeff ((p:ℚ_[p])^n) k-cCoeff k‖ ≤ (p:ℝ)^((s:ℤ)-(n:ℤ)) := by
  dsimp only
  let s := Nat.log p (2*k-1)
  let δ : ℝ := (p:ℝ)^((s:ℤ)-(n:ℤ))
  have hp : p.Prime := Fact.out
  have hs : s<n := (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 (by omega)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := parameter_bound_lt_one n s hs
  have hd : ∀ j<k, (j:ℚ_[p])+1-(p:ℚ_[p])^n ≠ 0 := by
    intro j hj
    simpa only [Nat.cast_add,Nat.cast_one] using
      denominator_ne_parameter n (j+1) (by omega) (index_below_parameter n k j hm hj).2
  have hfac (j : ℕ) (hj : j<k) :
      ‖ratioA ((p:ℚ_[p])^n) j-1‖ ≤ δ ∧
      ‖ratioD ((p:ℚ_[p])^n) j-1‖ ≤ δ := by
    have ho : padicValNat p (2*j+1) ≤ s :=
      (padicValNat_le_nat_log (p:=p) _).trans (Nat.log_mono_right (by omega))
    have hc : padicValNat p (j+1) ≤ s :=
      (padicValNat_le_nat_log (p:=p) _).trans (Nat.log_mono_right (by omega))
    simpa only [ratioA,ratioD,δ,mul_div_assoc] using
      actual_pfaff_factor_bounds n k j s hm hj hs ho hc
  have ha := product_error_norm_le hδ hδ1.le (ratioA ((p:ℚ_[p])^n)) k
    (fun j hj => (hfac j hj).1)
  have hb := product_error_norm_le hδ hδ1.le (ratioD ((p:ℚ_[p])^n)) k
    (fun j hj => (hfac j hj).2)
  constructor
  · rw [aCoeff_product _ k hd,← mul_sub_one, norm_mul]
    exact (mul_le_mul_of_nonneg_right (cCoeff_integral_norm hpodd k) (norm_nonneg _)).trans (by simpa using ha)
  · rw [bCoeff_product _ k hd,← mul_sub_one, norm_mul]
    exact (mul_le_mul_of_nonneg_right (cCoeff_integral_norm hpodd k) (norm_nonneg _)).trans (by simpa using hb)

theorem log_index_bound (hpodd : 2 < p) (k : ℕ) (hk : 0<k) :
    Nat.log p (2*k-1) ≤ k-1 := by
  have hp : p.Prime := Fact.out
  have he : 2*k-1=2*(k-1)+1 := by omega
  rw [he]
  have h := odd_index_le_prime_pow hpodd (k-1)
  exact (Nat.log_mono_right h).trans (by rw [Nat.log_pow hp.one_lt])

theorem coeff_error_valuation (hpodd : 2<p) (n k : ℕ)
    (hk : 0<k) (hm : k≤(p^n-1)/2) :
    let s := Nat.log p (2*k-1)
    (aCoeff ((p:ℚ_[p])^n) k-cCoeff k ≠ 0 →
      (n:ℤ)-(s:ℤ) ≤ (aCoeff ((p:ℚ_[p])^n) k-cCoeff k).valuation) ∧
    (bCoeff ((p:ℚ_[p])^n) k-cCoeff k ≠ 0 →
      (n:ℤ)-(s:ℤ) ≤ (bCoeff ((p:ℚ_[p])^n) k-cCoeff k).valuation) := by
  dsimp only
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have h := coeff_error_bound hpodd n k hk hm
  constructor
  · intro hn
    have hh := h.1
    rw [Padic.norm_eq_zpow_neg_valuation hn] at hh
    have hv := (zpow_le_zpow_iff_right₀ hp1).1 hh
    omega
  · intro hn
    have hh := h.2
    rw [Padic.norm_eq_zpow_neg_valuation hn] at hh
    have hv := (zpow_le_zpow_iff_right₀ hp1).1 hh
    omega

def residualBound (n : ℕ) (z : ℚ_[p]) : ℝ :=
  (p:ℝ)^(-((n:ℤ)+z.valuation+1))

theorem residualBound_nonneg (n : ℕ) (z : ℚ_[p]) :
    0 ≤ residualBound n z := by unfold residualBound; positivity

theorem residualBound_lt_leading (hpodd : 2<p) (n : ℕ) (z : ℚ_[p]) (hz : z≠0) :
    residualBound n z < ‖-(p:ℚ_[p])^n*z/2‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have ha : -(p:ℚ_[p])^n*z/2≠0 :=
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_parameter_ne_zero n)) hz) (by norm_num)
  rw [Padic.norm_eq_zpow_neg_valuation ha,leading_z_valuation hpodd n z hz]
  unfold residualBound
  exact (zpow_lt_zpow_iff_right₀ hp1).2 (by omega)

theorem higher_term_bound (hpodd : 2<p) (n k : ℕ) (z : ℚ_[p])
    (hz : z≠0) (ht : 2≤z.valuation) (hk : 2≤k) (hm : k≤(p^n-1)/2) :
    ‖(aCoeff ((p:ℚ_[p])^n) k-cCoeff k)*z^k‖ ≤ residualBound n z ∧
    ‖(bCoeff ((p:ℚ_[p])^n) k-cCoeff k)*z^k‖ ≤ residualBound n z := by
  let s := Nat.log p (2*k-1)
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hs := log_index_bound hpodd k (by omega)
  have hsk : (s:ℤ)≤(k:ℤ)-1 := by omega
  have hkz : (2:ℤ)≤k := by exact_mod_cast hk
  have he : (s:ℤ)-(n:ℤ)-z.valuation*(k:ℤ) ≤ -((n:ℤ)+z.valuation+1) := by
    nlinarith [mul_nonneg (show 0≤z.valuation-2 by omega) (show 0≤(k:ℤ)-1 by omega)]
  have hpow : ‖z‖^k = (p:ℝ)^(-z.valuation*(k:ℤ)) := by
    rw [Padic.norm_eq_zpow_neg_valuation hz,zpow_mul,zpow_natCast]
  have h := coeff_error_bound hpodd n k (by omega) hm
  have hb : (p:ℝ)^((s:ℤ)-(n:ℤ))*‖z‖^k ≤ residualBound n z := by
    rw [hpow,← zpow_add₀ (by positivity : (p:ℝ)≠0)]
    unfold residualBound
    apply (zpow_le_zpow_iff_right₀ hp1).2
    linarith
  constructor
  · rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right h.1 (pow_nonneg (norm_nonneg z) k)).trans hb
  · rw [norm_mul,norm_pow]
    exact (mul_le_mul_of_nonneg_right h.2 (pow_nonneg (norm_nonneg z) k)).trans hb

theorem z_norm_lt_one_of_valuation (z : ℚ_[p]) (hz : z≠0) (ht : 2≤z.valuation) :
    ‖z‖<1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  rw [Padic.norm_eq_zpow_neg_valuation hz,← zpow_zero (p:ℝ)]
  exact (zpow_lt_zpow_iff_right₀ hp1).2 (by omega)

theorem cutoff_tail_bound (hpodd : 2<p) (n : ℕ) (hn : 1≤n) (z : ℚ_[p])
    (hz : z≠0) (ht : 2≤z.valuation) :
    ‖Fpadic z-∑ k∈Finset.range ((p^n-1)/2+1), cCoeff k*z^k‖ ≤ residualBound n z := by
  let M := (p^n-1)/2+1
  have hM : n+1≤M := by dsimp [M]; have := half_cutoff_ge_n hpodd n; omega
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  apply (Fpadic_remainder hpodd z (z_norm_lt_one_of_valuation z hz ht) M).trans
  rw [Padic.norm_eq_zpow_neg_valuation hz]
  rw [← zpow_natCast,← zpow_mul]
  unfold residualBound
  apply (zpow_le_zpow_iff_right₀ hp1).2
  have hMi : (n:ℤ)+1≤(M:ℤ) := by exact_mod_cast hM
  have hn' : (1:ℤ)≤n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show 0≤z.valuation-2 by omega) (show 0≤(M:ℤ)-(n:ℤ)-1 by omega),
    mul_nonneg (show 0≤z.valuation-2 by omega) (show 0≤(n:ℤ) by positivity)]

theorem finite_ultrametric {ι : Type*} (S : Finset ι) (f : ι→ℚ_[p])
    (B : ℝ) (hB : 0≤B) (hf : ∀ k∈S, ‖f k‖≤B) :
    ‖∑ k∈S, f k‖≤B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hB
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk]
    exact (Padic.nonarchimedean _ _).trans (max_le
      (hf k (Finset.mem_insert_self _ _)) (ih (fun j hj=>hf j (Finset.mem_insert_of_mem hj))))

theorem finite_linear_residual (hpodd : 2<p) (n : ℕ) (hn : 1≤n) (z : ℚ_[p])
    (hz : z≠0) (ht : 2≤z.valuation) (f : ℕ→ℚ_[p]) (L : ℚ_[p])
    (h0 : f 0=cCoeff 0) (h1 : (f 1-cCoeff 1)*z=L)
    (hf : ∀ k, 2≤k → k≤(p^n-1)/2 → ‖(f k-cCoeff k)*z^k‖≤residualBound n z) :
    ‖(∑ k∈Finset.range ((p^n-1)/2+1), f k*z^k)-Fpadic z-L‖≤residualBound n z := by
  classical
  let S := Finset.range ((p^n-1)/2+1)
  have hmem : 1∈S := by
    dsimp [S]; apply Finset.mem_range.mpr
    have := half_cutoff_ge_n hpodd n
    omega
  let e : ℕ→ℚ_[p] := fun k => (f k-cCoeff k)*z^k
  have hlin : e 1=L := by simpa [e] using h1
  have hs : ‖∑ k∈S.erase 1,e k‖≤residualBound n z := by
    apply finite_ultrametric _ _ _ (residualBound_nonneg n z)
    intro k hk
    have hk1 := (Finset.mem_erase.mp hk).1
    have hkr := Finset.mem_range.mp (Finset.mem_erase.mp hk).2
    by_cases he : k=0
    · subst k
      simp [e,h0,residualBound_nonneg]
    · exact hf k (by omega) (by omega)
  have hsplit : (∑ k∈S,e k)-L = ∑ k∈S.erase 1,e k := by
    have h := Finset.sum_erase_add S e hmem
    rw [hlin] at h
    rw [← h]
    ring
  have hdiff : (∑ k∈S,f k*z^k)-(∑ k∈S,cCoeff k*z^k) = ∑ k∈S,e k := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [e]
    ring
  have he : (∑ k∈S,f k*z^k)-Fpadic z-L =
      (∑ k∈S.erase 1,e k) - (Fpadic z-∑ k∈S,cCoeff k*z^k) := by
    rw [← hsplit,← hdiff]
    ring
  rw [he,sub_eq_add_neg]
  exact (Padic.nonarchimedean _ _).trans (max_le hs (by rw [norm_neg]; exact cutoff_tail_bound hpodd n hn z hz ht))

theorem linear_residuals (hpodd : 2<p) (n : ℕ) (hn : 1≤n)
    (z : ℚ_[p]) (hz : z≠0) (ht : 2≤z.valuation) :
    ‖aPoly n z-Fpadic z-(p:ℚ_[p])^n*z/4‖≤residualBound n z ∧
    ‖dPoly n z-Fpadic z-(-3*(p:ℚ_[p])^n*z/4)‖≤residualBound n z := by
  have hp : p.Prime := Fact.out
  have hP : (p:ℚ_[p])^n≠1 := by
    intro h
    have hnat : p^n=1 := by exact_mod_cast h
    have hgt : 1<p^n := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  have hc : cCoeff (p:=p) 1=1/4 := by norm_num [cCoeff,greenCoeff,Nat.choose]
  have ha : (aCoeff ((p:ℚ_[p])^n) 1-cCoeff 1)*z=(p:ℚ_[p])^n*z/4 := by
    rw [aCoeff_one _ hP,hc]; ring
  have hd : (bCoeff ((p:ℚ_[p])^n) 1-cCoeff 1)*z=-3*(p:ℚ_[p])^n*z/4 := by
    rw [bCoeff_one _ hP,hc]; ring
  constructor
  · unfold aPoly
    exact finite_linear_residual hpodd n hn z hz ht _ _
      (by simp [aCoeff,cCoeff,greenCoeff]) ha (fun k hk hm=>(higher_term_bound hpodd n k z hz ht hk hm).1)
  · unfold dPoly
    exact finite_linear_residual hpodd n hn z hz ht _ _
      (by simp [bCoeff,cCoeff,greenCoeff]) hd (fun k hk hm=>(higher_term_bound hpodd n k z hz ht hk hm).2)

theorem norm_linear_a (hpodd : 2<p) (n : ℕ) (z : ℚ_[p]) :
    ‖(p:ℚ_[p])^n*z/4‖ = (p:ℝ)^(-(n:ℤ))*‖z‖ := by
  have h4 : ‖(4:ℚ_[p])‖=1 := by
    rw [show (4:ℚ_[p])=(2:ℚ_[p])^2 by norm_num,norm_pow,norm_two_unit hpodd,one_pow]
  rw [norm_div,norm_mul,Padic.norm_p_pow,h4,div_one]

theorem norm_linear_d (hpodd : 2<p) (n : ℕ) (z : ℚ_[p]) :
    ‖-3*(p:ℚ_[p])^n*z/4‖ ≤ (p:ℝ)^(-(n:ℤ))*‖z‖ := by
  have he : (-3:ℚ_[p])*(p:ℚ_[p])^n*z/4 = -3*((p:ℚ_[p])^n*z/4) := by ring
  rw [he,norm_mul,norm_neg,norm_linear_a hpodd]
  have h3 : ‖(3:ℚ_[p])‖≤1 := by simpa using natural_norm_le_one (p:=p) 3
  simpa using mul_le_mul_of_nonneg_right h3 (show 0≤(p:ℝ)^(-(n:ℤ))*‖z‖ by positivity)

theorem composition_residual (hpodd : 2<p) (n : ℕ) (hn : 1≤n)
    (z : ℚ_[p]) (hz : z≠0) (ht : 2≤z.valuation) :
    ‖casperU n z-Fpadic z^2- (-(p:ℚ_[p])^n*z/2)‖≤residualBound n z := by
  let B := residualBound n z
  let A := aPoly n z
  let D := dPoly n z
  let F := Fpadic z
  let L := (p:ℚ_[p])^n*z/4
  let M := -3*(p:ℚ_[p])^n*z/4
  let C : ℝ := (p:ℝ)^(-(n:ℤ))*‖z‖
  have hp : p.Prime := Fact.out
  have hp1 : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have hp0 : (p:ℝ)≠0 := by positivity
  have hC : C=(p:ℝ)^(-((n:ℤ)+z.valuation)) := by
    dsimp [C]; rw [Padic.norm_eq_zpow_neg_valuation hz,← zpow_add₀ hp0]; congr 1; ring
  have hB_C : B≤C := by
    rw [hC]; unfold B residualBound
    exact (zpow_le_zpow_iff_right₀ hp1).2 (by omega)
  have hCz : C≤‖z‖ := by
    rw [hC,Padic.norm_eq_zpow_neg_valuation hz]
    exact (zpow_le_zpow_iff_right₀ hp1).2 (by omega)
  have hCr : C*‖z‖≤B := by
    rw [hC,Padic.norm_eq_zpow_neg_valuation hz,← zpow_add₀ hp0]
    unfold B residualBound
    exact (zpow_le_zpow_iff_right₀ hp1).2 (by omega)
  have hz1 := z_norm_lt_one_of_valuation z hz ht
  have hF1 : ‖F-1‖≤‖z‖ := Fpadic_close_to_one hpodd z hz1
  have hF : ‖F‖≤1 := by
    have h := Padic.nonarchimedean (F-1) (1:ℚ_[p])
    rw [sub_add_cancel,norm_one] at h
    exact h.trans (max_le (hF1.trans hz1.le) le_rfl)
  have hL : ‖L‖≤C := (norm_linear_a hpodd n z).le
  have hM : ‖M‖≤C := norm_linear_d hpodd n z
  have hlin := linear_residuals hpodd n hn z hz ht
  have hA : ‖A-F-L‖≤B := hlin.1
  have hD : ‖D-F-M‖≤B := hlin.2
  have hDF : ‖D-F‖≤C := by
    have h := Padic.nonarchimedean (D-F-M) M
    rw [sub_add_cancel] at h
    exact h.trans (max_le (hD.trans hB_C) hM)
  have hD1 : ‖D-1‖≤‖z‖ := by
    have h := Padic.nonarchimedean (D-F) (F-1)
    rw [show D-F+(F-1)=D-1 by ring] at h
    exact h.trans (max_le (hDF.trans hCz) hF1)
  have hDn : ‖D‖≤1 := by
    have h := Padic.nonarchimedean (D-1) (1:ℚ_[p])
    rw [sub_add_cancel,norm_one] at h
    exact h.trans (max_le (hD1.trans hz1.le) le_rfl)
  have h1 : ‖(A-F-L)*D‖≤B := by
    rw [norm_mul]
    exact (mul_le_mul hA hDn (norm_nonneg _) (residualBound_nonneg n z)).trans (by simp)
  have h2 : ‖F*(D-F-M)‖≤B := by
    rw [norm_mul]
    exact (mul_le_mul hF hD (norm_nonneg _) zero_le_one).trans (by simp)
  have h3 : ‖L*(D-1)‖≤B := by
    rw [norm_mul]
    exact (mul_le_mul hL hD1 (norm_nonneg _) (by dsimp [C]; positivity)).trans hCr
  have h4 : ‖M*(F-1)‖≤B := by
    rw [norm_mul]
    exact (mul_le_mul hM hF1 (norm_nonneg _) (by dsimp [C]; positivity)).trans hCr
  have he : casperU n z-Fpadic z^2- (-(p:ℚ_[p])^n*z/2) =
      ((A-F-L)*D+F*(D-F-M))+(L*(D-1)+M*(F-1)) := by
    rw [actual_casper_product]; dsimp [A,D,F,L,M]; ring
  rw [he]
  exact (Padic.nonarchimedean _ _).trans (max_le
    ((Padic.nonarchimedean _ _).trans (max_le h1 h2))
    ((Padic.nonarchimedean _ _).trans (max_le h3 h4)))

theorem theorem812_z (hpodd : 2<p) (n : ℕ) (hn : 1≤n)
    (z : ℚ_[p]) (hz : z≠0) (ht : 2≤z.valuation) :
    (casperU n z-Fpadic z^2).valuation=(n:ℤ)+z.valuation := by
  exact actual_z_valuation_of_strict_remainder hpodd n z hz
    ((composition_residual hpodd n hn z hz ht).trans_lt (residualBound_lt_leading hpodd n z hz))

theorem theorem812_q (hpodd : 2<p) (n : ℕ) (hn : 1≤n)
    (q : ℚ_[p]) (hq : q≠0) (ht : 1≤q.valuation) :
    (casperU n (16*q^2)-greenR q^2).valuation=(n:ℤ)+2*q.valuation := by
  have h16 : (16:ℚ_[p])≠0 := by norm_num
  have hv16 : (16:ℚ_[p]).valuation=0 := by
    rw [valuation_eq_of_norm_eq h16 one_ne_zero (by rw [norm_sixteen_unit hpodd,norm_one]),
      Padic.valuation_one]
  have hv : ((16:ℚ_[p])*q^2).valuation=2*q.valuation := by
    rw [Padic.valuation_mul h16 (pow_ne_zero _ hq),hv16,Padic.valuation_pow]
    norm_num
  have h := theorem812_z hpodd n hn (16*q^2) (mul_ne_zero h16 (pow_ne_zero _ hq)) (by rw [hv]; omega)
  rw [actual_green_substitution,hv] at h
  exact h

end
end Manuscript14PascalPadic

#print axioms Manuscript14PascalPadic.coeff_error_bound
#print axioms Manuscript14PascalPadic.log_index_bound
#print axioms Manuscript14PascalPadic.coeff_error_valuation
#print axioms Manuscript14PascalPadic.residualBound_nonneg
#print axioms Manuscript14PascalPadic.residualBound_lt_leading
#print axioms Manuscript14PascalPadic.higher_term_bound
#print axioms Manuscript14PascalPadic.z_norm_lt_one_of_valuation
#print axioms Manuscript14PascalPadic.cutoff_tail_bound
#print axioms Manuscript14PascalPadic.finite_ultrametric
#print axioms Manuscript14PascalPadic.finite_linear_residual
#print axioms Manuscript14PascalPadic.linear_residuals
#print axioms Manuscript14PascalPadic.norm_linear_a
#print axioms Manuscript14PascalPadic.norm_linear_d
#print axioms Manuscript14PascalPadic.composition_residual
#print axioms Manuscript14PascalPadic.theorem812_z
#print axioms Manuscript14PascalPadic.theorem812_q
