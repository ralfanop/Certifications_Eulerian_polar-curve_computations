import Mathlib

noncomputable section
open Filter Set
open scoped Topology
set_option maxHeartbeats 2000000

namespace Manuscript15.LogSinc

def q (u : ℝ) (n : ℕ) : ℝ := (u/Real.pi)^2 / ((n:ℝ)+1)^2

theorem q_nonneg (u : ℝ) (n : ℕ) : 0 ≤ q u n := by
  unfold q
  positivity

theorem q_lt_one (u : ℝ) (hu : 0 < u) (hp : u < Real.pi) (n : ℕ) :
    q u n < 1 := by
  have h : u/Real.pi < 1 := (div_lt_one Real.pi_pos).2 hp
  have h0 : 0 ≤ u/Real.pi := by positivity
  have hn : (1:ℝ) ≤ (n:ℝ)+1 := by
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hsq : (u/Real.pi)^2 < ((n:ℝ)+1)^2 := by
    nlinarith
  exact (div_lt_one (by positivity)).2 hsq

theorem q_summable (u : ℝ) : Summable (q u) := by
  have h := (hasSum_zeta_two).summable
  have hs := (summable_nat_add_iff 1).2 h
  change Summable (fun n : ℕ => q u n)
  simpa [q, div_eq_mul_inv, Nat.cast_add, Nat.cast_one] using
    hs.mul_left ((u/Real.pi)^2)

theorem log_terms_summable (u : ℝ) :
    Summable (fun n : ℕ => -Real.log (1-q u n)) := by
  have h := Real.summable_log_one_add_of_summable (q_summable u).neg
  simpa [sub_eq_add_neg] using h.neg

/-- Logarithm of the actual sinc function, by the library Euler sine product. -/
theorem log_sinc_product (u : ℝ) (hu : 0 < u) (hp : u < Real.pi) :
    -Real.log (Real.sinc u) = ∑' n : ℕ, -Real.log (1-q u n) := by
  have hf : ∀ n : ℕ, 0 < 1-q u n := fun n => sub_pos.mpr (q_lt_one u hu hp n)
  have hs : Summable (fun n : ℕ => Real.log (1-q u n)) := by
    simpa using (log_terms_summable u).neg
  have hr := Real.hasProd_of_hasSum_log hf hs.hasSum
  have hreal := hr.tendsto_prod_nat
  have hcomplex := tendsto_euler_sin_prod' (x := ((u/Real.pi:ℝ):ℂ))
    (by exact_mod_cast (div_ne_zero hu.ne' Real.pi_ne_zero))
  have hcomp := Complex.continuous_re.continuousAt.tendsto.comp hcomplex
  have hlim : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, (1-q u i)) atTop
      (𝓝 (Real.sinc u)) := by
    convert hcomp using 1
    · funext n
      have hcast : ((∏ i ∈ Finset.range n, (1-q u i) : ℝ):ℂ) =
          ∏ i ∈ Finset.range n, (1+sineTerm ((u/Real.pi:ℝ):ℂ) i) := by
        push_cast
        apply Finset.prod_congr rfl
        intro i hi
        simp [q, sineTerm, sub_eq_add_neg, neg_div]
      rw [← hcast, Complex.ofReal_re]
    · have he : (Real.pi:ℂ)*((u/Real.pi:ℝ):ℂ) = (u:ℂ) := by
        push_cast
        field_simp [Real.pi_ne_zero]
      rw [he, ← Complex.ofReal_sin, ← Complex.ofReal_div, Complex.ofReal_re,
        Real.sinc_of_ne_zero hu.ne']
  have he := tendsto_nhds_unique hreal hlim
  calc
    -Real.log (Real.sinc u) =
        -(∑' n : ℕ, Real.log (1-q u n)) := by
      rw [← he, Real.log_exp]
    _ = _ := by rw [tsum_neg]

def term (u : ℝ) (n k : ℕ) : ℝ := q u n^(k+1)/((k:ℝ)+1)

theorem term_nonneg (u : ℝ) (n k : ℕ) : 0 ≤ term u n k := by
  unfold term
  positivity [q_nonneg u n]

theorem term_row_hasSum (u : ℝ) (hu : 0 < u) (hp : u < Real.pi) (n : ℕ) :
    HasSum (term u n) (-Real.log (1-q u n)) := by
  have h : |q u n| < 1 := by
    rw [abs_of_nonneg (q_nonneg u n)]
    exact q_lt_one u hu hp n
  change HasSum (fun k : ℕ => term u n k) _
  simpa [term, Nat.cast_add, Nat.cast_one] using Real.hasSum_pow_div_log_of_abs_lt_one h

theorem term_double_summable (u : ℝ) (hu : 0 < u) (hp : u < Real.pi) :
    Summable (Function.uncurry (term u)) := by
  apply (summable_prod_of_nonneg (fun p => term_nonneg u p.1 p.2)).2
  refine ⟨fun n => (term_row_hasSum u hu hp n).summable, ?_⟩
  simpa only [Function.uncurry_apply_pair, (term_row_hasSum u hu hp _).tsum_eq] using
    log_terms_summable u

/-- Exact column sum, i.e. the even zeta coefficient of the logarithmic expansion. -/
theorem term_column (u : ℝ) (k : ℕ) :
    (∑' n : ℕ, term u n k) =
      ((u/Real.pi)^(2*(k+1))/((k:ℝ)+1)) *
        ∑' n : ℕ, 1/((n:ℝ)+1)^(2*(k+1)) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold term q
  rw [div_pow, ← pow_mul, ← pow_mul]
  ring

/-- Actual convergent log-sinc expansion throughout the positive first lobe. -/
theorem log_sinc_series (u : ℝ) (hu : 0 < u) (hp : u < Real.pi) :
    -Real.log (Real.sinc u) =
      ∑' k : ℕ, ((u/Real.pi)^(2*(k+1))/((k:ℝ)+1)) *
        ∑' n : ℕ, 1/((n:ℝ)+1)^(2*(k+1)) := by
  have h := term_double_summable u hu hp
  have hc (k : ℕ) : Summable (fun n : ℕ => term u n k) := by
    have hi : Function.Injective (fun n : ℕ => (n,k)) := fun n m hnm => congrArg Prod.fst hnm
    exact h.comp_injective hi
  rw [log_sinc_product u hu hp]
  calc
    (∑' n, -Real.log (1-q u n)) = ∑' n, ∑' k, term u n k := by
      apply tsum_congr
      intro n
      exact (term_row_hasSum u hu hp n).tsum_eq.symm
    _ = ∑' k, ∑' n, term u n k :=
      (h.tsum_comm' (fun n => (term_row_hasSum u hu hp n).summable) hc).symm
    _ = _ := tsum_congr (term_column u)

/-- The first-lobe Gaussian majorant follows from the nonnegative log-series,
using the first term and the classical Basel sum. -/
theorem sinc_le_gaussian (u : ℝ) (hu : 0 < u) (hp : u < Real.pi) :
    Real.sinc u ≤ Real.exp (-u^2/6) := by
  have hs : Summable (fun n : ℕ => -Real.log (1-q u n)) :=
    log_terms_summable u
  have hq : (∑' n, q u n) ≤ ∑' n, -Real.log (1-q u n) := by
    apply (q_summable u).tsum_le_tsum _ hs
    intro n
    have h := Real.log_le_sub_one_of_pos (sub_pos.mpr (q_lt_one u hu hp n))
    linarith
  have hb := hasSum_zeta_two
  have hbs := hb.summable
  have he : (∑' n : ℕ, 1/((n:ℝ)+1)^2) = Real.pi^2/6 := by
    have h := hbs.sum_add_tsum_nat_add 1
    rw [hb.tsum_eq] at h
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hqeq : (∑' n, q u n) = u^2/6 := by
    unfold q
    simp_rw [div_eq_mul_inv, ← one_div]
    rw [tsum_mul_left, he]
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [hqeq, ← log_sinc_product u hu hp] at hq
  have hpos : 0 < Real.sinc u := Real.sinc_pos (by rwa [abs_of_pos hu])
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (by linarith)

end Manuscript15.LogSinc

#print axioms Manuscript15.LogSinc.q_nonneg
#print axioms Manuscript15.LogSinc.q_lt_one
#print axioms Manuscript15.LogSinc.q_summable
#print axioms Manuscript15.LogSinc.log_terms_summable
#print axioms Manuscript15.LogSinc.log_sinc_product
#print axioms Manuscript15.LogSinc.term_nonneg
#print axioms Manuscript15.LogSinc.term_row_hasSum
#print axioms Manuscript15.LogSinc.term_double_summable
#print axioms Manuscript15.LogSinc.term_column
#print axioms Manuscript15.LogSinc.log_sinc_series
#print axioms Manuscript15.LogSinc.sinc_le_gaussian
