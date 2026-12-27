import M15_V607N_TruncatedLogSeries

/-! Logarithmic remainders from the exact finite polynomials:
higher inverse-log orders are invisible at a fixed lower log order,
even with an arbitrary fixed power of the iterated logarithm. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Threshold

theorem power_log_over_power_zero (a d : ℕ) (hd : 0<d) :
    Tendsto (fun ell : ℝ => (Real.log ell:ℂ)^a/(ell:ℂ)^d) atTop (𝓝 0) := by
  have h : Tendsto (fun ell : ℝ => Real.log ell^a/ell) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 a one_ne_zero
  have hC := Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto |>.comp h
  have hC' : Tendsto (fun ell : ℝ => (Real.log ell:ℂ)^a/(ell:ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_zero] using hC
  cases d with
  | zero => omega
  | succ d =>
    cases d with
    | zero => simpa using hC'
    | succ d =>
      have h' := hC'.mul (complex_inv_pow_atTop_zero (d+1) (by omega))
      simp only [mul_zero] at h'
      apply h'.congr
      intro ell
      rw [pow_succ',div_eq_mul_inv,mul_inv_rev,← mul_assoc]
      ring

theorem polynomial_log_over_power_zero (P : ℂ[X]) (d : ℕ) (hd : 0<d) :
    Tendsto (fun ell : ℝ => P.eval (Real.log ell:ℂ)/(ell:ℂ)^d) atTop (𝓝 0) := by
  have h (a : ℕ) (_ : a∈Finset.range (P.natDegree+1)) :
      Tendsto (fun ell : ℝ => P.coeff a*((Real.log ell:ℂ)^a/(ell:ℂ)^d)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (power_log_over_power_zero a d hd).const_mul (P.coeff a)
  have H := tendsto_finset_sum _ h
  simp only [Finset.sum_const_zero] at H
  apply H.congr
  intro ell
  rw [Polynomial.eval_eq_sum_range,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a ha
  ring

theorem scaled_polynomial_log_tail (P : ℂ[X]) {N m : ℕ} (hm : N<m) :
    Tendsto (fun ell : ℝ => (ell:ℂ)^N*(P.eval (Real.log ell:ℂ)/(ell:ℂ)^m))
      atTop (𝓝 0) := by
  apply (polynomial_log_over_power_zero P (m-N) (by omega)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ell he
  have hn : (ell:ℂ)≠0 := by exact_mod_cast he.ne'
  rw [show m=N+(m-N) by omega,pow_add]
  field_simp [hn] <;> ring

end M15.Threshold

namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem fixedLogRadialPolynomial_exact_sum (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (K j : ℕ) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    (fixedLogRadialPolynomial p K (Real.log ell) j s).eval ((ell:ℂ)⁻¹) =
      ∑ m ∈ Finset.range ((j+1)*K+1),
        (iteratedLogRadialPolynomial (truncatedLogSeries p K) j m s).eval
          (Real.log ell:ℂ)/(ell:ℂ)^m := by
  rw [fixedLogRadialPolynomial_eval_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [fixedLogRadialPolynomial_full_iterated p K j m _ hs,inv_pow,div_eq_mul_inv]

theorem fixedLogRadialPolynomial_low_sum (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (K j N : ℕ) (hK : N<K) (ell : ℝ) {s : ℝ} (hs : 1≤s) :
    (∑ m ∈ Finset.range (N+1),
        (iteratedLogRadialPolynomial (truncatedLogSeries p K) j m s).eval
          (Real.log ell:ℂ)/(ell:ℂ)^m) =
      logLayerSum (fun m => iteratedLogRadialPolynomial p j m s) N ell := by
  unfold logLayerSum
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m<K := (Finset.mem_range.mp hm).trans_le hK
  rw [← fixedLogRadialPolynomial_full_iterated p K j m _ hs,
    fixedLogRadialPolynomial_low_iterated p hm' j _ hs]

theorem fixedLogRadialPolynomial_tail_flat (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (j N : ℕ) {s : ℝ} (hs : 1≤s) :
    Tendsto (fun ell : ℝ => ell^N*‖
      (fixedLogRadialPolynomial p (N+1) (Real.log ell) j s).eval ((ell:ℂ)⁻¹)-
      logLayerSum (fun m => iteratedLogRadialPolynomial p j m s) N ell‖)
      atTop (𝓝 0) := by
  let K := N+1
  let D := (j+1)*K+1
  let S := (Finset.range D) \ (Finset.range K)
  let P := fun m => iteratedLogRadialPolynomial (truncatedLogSeries p K) j m s
  have hKD : K≤D := by dsimp [D,K]; nlinarith
  have hsub : Finset.range K⊆Finset.range D := Finset.range_mono hKD
  have h (m : ℕ) (hm : m∈S) :
      Tendsto (fun ell : ℝ => (ell:ℂ)^N*(P m).eval (Real.log ell:ℂ)/(ell:ℂ)^m) atTop (𝓝 0) := by
    have hm' : N<m := by
      have hmem := (Finset.mem_sdiff.mp hm).2
      simp only [Finset.mem_range,K] at hmem
      omega
    simpa only [mul_div_assoc] using scaled_polynomial_log_tail (P m) hm'
  have H := (tendsto_finset_sum S h)
  simp only [Finset.sum_const_zero] at H
  have Hn := H.norm
  simp only [norm_zero] at Hn
  apply Hn.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
  change ‖∑ m ∈ S, (ell:ℂ)^N*(P m).eval (Real.log ell:ℂ)/(ell:ℂ)^m‖=_
  simp only [mul_div_assoc,← Finset.mul_sum,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg he]
  congr 1
  rw [fixedLogRadialPolynomial_exact_sum p K j ell hs,← fixedLogRadialPolynomial_low_sum p K j N (by omega) ell hs]
  congr 1
  change _= (∑ m ∈ Finset.range D, (P m).eval (Real.log ell:ℂ)/(ell:ℂ)^m)-
    ∑ m ∈ Finset.range K,(P m).eval (Real.log ell:ℂ)/(ell:ℂ)^m
  rw [← Finset.sum_sdiff hsub]
  ring

end M15.Normalized.ComplexGeometry
