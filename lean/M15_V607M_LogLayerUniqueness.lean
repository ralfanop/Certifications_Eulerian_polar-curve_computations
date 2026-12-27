import M15_V607M_SheetLogGerm

/-! Canonical scalar coefficient extraction. A sequence of polynomials
in log(ell) is uniquely determined by remainders o(ell^-N) at each
inverse-log order. This does not identify different radial sectors from
a merely log-flat remainder. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Threshold

theorem complex_inv_pow_atTop_zero (n : ℕ) (hn : n≠0) :
    Tendsto (fun t : ℝ => ((t:ℂ)^n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t^n) atTop atTop := tendsto_pow_atTop hn
  have h' := Complex.continuous_ofReal.continuousAt (x:=0) |>.tendsto |>.comp
    ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp h)
  simpa [Function.comp_def] using h'

theorem polynomial_leading_limit (P : ℂ[X]) :
    Tendsto (fun t : ℝ => P.eval (t:ℂ)/(t:ℂ)^P.natDegree) atTop (𝓝 P.leadingCoeff) := by
  let d := P.natDegree
  have h (i : ℕ) (hi : i∈Finset.range d) :
      Tendsto (fun t : ℝ => P.coeff i*(t:ℂ)^i/(t:ℂ)^d) atTop (𝓝 0) := by
    have hi' := Finset.mem_range.mp hi
    have H := (complex_inv_pow_atTop_zero (d-i) (by omega)).const_mul (P.coeff i)
    simp only [mul_zero] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have hn : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
    rw [show d=i+(d-i) by omega,pow_add]
    field_simp [hn] <;> ring
  have hs := tendsto_finset_sum (Finset.range d) h
  simp only [Finset.sum_const_zero] at hs
  have hs' := hs.add_const P.leadingCoeff
  simp only [zero_add] at hs'
  apply hs'.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hn : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  change (∑ i ∈ Finset.range d,P.coeff i*(t:ℂ)^i/(t:ℂ)^d)+P.leadingCoeff=
    P.eval (t:ℂ)/(t:ℂ)^d
  rw [P.eval_eq_sum_range,Finset.sum_range_succ,add_div,Finset.sum_div]
  change _ + P.leadingCoeff = _ + P.coeff d*(t:ℂ)^d/(t:ℂ)^d
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ hn),coeff_natDegree]

theorem polynomial_eq_zero_of_eval_tendsto (P : ℂ[X])
    (h : Tendsto (fun t : ℝ => P.eval (t:ℂ)) atTop (𝓝 0)) : P=0 := by
  have h' : Tendsto (fun t : ℝ => P.eval (t:ℂ)/(t:ℂ)^P.natDegree) atTop (𝓝 0) := by
    by_cases hd : P.natDegree=0
    · simpa [hd] using h
    simpa [div_eq_mul_inv] using h.mul (complex_inv_pow_atTop_zero _ hd)
  exact leadingCoeff_eq_zero.mp (tendsto_nhds_unique (polynomial_leading_limit P) h')

theorem polynomial_eq_of_log_eval_tendsto (P Q : ℂ[X])
    (h : Tendsto (fun ell : ℝ => P.eval (Real.log ell:ℂ)-Q.eval (Real.log ell:ℂ)) atTop (𝓝 0)) :
    P=Q := by
  apply sub_eq_zero.mp
  apply polynomial_eq_zero_of_eval_tendsto
  simpa [Function.comp_def,Real.log_exp] using h.comp Real.tendsto_exp_atTop

def logLayerSum (P : ℕ→ℂ[X]) (N : ℕ) (ell : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N+1),(P m).eval (Real.log ell:ℂ)/(ell:ℂ)^m

def HasLogLayers (f : ℝ→ℂ) (P : ℕ→ℂ[X]) : Prop :=
  ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖f ell-logLayerSum P N ell‖) atTop (𝓝 0)

/-- Scalar coefficients of inverse and iterated logarithms are uniquely
determined at every order, not only for one chosen Taylor cutoff. -/
theorem logLayers_unique {f : ℝ→ℂ} {P Q : ℕ→ℂ[X]}
    (hP : HasLogLayers f P) (hQ : HasLogLayers f Q) : P=Q := by
  funext N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    apply polynomial_eq_of_log_eval_tendsto
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := (hP N).add (hQ N)
    simp only [add_zero] at H
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ H
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ell he
    have hN : (ell:ℂ)^N≠0 := pow_ne_zero _ (by exact_mod_cast he.ne')
    have hs : logLayerSum P N ell-logLayerSum Q N ell =
        ((P N).eval (Real.log ell:ℂ)-(Q N).eval (Real.log ell:ℂ))/(ell:ℂ)^N := by
      unfold logLayerSum
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      have hh : (∑ i ∈ Finset.range N,(P i).eval (Real.log ell:ℂ)/(ell:ℂ)^i)=
          ∑ i ∈ Finset.range N,(Q i).eval (Real.log ell:ℂ)/(ell:ℂ)^i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [ih i (Finset.mem_range.mp hi)]
      rw [hh,sub_div]
      ring
    have h := norm_sub_le_norm_sub_add_norm_sub (logLayerSum P N ell) (f ell) (logLayerSum Q N ell)
    rw [hs,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le,norm_sub_rev _ (f ell)] at h
    exact ((div_le_iff₀ (by positivity : 0<ell^N)).mp h).trans_eq (by ring)

end M15.Threshold
