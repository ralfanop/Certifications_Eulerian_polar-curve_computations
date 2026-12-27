import M15_V607M_AbsoluteLogSource
import M15_V607H_ExceptionalLogLayers

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Threshold

theorem logLayers_unique_through {f : ℝ→ℂ} {P Q : ℕ→ℂ[X]} (M : ℕ)
    (hP : ∀ N≤M, Tendsto (fun ell : ℝ => ell^N*‖f ell-logLayerSum P N ell‖) atTop (𝓝 0))
    (hQ : ∀ N≤M, Tendsto (fun ell : ℝ => ell^N*‖f ell-logLayerSum Q N ell‖) atTop (𝓝 0)) :
    ∀ N≤M, P N=Q N := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro hNM
    apply polynomial_eq_of_log_eval_tendsto
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have H := (hP N hNM).add (hQ N hNM)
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
        rw [ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).le.trans hNM)]
      rw [hh,sub_div]
      ring
    have h := norm_sub_le_norm_sub_add_norm_sub (logLayerSum P N ell) (f ell) (logLayerSum Q N ell)
    rw [hs,norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg he.le,norm_sub_rev _ (f ell)] at h
    exact ((div_le_iff₀ (by positivity : 0<ell^N)).mp h).trans_eq (by ring)

/-- If the exact function starts with a nonzero inverse power of ell,
the preceding canonical layers vanish and that layer is constant. -/
theorem logLayers_leading {f : ℝ→ℂ} {P : ℕ→ℂ[X]} (hP : HasLogLayers f P)
    (m : ℕ) (a : ℂ) (h : Tendsto (fun ell : ℝ => (ell:ℂ)^m*f ell) atTop (𝓝 a)) :
    ∀ N≤m, P N=(if N=m then Polynomial.C a else 0) := by
  let Q : ℕ→ℂ[X] := fun N => if N=m then Polynomial.C a else 0
  have hQ (N : ℕ) (hNm : N≤m) :
      Tendsto (fun ell : ℝ => ell^N*‖f ell-logLayerSum Q N ell‖) atTop (𝓝 0) := by
    have hs : ∀ ell : ℝ, logLayerSum Q N ell=if N=m then a/(ell:ℂ)^m else 0 := by
      intro ell
      unfold logLayerSum Q
      have heq (i : ℕ) : (if i=m then C a else (0:ℂ[X])).eval (Real.log ell:ℂ)/(ell:ℂ)^i =
          if i=m then a/(ell:ℂ)^m else 0 := by
        by_cases hi : i=m <;> simp [hi]
      simp_rw [heq]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_range]
      by_cases he : N=m
      · subst N; simp
      · rw [if_neg he,if_neg (by omega)]
    by_cases he : N=m
    · subst N
      have H := (h.sub (tendsto_const_nhds (x:=a))).norm
      simp only [sub_self,norm_zero] at H
      apply H.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with ell he
      have hn : (ell:ℂ)^m≠0 := pow_ne_zero _ (by exact_mod_cast he.ne')
      rw [hs,if_pos rfl,← Real.norm_of_nonneg (pow_nonneg he.le m),← Complex.norm_real,Complex.ofReal_pow,← norm_mul,mul_sub,mul_div_cancel₀ _ hn]
    · have hlt := lt_of_le_of_ne hNm he
      have H := (h.mul (complex_inv_pow_atTop_zero (m-N) (by omega))).norm
      simp only [mul_zero,norm_zero] at H
      apply H.congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with ell hl
      have hn : (ell:ℂ)≠0 := by exact_mod_cast hl.ne'
      rw [hs,if_neg he,sub_zero,← Real.norm_of_nonneg (pow_nonneg hl.le N),← Complex.norm_real,Complex.ofReal_pow,← norm_mul]
      congr 1
      rw [show m=N+(m-N) by omega,pow_add]
      field_simp [hn] <;> ring
  exact logLayers_unique_through m (fun N _ => hP N) hQ

end M15.Threshold
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem actual_sheet_exceptional_source_limit {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (y : ℝ) :
    Tendsto (fun ell : ℝ => (ell:ℂ)^2*actualSheetLogSource k hk n (1/2) y ell) atTop
      (𝓝 ((2*(n:ℂ)*(k:ℂ))^2*halfBeta k n)) := by
  let g := scaledGenerator k hk.le n
  have h := ((half_radius4_shift2_limit hk hn (abs_nonneg y)).mul
      ((joint_distance_over_H hk hn (|y|)).pow 4)).div
      ((joint_shift_over_real (abs_nonneg y)).pow 2) (by norm_num)
  simp only [one_pow,mul_one,div_one] at h
  have h' := h.comp (tailFilter_fixed y)
  have hU : Tendsto (fun ell : ℝ => g.U (Real.exp ell)) atTop atTop :=
    g.distanceIso.symm.tendsto_atTop.comp Real.tendsto_exp_atTop
  have hlog := Complex.continuous_ofReal.continuousAt.tendsto.comp (log_distance_over_generator hk hn)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hlog
  have hlim := ((hlog.pow 2).mul h').comp hU
  apply hlim.congr'
  obtain ⟨R,hR,hreg⟩ := strip_regular_right_estimates hk hn (|y|)
  filter_upwards [hU.eventually (eventually_ge_atTop R)] with ell hx
  let x := g.U (Real.exp ell)
  have hx0 : 0<x := hR.trans_le hx
  have hx' : (x:ℂ)≠0 := by exact_mod_cast hx0.ne'
  have hz : shifted y x≠0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [shifted] at hh
    linarith
  have hH := (hreg (shifted y x) (by simpa [shifted_re] using hx)
    (by simp [shifted_im])).1.1
  change ((Real.log (g.distance x):ℂ)/(x:ℂ))^2*
    ((shifted y x^2*H k n (shifted y x)^4*P k n (1/2) (shifted y x))*
      (continuedDistance k hk.le n x y/H k n (shifted y x))^4/
      (shifted y x/(x:ℂ))^2)=_
  have hdx : g.distance x=Real.exp ell := g.distance_U _
  rw [hdx,Real.log_exp]
  unfold actualSheetLogSource
  change _ = (ell:ℂ)^2*(continuedDistance k hk.le n x y^4*P k n (1/2) (shifted y x))
  field_simp [hx',hz,hH] <;> ring

theorem exceptional_absolute_sheet_layers {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (y : ℝ) :
    absoluteSheetLogPolynomial hk hn (1/2) y 0=0 ∧
    absoluteSheetLogPolynomial hk hn (1/2) y 1=0 ∧
    absoluteSheetLogPolynomial hk hn (1/2) y 2=Polynomial.C ((2*(n:ℂ)*(k:ℂ))^2*halfBeta k n) := by
  have H := logLayers_leading (absoluteSheetLogPolynomial_spec hk hn (1/2) y).2 2 _
    (actual_sheet_exceptional_source_limit hk hn y)
  exact ⟨by simpa using H 0 (by decide),by simpa using H 1 (by decide),by simpa using H 2 le_rfl⟩

theorem exceptional_absolute_sheet_coefficient_ne {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 1<n) (y : ℝ) :
    absoluteSheetLogCoefficient hk (show 0<n by omega) (1/2) y 2 0≠0 := by
  rw [absoluteSheetLogCoefficient,(exceptional_absolute_sheet_layers hk (show 0<n by omega) y).2.2,Polynomial.coeff_C_zero]
  exact exceptional_log_germ_leading_ne hk hn

end M15.Normalized.ComplexGeometry
