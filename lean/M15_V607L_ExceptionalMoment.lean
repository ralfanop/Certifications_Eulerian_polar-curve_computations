import M15_V607L_ConcreteFrame
import M15_V607H_ExceptionalLogLayers
import M15_V607L_FinitePartPrimitive

/-! The exceptional coupling has a convergent third spatial moment.
In contrast to a generic inverse-fourth tail, its logarithmic divergence
vanishes, and the residual tail is bounded by an inverse logarithm. -/
noncomputable section
set_option maxHeartbeats 900000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold

theorem inverseLog_tail_integral {a : ℝ} (ha : 1<a) :
    IntegrableOn (fun t : ℝ => 1/(t*(Real.log t)^2)) (Ioi a) ∧
    (∫ t in Ioi a,1/(t*(Real.log t)^2))=1/Real.log a := by
  have hd (t : ℝ) (ht : t∈Ici a) :
      HasDerivAt (fun t : ℝ => -(Real.log t)⁻¹) (1/(t*(Real.log t)^2)) t := by
    have ht1 : 1<t := ha.trans_le ht
    have ht0 : 0<t := zero_lt_one.trans ht1
    have hl := Real.log_pos ht1
    have H := ((Real.hasDerivAt_log ht0.ne').inv hl.ne').neg
    convert H using 1
    field_simp [ht0.ne',hl.ne']
  have hn (t : ℝ) (ht : t∈Ioi a) : 0≤1/(t*(Real.log t)^2) := by
    have ht0 : 0<t := zero_lt_one.trans (ha.trans ht)
    positivity
  have hlim : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp Real.tendsto_log_atTop).neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hlim,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hlim]
  ring

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem half_spatial_log_limit :
    Tendsto (fun t : ℝ => (Real.log t:ℂ)^2*(t:ℂ)^4*g.spatialPotential (1/2) t) atTop
      (𝓝 ((2*(n:ℂ)*(k:ℂ))^2*(-2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4))) := by
  have h := (half_radius4_shift2_limit g.hk g.hn (B:=0) le_rfl).comp
    (show Tendsto (fun x : ℝ => (x,(0:ℝ))) atTop (tailFilter 0) by
      simpa only [abs_zero] using tailFilter_fixed 0)
  have hh := h.mul ((real_distance_over_H g.hk g.hn).pow 4)
  simp only [one_pow,mul_one] at hh
  have hlog := (Complex.continuous_ofReal.continuousAt.tendsto.comp (log_distance_over_generator g.hk g.hn)).pow 2
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hlog
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  apply ((hlog.mul hh).comp hU).congr'
  filter_upwards [hU.eventually (eventually_gt_atTop (0:ℝ))] with t ht
  have hne : (g.generator.U t:ℂ)≠0 := by exact_mod_cast ht.ne'
  change ((Real.log (g.generator.distance (g.generator.U t)):ℂ)/(g.generator.U t:ℂ))^2*
    ((shifted 0 (g.generator.U t)^2*H k n (shifted 0 (g.generator.U t))^4*
      P k n (1/2) (shifted 0 (g.generator.U t)))*
      ((g.generator.distance (g.generator.U t):ℂ)/H k n (g.generator.U t:ℂ))^4)=_
  rw [g.generator.distance_U]
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero]
  have hH : H k n (g.generator.U t:ℂ)≠0 :=
    (g.reg (globalStrip_real g.Bpos (g.generator.U t))).1
  have hV := g.basis_potential_real (1/2) (g.generator.U t)
  rw [g.generator.distance_U] at hV
  rw [spatialPotential,hV]
  field_simp [hne,hH] <;> ring

include g in
theorem half_spatial_log_limit_ne (hn : 1<n) :
    (2*(n:ℂ)*(k:ℂ))^2*(-2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4)≠0 := by
  have hk : (k:ℂ)≠0 := by exact_mod_cast g.hk.ne'
  have hN : (n:ℂ)≠0 := by exact_mod_cast g.hn.ne'
  have hN' : (n:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (show n≠1 by omega))
  have h : 2*(n:ℂ)*(k:ℂ)≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hN) hk
  exact mul_ne_zero (pow_ne_zero _ h) (div_ne_zero (mul_ne_zero (by norm_num) hN') (pow_ne_zero _ h))

theorem half_third_moment_finite :
    ∃ T C : ℝ, 1<T ∧ 0≤C ∧ ∀ a≥T,
      IntegrableOn (fun t : ℝ => (t:ℂ)^3*g.spatialPotential (1/2) t) (Ioi a) ∧
      ‖∫ t in Ioi a,(t:ℂ)^3*g.spatialPotential (1/2) t‖≤C/Real.log a := by
  let β := (2*(n:ℂ)*(k:ℂ))^2*(-2*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^4)
  let C := ‖β‖+1
  have hC : 0≤C := by dsimp [C]; positivity
  have h := g.half_spatial_log_limit.norm.eventually (gt_mem_nhds (show ‖β‖<C by dsimp [C]; linarith))
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  let S : ℝ := max T 2
  refine ⟨S,C,(by dsimp [S]; exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)),hC,fun a ha => ?_⟩
  have hS : (2:ℝ)≤S := le_max_right _ _
  have ha1 : 1<a := by linarith
  have hh (t : ℝ) (ht : a<t) :
      ‖(t:ℂ)^3*g.spatialPotential (1/2) t‖≤C/(t*(Real.log t)^2) := by
    have ht1 := ha1.trans ht
    have ht0 := zero_lt_one.trans ht1
    have hl := Real.log_pos ht1
    have H := (hT t ((le_max_left T (2:ℝ)).trans (ha.trans ht.le))).le
    rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg hl.le,Real.norm_of_nonneg ht0.le] at H
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht0.le]
    apply (le_div_iff₀ (by positivity)).mpr
    convert H using 1 <;> ring
  obtain ⟨hi,hval⟩ := inverseLog_tail_integral ha1
  have hI := hi.const_mul C
  have hc : Continuous (fun t : ℝ => (t:ℂ)^3*g.spatialPotential (1/2) t) :=
    (Complex.continuous_ofReal.pow 3).mul (g.spatialPotential_continuous _)
  have hfi : IntegrableOn (fun t : ℝ => (t:ℂ)^3*g.spatialPotential (1/2) t) (Ioi a) := by
    apply hI.mono' hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Pi.mul_apply,mul_one_div] using hh t ht
  refine ⟨hfi,(norm_integral_le_integral_norm _).trans ?_⟩
  have hmono := integral_mono_ae hfi.norm hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa only [Pi.mul_apply,mul_one_div] using hh t ht)
  rw [integral_const_mul,hval] at hmono
  exact hmono.trans_eq (by ring)

end M15.Normalized.ComplexGeometry.LogGeometry
