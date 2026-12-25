import M15_Jost540_NodeInequality

/-! Application of the tail inequalities to the actual Eulerian Volterra
resonance, not a postulated abstract solution. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.Jost522.Fredholm.Eulerian
open M15.NodeInequality
local notation "ω" => staticMassMeasure

theorem staticMassPrimitive_norm_bound (ξ : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ‖staticMassPrimitive ξ x‖ ≤ staticYBound ξ * staticMassMeasure.real univ := by
  rw [staticMassPrimitive,← staticMass_integral_interval (staticY ξ) x hx]
  calc
    _ ≤ staticYBound ξ*staticMassMeasure.real (Icc 0 x) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top ω _) (fun y _ => staticY_bound ξ y)
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono (μ := staticMassMeasure) (subset_univ _)) (staticYBound_nonneg ξ)

theorem staticFullSlope_resonance_decay (ξ : ℂ) (h : staticMinorDet ξ = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 0, ‖staticFullSlope ξ x‖ ≤ C/r x := by
  obtain ⟨B,hB⟩ := staticPsi_bounded_of_zero ξ h
  have hB0 := (norm_nonneg (staticPsi ξ 0)).trans (hB 0 le_rfl)
  let C := B+‖ξ‖*(staticYBound ξ*staticMassMeasure.real univ)
  refine ⟨C,by dsimp [C]; exact add_nonneg hB0 (mul_nonneg (norm_nonneg _) (mul_nonneg (staticYBound_nonneg ξ) measureReal_nonneg)),?_⟩
  intro x hx
  have hyB := hB x hx
  rw [staticPsi,norm_mul,Complex.norm_real,Real.norm_of_nonneg (r_pos x).le] at hyB
  have hy : ‖staticY ξ x‖ ≤ B/r x :=
    (le_div_iff₀ (r_pos x)).mpr (by simpa [mul_comm] using hyB)
  have hp := (p_abs_lt_one x).le
  rw [staticFullSlope_pos_half ξ hx,staticPsiSlope]
  calc
    _ ≤ ‖(p x:ℂ)*staticY ξ x‖+‖ξ*staticMassPrimitive ξ x/(r x:ℂ)‖ := norm_sub_le _ _
    _ = |p x| *‖staticY ξ x‖+‖ξ‖*‖staticMassPrimitive ξ x‖/r x := by
      rw [norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_real,Real.norm_of_nonneg (r_pos x).le]
    _ ≤ B/r x+‖ξ‖*(staticYBound ξ*staticMassMeasure.real univ)/r x := by
      apply add_le_add
      · exact (mul_le_of_le_one_left (norm_nonneg _) hp).trans hy
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (staticMassPrimitive_norm_bound ξ x hx) (norm_nonneg _))
          (r_pos x).le
    _ = C/r x := by unfold C; ring

def realStaticFullPsi (s x : ℝ) := (staticFullPsi (s:ℂ) x).re
def realStaticFullSlope (s x : ℝ) := (staticFullSlope (s:ℂ) x).re

theorem realStaticFullPsi_deriv (s x : ℝ) :
    HasDerivAt (realStaticFullPsi s) (realStaticFullSlope s x) x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (staticFullPsi_deriv (s:ℂ) x)

theorem realStaticFullSlope_deriv (s x : ℝ) :
    HasDerivAt (realStaticFullSlope s) ((v x-s*W x)*realStaticFullPsi s x) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (staticFullSlope_deriv (s:ℂ) x)
  convert h using 1
  simp [realStaticFullPsi,fullStaticCoeff,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,Complex.mul_im]

theorem realStaticFullPsi_cont (s : ℝ) : Continuous (realStaticFullPsi s) :=
  continuous_iff_continuousAt.mpr fun x => (realStaticFullPsi_deriv s x).continuousAt

theorem realStaticFullSlope_cont (s : ℝ) : Continuous (realStaticFullSlope s) :=
  continuous_iff_continuousAt.mpr fun x => (realStaticFullSlope_deriv s x).continuousAt

theorem realStaticFullPsi_coe (s x : ℝ) :
    (realStaticFullPsi s x:ℂ) = staticFullPsi (s:ℂ) x := by
  change (((staticPsi (s:ℂ) |x|).re : ℝ):ℂ) = staticPsi (s:ℂ) |x|
  rw [staticPsi,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_mul,staticY_as_real]

theorem realStaticFullSlope_coe (s x : ℝ) :
    (realStaticFullSlope s x:ℂ) = staticFullSlope (s:ℂ) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (realStaticFullPsi_deriv s x)
  have he : (⇑Complex.ofRealCLM ∘ realStaticFullPsi s) = staticFullPsi (s:ℂ) :=
    funext (realStaticFullPsi_coe s)
  rw [he] at h
  exact h.unique (staticFullPsi_deriv (s:ℂ) x)

theorem realStaticFull_psi_norm (s x : ℝ) :
    ‖staticFullPsi (s:ℂ) x‖ = |realStaticFullPsi s x| := by
  rw [← realStaticFullPsi_coe,Complex.norm_real,Real.norm_eq_abs]

theorem realStaticFull_slope_norm (s x : ℝ) :
    ‖staticFullSlope (s:ℂ) x‖ = |realStaticFullSlope s x| := by
  rw [← realStaticFullSlope_coe,Complex.norm_real,Real.norm_eq_abs]

theorem realStaticFull_bound {s : ℝ} (h : staticMinorDet (s:ℂ)=0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, |realStaticFullPsi s x| ≤ B := by
  obtain ⟨B,hB⟩ := (staticFullResonance_iff _).mp h
  refine ⟨B,(norm_nonneg _).trans (hB 0),fun x => ?_⟩
  rw [← realStaticFull_psi_norm]; exact hB x

theorem realStaticFullSlope_sq_integrable {s a : ℝ} (ha : 0 ≤ a)
    (h : staticMinorDet (s:ℂ)=0) :
    IntegrableOn (fun x => realStaticFullSlope s x^2) (Ioi a) := by
  obtain ⟨C,hC,hbound⟩ := staticFullSlope_resonance_decay _ h
  apply (((staticDensity_integrableOn a ha).mono_set Ioi_subset_Ici_self).const_mul (C^2)).mono'
  · exact ((realStaticFullSlope_cont s).pow 2).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h0 := hbound x (ha.trans hx.le)
    rw [realStaticFull_slope_norm] at h0
    rw [Real.norm_of_nonneg (sq_nonneg _),staticDensity]
    have hb : (realStaticFullSlope s x)^2 ≤ (C/r x)^2 := by
      nlinarith [sq_abs (realStaticFullSlope s x),abs_nonneg (realStaticFullSlope s x)]
    rw [div_pow,div_eq_mul_inv] at hb
    exact hb

theorem realStaticFull_boundary_zero {s : ℝ} (h : staticMinorDet (s:ℂ)=0) :
    Tendsto (fun x => realStaticFullPsi s x*realStaticFullSlope s x) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := realStaticFull_bound h
  obtain ⟨C,hC,hc⟩ := staticFullSlope_resonance_decay _ h
  have ht : Tendsto (fun x => B*(C/r x)) atTop (𝓝 0) := by
    have ht' := (tendsto_inv_atTop_zero.comp r_tendsto).const_mul (B*C)
    simpa [div_eq_mul_inv,mul_assoc] using ht'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) _ ht
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  exact mul_le_mul (hb x) (by rw [← realStaticFull_slope_norm]; exact hc x hx)
    (abs_nonneg _) hB

theorem staticW_integrable : Integrable W := by
  apply (v_integrable.const_mul 4).mono' W_cont.aestronglyMeasurable
  exact ae_of_all _ fun x => by rw [Real.norm_of_nonneg (W_pos x).le]; exact W_le x

theorem bounded_square_weight_integrable (u f : ℝ → ℝ) (hu : Continuous u)
    (hf : Integrable f) {B : ℝ} (hB : ∀ x, |u x| ≤ B) :
    Integrable (fun x => f x*u x^2) := by
  apply (hf.norm.const_mul (B^2)).mono' (hf.aestronglyMeasurable.mul (hu.pow 2).aestronglyMeasurable)
  exact ae_of_all _ fun x => by
    change ‖f x*u x^2‖ ≤ B^2*‖f x‖
    rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _)]
    have h : u x^2 ≤ B^2 := by nlinarith [hB x,sq_abs (u x),abs_nonneg (u x)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left h (norm_nonneg (f x))

theorem nodeMoment_integrable (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun x => (x-a)*v x) (Ioi a) := by
  apply v_moment.integrableOn.mono' ((continuous_id.sub continuous_const).mul v_cont).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖(x-a)*v x‖ ≤ v x*|x|
  rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.le) (v_pos x).le)]
  rw [mul_comm (x-a)]
  apply mul_le_mul_of_nonneg_left _ (v_pos x).le
  rw [abs_of_nonneg (ha.trans hx.le)]
  linarith

theorem static_literal_node_inequalities {s a : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2) (ha : 0 ≤ a)
    (h : staticMinorDet (s:ℂ)=0) (hn : staticFullPsi (s:ℂ) a=0) :
    (∫ x in Ioi a, ‖staticFullSlope (s:ℂ) x‖^2) ≤
      (∫ x in Ioi a, v x*‖staticFullPsi (s:ℂ) x‖^2) ∧
    (∫ x in Ioi a, v x*‖staticFullPsi (s:ℂ) x‖^2) ≤
      (∫ x in Ioi a, (x-a)*v x)*(∫ x in Ioi a, ‖staticFullSlope (s:ℂ) x‖^2) := by
  have hnode : realStaticFullPsi s a=0 := by simp [realStaticFullPsi,hn]
  obtain ⟨B,_,hB⟩ := realStaticFull_bound h
  have hdI := realStaticFullSlope_sq_integrable ha h
  have hvI := (bounded_square_weight_integrable (realStaticFullPsi s) v
    (realStaticFullPsi_cont s) v_integrable hB).integrableOn (s:=Ioi a)
  have hpotI := (bounded_square_weight_integrable (realStaticFullPsi s) (fun x => v x-s*W x)
    (realStaticFullPsi_cont s) (v_integrable.sub (staticW_integrable.const_mul s)) hB).integrableOn (s:=Ioi a)
  have hl (x : ℝ) (_ : x ≥ a) : -(v x-s*W x) ≤ v x := by
    have hh := mul_le_mul_of_nonneg_left (W_le x) hs0
    nlinarith [mul_le_mul_of_nonneg_right hs1 (v_pos x).le]
  have hfirst := tail_energy_upper (realStaticFullPsi s) (realStaticFullSlope s)
    (fun x => v x-s*W x) v a (realStaticFullPsi_deriv s) (realStaticFullSlope_deriv s)
    hnode hdI hpotI hvI hl (realStaticFull_boundary_zero h)
  have hsecond := node_weighted_bound (realStaticFullPsi s) (realStaticFullSlope s) v a
    (realStaticFullPsi_deriv s) (realStaticFullSlope_cont s) hnode hdI (fun x => (v_pos x).le)
    hvI (nodeMoment_integrable a ha)
  simp_rw [realStaticFull_psi_norm,realStaticFull_slope_norm,sq_abs]
  exact ⟨hfirst,hsecond⟩

end M15.Jost522.Fredholm.Eulerian
