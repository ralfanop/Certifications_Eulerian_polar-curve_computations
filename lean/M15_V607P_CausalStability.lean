import M15_V607O_AbsoluteSheetLeading
import M15_V607F_CoefficientStability

/-! Stability of a nonlinear radial sector under simultaneous perturbation
of the causal phase, Jacobian-weighted kernel and inhomogeneous source. -/
noncomputable section
set_option maxHeartbeats 2300000
set_option linter.unnecessarySeqFocus false
open Set Filter MeasureTheory Topology Complex
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

theorem radialCoefficient_kernel_weight_congr (μ : Measure ℝ) [SFinite μ]
    (K K' : ℝ→ℝ→ℂ) (w w' b : ℝ→ℂ)
    (h : ∀ s v, K s v*w v=K' s v*w' v) (j : ℕ) (s : ℝ) :
    radialCoefficient μ K w b j s=radialCoefficient μ K' w' b j s := by
  induction j using Nat.strong_induction_on generalizing s with
  | h j ih =>
    cases j with
    | zero => simp only [radialCoefficient_zero]
    | succ j =>
      rw [radialCoefficient_succ,radialCoefficient_succ]
      unfold applyKernel
      apply integral_congr_ae
      filter_upwards [] with v
      have he : (∑ ij ∈ Finset.antidiagonal j,
          radialCoefficient μ K w b ij.1 v*radialCoefficient μ K w b ij.2 v)=
          ∑ ij ∈ Finset.antidiagonal j, radialCoefficient μ K' w' b ij.1 v*radialCoefficient μ K' w' b ij.2 v := by
        apply Finset.sum_congr rfl
        intro ij hij
        have H := Finset.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega),ih ij.2 (by omega)]
      rw [he,← mul_assoc,← mul_assoc,h s v]

def kernelErrorBound (A B : ℝ) : ℕ→ℝ
  | 0 => 1
  | j+1 => A*(∑ ij ∈ (Finset.antidiagonal j).attach,
      (kernelErrorBound A B ij.val.1*catalanBound A B ij.val.2+
       catalanBound A B ij.val.1*kernelErrorBound A B ij.val.2+
       catalanBound A B ij.val.1*catalanBound A B ij.val.2))
termination_by j => j
decreasing_by all_goals have HH := Finset.mem_antidiagonal.mp ij.property; omega

theorem kernelErrorBound_succ (A B : ℝ) (j : ℕ) :
    kernelErrorBound A B (j+1) = A*(∑ ij ∈ Finset.antidiagonal j,
      (kernelErrorBound A B ij.1*catalanBound A B ij.2+
       catalanBound A B ij.1*kernelErrorBound A B ij.2+
       catalanBound A B ij.1*catalanBound A B ij.2)) := by
  rw [kernelErrorBound]
  congr 1
  exact Finset.sum_attach (s:=Finset.antidiagonal j) (f:=fun ij => kernelErrorBound A B ij.1*catalanBound A B ij.2+catalanBound A B ij.1*kernelErrorBound A B ij.2+catalanBound A B ij.1*catalanBound A B ij.2)

theorem kernelErrorBound_nonneg {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (j : ℕ) : 0≤kernelErrorBound A B j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp [kernelErrorBound]
    | succ j =>
      rw [kernelErrorBound_succ]
      apply mul_nonneg hA
      apply Finset.sum_nonneg
      intro ij hij
      have H := Finset.mem_antidiagonal.mp hij
      have h1 := ih ij.1 (by omega)
      have h2 := ih ij.2 (by omega)
      have h3 := catalanBound_nonneg hA hB ij.1
      have h4 := catalanBound_nonneg hA hB ij.2
      positivity

theorem radialCoefficient_causal_stability (μ : Measure ℝ) [SFinite μ]
    (K K' : ℝ→ℝ→ℂ) (w b b' : ℝ→ℂ) (s : Set ℝ)
    (hK : StronglyMeasurable (fun z : ℝ×ℝ => K z.1 z.2))
    (hK' : StronglyMeasurable (fun z : ℝ×ℝ => K' z.1 z.2))
    (hk : ∀ t u, ‖K t u‖≤1) (hk' : ∀ t u, ‖K' t u‖≤1)
    (hw : StronglyMeasurable w) (hwi : Integrable w μ) (hs : ∀ᵐ u ∂μ, u∈s)
    (hb : StronglyMeasurable b) (hb' : StronglyMeasurable b')
    {A B ε : ℝ} (hA : 0≤A) (hB : 0≤B) (hε : 0≤ε)
    (hm : (∫ u, ‖w u‖ ∂μ)≤A)
    (hbase : ∀ u∈s, ‖b u‖≤B) (hbase' : ∀ u∈s, ‖b' u‖≤B)
    (hclose : ∀ u∈s, ‖b u-b' u‖≤ε)
    (hkclose : ∀ t∈s, ∀ u∈s, ‖K t u-K' t u‖≤ε)
    (j : ℕ) : ∀ t∈s, ‖radialCoefficient μ K w b j t-radialCoefficient μ K' w b' j t‖≤
      kernelErrorBound A B j*ε := by
  let a := radialCoefficient μ K w b
  let a' := radialCoefficient μ K' w b'
  have ha := radialCoefficient_admissible μ K w b s hK hk hw hwi hs ⟨hb,B,hB,hbase⟩
  have ha' := radialCoefficient_admissible μ K' w b' s hK' hk' hw hwi hs ⟨hb',B,hB,hbase'⟩
  have hbound := radialCoefficient_catalan_bound μ K w b s hK hk hw hwi hs hb hA hB hm hbase
  have hbound' := radialCoefficient_catalan_bound μ K' w b' s hK' hk' hw hwi hs hb' hA hB hm hbase'
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      intro t ht
      simpa only [radialCoefficient_zero,kernelErrorBound,one_mul] using hclose t ht
    | succ j =>
      intro t ht
      rw [radialCoefficient_succ,radialCoefficient_succ]
      let f := fun v => ∑ ij ∈ Finset.antidiagonal j,a ij.1 v*a ij.2 v
      let f' := fun v => ∑ ij ∈ Finset.antidiagonal j,a' ij.1 v*a' ij.2 v
      let C := ∑ ij ∈ Finset.antidiagonal j,
        (kernelErrorBound A B ij.1*catalanBound A B ij.2+catalanBound A B ij.1*kernelErrorBound A B ij.2)
      let D := ∑ ij ∈ Finset.antidiagonal j,catalanBound A B ij.1*catalanBound A B ij.2
      have hC : 0≤C := Finset.sum_nonneg fun ij _ => add_nonneg
        (mul_nonneg (kernelErrorBound_nonneg hA hB _) (catalanBound_nonneg hA hB _))
        (mul_nonneg (catalanBound_nonneg hA hB _) (kernelErrorBound_nonneg hA hB _))
      have hD : 0≤D := Finset.sum_nonneg fun ij _ => mul_nonneg
        (catalanBound_nonneg hA hB _) (catalanBound_nonneg hA hB _)
      have hfm : StronglyMeasurable f := Finset.stronglyMeasurable_sum _ fun ij _ =>
        (ha ij.1).1.mul (ha ij.2).1
      have hfm' : StronglyMeasurable f' := Finset.stronglyMeasurable_sum _ fun ij _ =>
        (ha' ij.1).1.mul (ha' ij.2).1
      have hfb (u : ℝ) (hu : u∈s) : ‖f u‖≤D := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro ij hij
        rw [norm_mul]
        exact mul_le_mul (hbound ij.1 u hu) (hbound ij.2 u hu) (norm_nonneg _) (catalanBound_nonneg hA hB _)
      have hfb' (u : ℝ) (hu : u∈s) : ‖f' u‖≤D := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro ij hij
        rw [norm_mul]
        exact mul_le_mul (hbound' ij.1 u hu) (hbound' ij.2 u hu) (norm_nonneg _) (catalanBound_nonneg hA hB _)
      have hd (u : ℝ) (hu : u∈s) : ‖f u-f' u‖≤C*ε := by
        unfold f f' C
        rw [← Finset.sum_sub_distrib,Finset.sum_mul]
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro ij hij
        have H := Finset.mem_antidiagonal.mp hij
        have h := product_difference_bound (hbound ij.1 u hu) (hbound' ij.2 u hu)
          (ih ij.1 (by omega) u hu) (ih ij.2 (by omega) u hu)
          (catalanBound_nonneg hA hB _) (mul_nonneg (kernelErrorBound_nonneg hA hB _) hε)
        exact h.trans_eq (by ring)
      change ‖applyKernel μ K w f t-applyKernel μ K' w f' t‖≤_
      unfold applyKernel
      have hKm : StronglyMeasurable (fun v => K t v) :=
        (hK.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      have hKm' : StronglyMeasurable (fun v => K' t v) :=
        (hK'.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
      have hI : Integrable (fun v => K t v*(w v*f v)) μ :=
        (hwi.norm.const_mul D).mono' (hKm.mul (hw.mul hfm)).aestronglyMeasurable
          (hs.mono fun v hv => by
            rw [norm_mul,norm_mul]
            exact (mul_le_mul (hk t v) (mul_le_mul_of_nonneg_left (hfb v hv) (norm_nonneg _))
              (by positivity) zero_le_one).trans_eq (by ring))
      have hI' : Integrable (fun v => K' t v*(w v*f' v)) μ :=
        (hwi.norm.const_mul D).mono' (hKm'.mul (hw.mul hfm')).aestronglyMeasurable
          (hs.mono fun v hv => by
            rw [norm_mul,norm_mul]
            exact (mul_le_mul (hk' t v) (mul_le_mul_of_nonneg_left (hfb' v hv) (norm_nonneg _))
              (by positivity) zero_le_one).trans_eq (by ring))
      rw [← integral_sub hI hI']
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom : ∀ᵐ v ∂μ, ‖K t v*(w v*f v)-K' t v*(w v*f' v)‖≤
        ((C+D)*ε)*‖w v‖ := hs.mono fun v hv => by
          rw [show K t v*(w v*f v)-K' t v*(w v*f' v)=w v*(K t v*f v-K' t v*f' v) by ring,norm_mul]
          have H := product_difference_bound (hk t v) (hfb' v hv) (hkclose t ht v hv) (hd v hv) zero_le_one hε
          exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)
      refine (integral_mono_ae (hI.sub hI').norm (hwi.norm.const_mul _) hdom).trans ?_
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq ?_
      rw [kernelErrorBound_succ]
      unfold C D
      rw [← Finset.sum_add_distrib]
      ring

end M15.VolterraCoefficients
