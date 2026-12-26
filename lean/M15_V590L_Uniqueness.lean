import M15_V590L_PicardEquation

/-! Uniqueness along every straight segment, hence no dependence on a
choice of finite connector inside the convex regular domain. -/
noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.CentralODE
open M15.HolomorphicVolterra

theorem segment_deriv (a z : ℂ) (t : ℝ) :
    HasDerivAt (seg a z) (z-a) t := by
  unfold seg
  simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul_const (z-a)).const_add a

theorem zero_initial {S : Set ℂ} (hcv : Convex ℝ S) {a z : ℂ} (ha : a ∈ S) (hz : z ∈ S)
    {A : ℂ → State →L[ℂ] State} (hA : ContinuousOn A S)
    {f : ℂ → State} (hf : ∀ w ∈ S, HasDerivAt f (A w (f w)) w)
    (h0 : f a = 0) : f z = 0 := by
  let g := fun t : ℝ => f (seg a z t)
  let g' := fun t : ℝ => (z-a) • A (seg a z t) (f (seg a z t))
  have hmaps : MapsTo (seg a z) (Icc (0:ℝ) 1) S := fun _ ht => seg_mem hcv ha hz ht
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt g (g' t) t :=
    (hf _ (hmaps ht)).scomp t (segment_deriv a z t)
  have hc : ContinuousOn g (Icc (0:ℝ) 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hseg : Continuous (seg a z) := by unfold seg; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.comp hseg.continuousOn hmaps)
  let M := ‖z-a‖*max C 0
  have hh : ‖g 1‖ ≤ gronwallBound 0 M 0 (1-0) := by
    apply norm_le_gronwallBound_of_norm_deriv_right_le (f:=g) (f':=g') hc
      (fun t ht => (hd t ⟨ht.1,ht.2.le⟩).hasDerivWithinAt)
    · simp [g,seg,h0]
    · intro t ht
      rw [add_zero]
      change ‖(z-a) • A (seg a z t) (f (seg a z t))‖ ≤ M * ‖g t‖
      rw [norm_smul]
      calc
        _ ≤ ‖z-a‖*(‖A (seg a z t)‖*‖f (seg a z t)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ _ := by
          dsimp [M,g]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ((hC t ⟨ht.1,ht.2.le⟩).trans (le_max_left _ _)) (norm_nonneg _))
            (norm_nonneg _)
    · exact ⟨by norm_num,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hh
  have h := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  have hseg1 : seg a z 1 = z := by simp [seg]
  simpa only [g,hseg1] using h

theorem initial_unique {S : Set ℂ} (hcv : Convex ℝ S) {a z : ℂ} (ha : a ∈ S) (hz : z ∈ S)
    {A : ℂ → State →L[ℂ] State} (hA : ContinuousOn A S)
    {f g : ℂ → State} (hf : ∀ w ∈ S, HasDerivAt f (A w (f w)) w)
    (hg : ∀ w ∈ S, HasDerivAt g (A w (g w)) w)
    (h0 : f a = g a) : f z = g z := by
  apply sub_eq_zero.mp
  exact zero_initial hcv ha hz hA (f:=fun w => f w-g w)
    (fun w hw => by simpa only [map_sub] using (hf w hw).sub (hg w hw)) (sub_eq_zero.mpr h0)

namespace System
variable (d : System)

theorem A_continuous {q : ℂ} (hq : q ∈ d.spectral) :
    ContinuousOn (d.A q) d.spatial :=
  d.joint_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz => ⟨hq,hz⟩)

theorem solution_unique {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial)
    {f : ℂ → State} (hf : ∀ w ∈ d.spatial, HasDerivAt f (d.A q w (f w)) w)
    (h0 : f d.anchor = d.initial q) : f z = d.solution q z :=
  initial_unique d.spatial_convex d.anchor_mem hz (d.A_continuous hq) hf
    (fun _ hw => d.solution_deriv hq hw) (h0.trans (d.solution_anchor hq).symm)

theorem solution_ne {q z : ℂ} (hq : q ∈ d.spectral) (hz : z ∈ d.spatial)
    (h0 : d.initial q ≠ 0) : d.solution q z ≠ 0 := by
  intro h
  apply h0
  rw [← d.solution_anchor hq]
  exact zero_initial d.spatial_convex hz d.anchor_mem (d.A_continuous hq)
    (fun _ hw => d.solution_deriv hq hw) h

end System
end M15.CentralODE
