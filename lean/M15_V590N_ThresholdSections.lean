import M15_V590N_ThresholdPhysical

noncomputable section
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
theorem sol_fixed_cont (A : ℝ) (base : M15.Jost522.Fredholm.Profile) (σ : ℝ) (c : ℂ) (q : ClosedWave) :
    Continuous (sol A base σ c q.val q.property) := by
  let f : ℝ → ClosedWave × ℝ := fun x => (q,x)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  have H := (sol_joint_cont A base σ c).comp hf
  simpa only [Function.comp_def,f] using H

theorem sol_fixed_q_cont (A : ℝ) (base : M15.Jost522.Fredholm.Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Continuous (fun q : ClosedWave => sol A base σ c q.val q.property x) := by
  let f : ClosedWave → ClosedWave × ℝ := fun q => (q,x)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  have H := (sol_joint_cont A base σ c).comp hf
  simpa only [Function.comp_def,f] using H
end M15.Threshold
