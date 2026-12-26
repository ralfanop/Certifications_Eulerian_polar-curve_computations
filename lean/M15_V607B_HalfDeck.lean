import M15_V607B_HalfRayError
import M15_V607B_HalfArc

noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral M15.Threshold
open scoped Interval Topology
namespace M15.Normalized.ComplexGeometry

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {j : ℤ}
variable (m : MovingFamily g (1/2) j)

theorem half_rayCross_limit :
    Tendsto (fun x : ℝ => (x:ℂ)^2*m.rayCross x) atTop
      (𝓝 (-(∫ s in Ioi (1:ℝ), halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ))))) := by
  apply half_scaled_ray_freeCross_limit g.hk g.hn (phase_turnShift g.hk g.hn j)
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  refine ⟨m.ray hx,(m.ray_R_lt hx).le,?_⟩
  unfold rayCross freeAt posState momState distState LogGeometry.movingScale LogGeometry.movingR
  rw [m.extState_endpoint hx,(m.ray hx).coordinate_exact (m.ray_R_lt hx).le]
  rfl

theorem half_arcCross_limit :
    Tendsto (fun x : ℝ => (x:ℂ)^2*m.arcCross x) atTop
      (𝓝 ((4/3:ℂ)*halfBeta k n*(j:ℂ)*(2*Real.pi*I))) := by
  obtain ⟨ε,hε,h⟩ := m.S_uniform_tendsto
  apply (half_nonlinear_arc_limit g.hk g.hn j m.S ε hε h).congr
  intro x
  unfold arcCross
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  unfold halfArcKernel
  ring

theorem half_realCross_limit :
    Tendsto (fun x : ℝ => (x:ℂ)^2*m.realCross x) atTop
      (𝓝 ((-(∫ s in Ioi (1:ℝ), halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
        ((4/3:ℂ)*halfBeta k n*(j:ℂ)*(2*Real.pi*I)))) := by
  apply (m.half_rayCross_limit.sub m.half_arcCross_limit).congr'
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  rw [← mul_sub,m.realCross_transport hx]

end MovingFamily

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {i j : ℤ}
variable (mi : MovingFamily g (1/2) i) (mj : MovingFamily g (1/2) j)

include mi mj in
/-- The full nonlinear cross-determinant between any two actual sheets
on the finer exceptional-coupling scale. No extra matching hypothesis. -/
theorem half_arbitrary_sheet_cross_limit :
    Tendsto (fun x : ℝ => (x:ℂ)^2*(g.movingScale x*g.crossAt (1/2) (j-i)
      (LogGeometry.deck i (g.movingZ x)) x)) atTop
      (𝓝 (-(4/3:ℂ)*halfBeta k n*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  have h := (mi.S_at_zero_limit.mul mj.half_realCross_limit).sub
    (mj.S_at_zero_limit.mul mi.half_realCross_limit)
  simp only [one_mul] at h
  rw [show
    (-(∫ s in Ioi (1:ℝ), halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
       (4/3:ℂ)*halfBeta k n*(j:ℂ)*(2*Real.pi*I) -
    ((-(∫ s in Ioi (1:ℝ), halfBeta k n/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
       (4/3:ℂ)*halfBeta k n*(i:ℂ)*(2*Real.pi*I)) =
    -(4/3:ℂ)*halfBeta k n*((j-i:ℤ):ℂ)*(2*Real.pi*I) by push_cast; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop mi.cutoff,eventually_gt_atTop mj.cutoff] with x hi hj
  have hei := mi.extState_global hi
  have hej := mj.extState_global hj
  unfold S realCross freeAt distState posState momState modulation
  simp only [continuedDistance_real,show shifted 0 x=(x:ℂ) by simp [shifted],hei,hej]
  unfold LogGeometry.crossAt
  rw [LogGeometry.deck_add,show i+(j-i)=j by ring]
  have h := (scaled_cross_free_identity (g.movingScale x) (g.movingR x) (g.generator.distance x:ℂ)
    (g.state (1/2) (LogGeometry.deck i (g.movingZ x)) x).1
    (g.state (1/2) (LogGeometry.deck i (g.movingZ x)) x).2
    (g.state (1/2) (LogGeometry.deck j (g.movingZ x)) x).1
    (g.state (1/2) (LogGeometry.deck j (g.movingZ x)) x).2).symm
  simp only [LogGeometry.generator] at h
  linear_combination (x:ℂ)^2 * h

end MovingFamily

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

theorem half_actual_pair_center_limit (i j : ℤ) :
    Tendsto (fun x : ℝ => (x:ℂ)^2*(((g.generator.distance x:ℂ)^3)*g.deckCross (1/2) (j-i)
      (deck i (thresholdChart (1/g.generator.distance x))))) atTop
      (𝓝 (-(4/3:ℂ)*halfBeta k n*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  let mi := Classical.choice (movingFamily_exists g (1/2) i)
  let mj := Classical.choice (movingFamily_exists g (1/2) j)
  apply (mi.half_arbitrary_sheet_cross_limit mj).congr
  intro x
  rw [g.crossAt_real]
  rfl

theorem half_actual_pair_frequency_limit (i j : ℤ) :
    Tendsto (fun r : ℝ => (g.generator.U (1/r):ℂ)^2*
      (g.deckCross (1/2) (j-i) (deck i (thresholdChart r))/(r:ℂ)^3))
      (𝓝[>] (0:ℝ))
      (𝓝 (-(4/3:ℂ)*halfBeta k n*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have h := (g.half_actual_pair_center_limit i j).comp (hU.comp tendsto_inv_nhdsGT_zero)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_def,g.generator.distance_U,one_div,inv_inv,Complex.ofReal_inv,inv_pow]
  rw [div_eq_mul_inv,mul_comm ((r:ℂ)^3)⁻¹]

include g in
theorem half_jump_ne (hn : 1 < n) {i j : ℤ} (hij : i ≠ j) :
    -(4/3:ℂ)*halfBeta k n*((j-i:ℤ):ℂ)*(2*Real.pi*I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (halfBeta_ne g.hk hn))
    (by exact_mod_cast (sub_ne_zero.mpr hij.symm))) (mul_ne_zero (mul_ne_zero (by norm_num)
    (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)

theorem half_actual_pair_nonzero (hn : 1 < n) {i j : ℤ} (hij : i ≠ j) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), g.deckCross (1/2) (j-i) (deck i (thresholdChart r)) ≠ 0 := by
  filter_upwards [(g.half_actual_pair_frequency_limit i j).eventually_ne (g.half_jump_ne hn hij)] with r hr
  intro he
  apply hr
  rw [he,zero_div,mul_zero]

theorem half_deck_period_subgroup (hn : 1 < n) :
    g.deckPeriodSubgroup (1/2) = ⊥ := by
  apply le_antisymm _ bot_le
  intro j hj
  rw [AddSubgroup.mem_bot]
  by_contra hne
  have h := g.half_actual_pair_nonzero hn (i:=0) (j:=j) (Ne.symm hne)
  have hzero : g.deckPeriod (1/2) j := hj
  have hf : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), g.deckCross (1/2) j (thresholdChart r) = 0 :=
    Eventually.of_forall fun r => hzero _
  simp only [sub_zero,deck_zero] at h
  obtain ⟨r,hr,hz⟩ := (h.and hf).exists
  exact hr hz

theorem half_period_iff (hn : 1 < n) (j : ℤ) :
    g.deckPeriod (1/2) j ↔ j=0 := by
  change j ∈ g.deckPeriodSubgroup (1/2) ↔ j=0
  rw [g.half_deck_period_subgroup hn,AddSubgroup.mem_bot]

end LogGeometry
end M15.Normalized.ComplexGeometry
