import M15_V590T_PeriodConsequences

noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Complex MeasureTheory M15.Threshold
open scoped Topology
namespace M15.Normalized.ComplexGeometry

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {i j : ℤ}
variable (mi : MovingFamily g c i) (mj : MovingFamily g c j)

include mi mj in
/-- Difference between any two actual sheets, not just sheet zero and
a deck translate. The coefficient depends exactly on their integer
separation. -/
theorem arbitrary_sheet_cross_limit :
    Tendsto (fun x : ℝ => g.movingScale x*g.crossAt c (j-i)
      (LogGeometry.deck i (g.movingZ x)) x) atTop
      (𝓝 (-(4/3:ℂ)*inverseFourth k n c*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  have h := (mi.S_at_zero_limit.mul mj.realCross_limit).sub
    (mj.S_at_zero_limit.mul mi.realCross_limit)
  simp only [one_mul] at h
  rw [show
    (-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
       (4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I) -
    ((-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
       (4/3:ℂ)*inverseFourth k n c*(i:ℂ)*(2*Real.pi*I)) =
    -(4/3:ℂ)*inverseFourth k n c*((j-i:ℤ):ℂ)*(2*Real.pi*I) by push_cast; ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop mi.cutoff,eventually_gt_atTop mj.cutoff] with x hi hj
  have hei := mi.extState_global hi
  have hej := mj.extState_global hj
  unfold S realCross freeAt distState posState momState modulation
  simp only [continuedDistance_real,show shifted 0 x=(x:ℂ) by simp [shifted],hei,hej]
  unfold LogGeometry.crossAt
  rw [LogGeometry.deck_add,show i+(j-i)=j by ring]
  exact (scaled_cross_free_identity (g.movingScale x) (g.movingR x) (g.generator.distance x:ℂ)
    (g.state c (LogGeometry.deck i (g.movingZ x)) x).1
    (g.state c (LogGeometry.deck i (g.movingZ x)) x).2
    (g.state c (LogGeometry.deck j (g.movingZ x)) x).1
    (g.state c (LogGeometry.deck j (g.movingZ x)) x).2).symm

end MovingFamily

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem actual_pair_center_limit (i j : ℤ) :
    Tendsto (fun x : ℝ => ((g.generator.distance x:ℂ)^3)*g.deckCross c (j-i)
      (deck i (thresholdChart (1/g.generator.distance x)))) atTop
      (𝓝 (-(4/3:ℂ)*inverseFourth k n c*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  let mi := Classical.choice (movingFamily_exists g c i)
  let mj := Classical.choice (movingFamily_exists g c j)
  apply (mi.arbitrary_sheet_cross_limit mj).congr
  intro x
  rw [g.crossAt_real]
  rfl

/-- The moving-distance limit is the unrestricted positive imaginary
frequency threshold limit, since proper distance is an order
isomorphism on the real line. -/
theorem actual_pair_cubic_frequency_limit (i j : ℤ) :
    Tendsto (fun r : ℝ => g.deckCross c (j-i) (deck i (thresholdChart r))/(r:ℂ)^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(4/3:ℂ)*inverseFourth k n c*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  have hU : Tendsto g.generator.U atTop atTop := by
    exact g.generator.distanceIso.symm.tendsto_atTop
  have h := (g.actual_pair_center_limit c i j).comp (hU.comp tendsto_inv_nhdsGT_zero)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  simp only [Function.comp_def,g.generator.distance_U,one_div,inv_inv,Complex.ofReal_inv,inv_pow]
  rw [div_eq_mul_inv,mul_comm]

theorem actual_pair_cubic_nonzero (hc : c ≠ 1/2) {i j : ℤ} (hij : i ≠ j) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), g.deckCross c (j-i) (deck i (thresholdChart r)) ≠ 0 := by
  have h := g.actual_pair_cubic_frequency_limit c i j
  have hn : -(4/3:ℂ)*inverseFourth k n c*((j-i:ℤ):ℂ)*(2*Real.pi*I) ≠ 0 := by
    simpa [neg_mul] using neg_ne_zero.mpr (concrete_cubic_born_jump_ne g.hk g.hn hc (sub_ne_zero.mpr hij.symm))
  filter_upwards [h.eventually_ne hn] with r hr
  intro he
  apply hr
  rw [he,zero_div]

end LogGeometry
end M15.Normalized.ComplexGeometry
