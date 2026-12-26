import M15_V590L_CompactGreen

noncomputable section
set_option maxHeartbeats 700000
open Set Complex Filter Topology MeasureTheory intervalIntegral
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem cutoffResolvent_response {T : ℝ} (hT : 0 ≤ T) {q : ℂ} (hq : q ∈ D)
    {f : ℝ → ℂ} (hf : Continuous f) (x : CompactInterval T) :
    d.cutoffResolvent T q ⟨fun t => f t.val,hf.comp continuous_subtype_val⟩ x =
      d.response q (-T) T f x.val := by
  rw [d.cutoffResolvent_apply hq]
  change (∫ y : CompactInterval T, d.green x.val y.val q*f y.val ∂intervalMeasure T) = _
  rw [intervalMeasure,integral_subtype_comap measurableSet_Icc (fun y => d.green x.val y q*f y),
    integral_Icc_eq_integral_Ioc,← integral_of_le (show -T ≤ T by linarith),
    ← d.response_kernel_integral hq hf x.property.1 x.property.2]

theorem response_right_outgoing {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T : ℝ} (hzero : ∀ t ≥ T, f t=0) {x : ℝ} (hx : T ≤ x) :
    d.response q (-T) T f x = (-d.lowerInt q (-T) f T/d.W q)*d.rightProper q x := by
  have hleft : Continuous (fun t => d.leftProper q t*f t) := (d.leftProper_solves hq).1.continuous.mul hf
  have hzeroL : (∫ t in T..x, d.leftProper q t*f t) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    simp [hzero t ht.1]
  have hzeroR : d.upperInt q T f x = 0 := by
    rw [upperInt,integral_symm,neg_eq_zero,← intervalIntegral.integral_zero]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    simp [hzero t ht.1]
  have hL : d.lowerInt q (-T) f x = d.lowerInt q (-T) f T := by
    unfold lowerInt
    rw [← integral_add_adjacent_intervals (hleft.intervalIntegrable (-T) T) (hleft.intervalIntegrable T x),hzeroL,add_zero]
  rw [response,hzeroR,hL]
  ring

theorem response_left_outgoing {q : ℂ} (hq : q ∈ D) {f : ℝ → ℂ} (hf : Continuous f)
    {T : ℝ} (hzero : ∀ t ≤ -T, f t=0) {x : ℝ} (hx : x ≤ -T) :
    d.response q (-T) T f x = (-d.upperInt q T f (-T)/d.W q)*d.leftProper q x := by
  have hright : Continuous (fun t => d.rightProper q t*f t) := (d.rightProper_solves hq).1.continuous.mul hf
  have hzeroR : (∫ t in x..(-T), d.rightProper q t*f t) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    simp [hzero t ht.2]
  have hzeroL : d.lowerInt q (-T) f x = 0 := by
    rw [lowerInt,integral_symm,neg_eq_zero,← intervalIntegral.integral_zero]
    apply integral_congr
    intro t ht
    rw [uIcc_of_le hx] at ht
    simp [hzero t ht.2]
  have hR : d.upperInt q T f x = d.upperInt q T f (-T) := by
    unfold upperInt
    rw [← integral_add_adjacent_intervals (hright.intervalIntegrable x (-T)) (hright.intervalIntegrable (-T) T),hzeroR,zero_add]
  rw [response,hzeroL,hR]
  ring

theorem no_common_outgoing_nonzero {q : ℂ} (hq : q ∈ D) (hn : d.W q ≠ 0) {u : ℝ → ℂ}
    (hl : ∃ c : ℂ, u=fun x => c*d.leftProper q x)
    (hr : ∃ c : ℂ, u=fun x => c*d.rightProper q x) : u=0 := by
  by_contra h
  exact hn ((d.W_mode_iff hq).mpr ⟨u,h,hl,hr⟩)

end M15.Normalized.ComplexGeometry.CentralData
