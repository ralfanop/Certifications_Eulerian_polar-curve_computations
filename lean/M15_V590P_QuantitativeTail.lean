import M15_V590P_ThresholdImpedance

noncomputable section
set_option maxHeartbeats 300000
open Set Filter Topology Complex MeasureTheory
open scoped Topology
namespace M15.Threshold
open M15.Jost522.Fredholm

theorem sol_inverse_square_tail (base : Profile) (σ : ℝ) (c : ℂ)
    (C : ℝ) (hC : 0 ≤ C)
    (hv : ∀ x : ℝ, ‖Parametric.physicalPotential base σ c x‖ ≤ C/(1+|x|)^4)
    (q : ℂ) (hq : 0 ≤ q.im) {x : ℝ} (hx : 1 ≤ x) :
    ‖sol 0 base σ c q hq x-1‖ ≤
      C*(∑' j, major 0 base σ c j)/(2*x^2) := by
  let M := ∑' j, major 0 base σ c j
  have hM : 0 ≤ M := (norm_nonneg _).trans (sol_bound 0 base σ c q hq x)
  let f := fun y => gap q (gapDistance 0 x y)*Parametric.physicalPotential base σ c y*sol 0 base σ c q hq y
  have he : (∫ y, f y) = ∫ y in Ioi x, f y := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ Ioi x
    · rw [indicator_of_mem hy]
    · rw [indicator_of_not_mem hy]
      have hh : y ≤ x := le_of_not_gt hy
      simp [f,gapDistance,max_eq_right (show 0 ≤ x by linarith),max_eq_right (sub_nonpos.mpr hh),gap_zero_distance]
  rw [sol_equation,add_sub_cancel_left]
  change ‖∫ y, f y‖ ≤ _
  rw [he]
  have hxi : 0 < x := by linarith
  have hint := (integrableOn_Ioi_rpow_of_lt (a:=(-3:ℝ)) (by norm_num) hxi).const_mul (C*M)
  calc
    _ ≤ ∫ y in Ioi x, (C*M)*y^(-3:ℝ) := by
      apply norm_integral_le_of_norm_le hint
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hyx : x < y := hy
      have hy0 : 0 < y := hxi.trans hyx
      have hgap : ‖gap q (gapDistance 0 x y)‖ ≤ y := by
        rw [gapDistance,max_eq_right hxi.le,max_eq_left (sub_nonneg.mpr hyx.le)]
        exact (gap_norm hq (sub_nonneg.mpr hyx.le)).trans (by linarith)
      have hp : ‖Parametric.physicalPotential base σ c y‖ ≤ C/y^4 := by
        apply (hv y).trans
        rw [abs_of_pos hy0]
        exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ hy0.le (by linarith) 4)
      dsimp only [f]; rw [norm_mul,norm_mul]
      calc
        _ ≤ (y*(C/y^4))*M := mul_le_mul (mul_le_mul hgap hp (norm_nonneg _) hy0.le)
          (sol_bound 0 base σ c q hq y) (norm_nonneg _) (by positivity)
        _ = C*M*y^(-3:ℝ) := by
          rw [Real.rpow_neg hy0.le,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
          field_simp; ring
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ)< -1) hxi]
      norm_num
      rw [Real.rpow_neg hxi.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
      ring

end M15.Threshold
