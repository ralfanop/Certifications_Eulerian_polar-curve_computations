import M15_V590P_ConcreteTailUpper
import M15_V590P_ConcreteTailLower

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex MeasureTheory
open scoped ENNReal
namespace M15.Threshold
open M15.GeneralContour M15.Jost522.Fredholm
open M15.Jost522.Fredholm.Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)

theorem sol_uniform_tail (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ)
    (q : ℂ) (hq : 0 ≤ q.im) :
    ‖sol A base σ c q hq x-1‖ ≤
      ((1+‖(σ:ℂ)*c‖)*(∑' j, major A base σ c j))*(momentMeasure A base).real (Ioi x) := by
  let K := kernel A q hq
  let U := couplingWeight base σ c
  let ν := momentMeasure A base
  let C := 1+‖(σ:ℂ)*c‖
  let M := ∑' j, major A base σ c j
  have hb : ∀ y, ‖U y‖ ≤ C := couplingWeight_norm base σ c
  have he : (∫ y, gapKernel K x y*U y*sol A base σ c q hq y ∂ν) =
      ∫ y in Ioi x, gapKernel K x y*U y*sol A base σ c q hq y ∂ν := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ Ioi x
    · rw [indicator_of_mem hy]
    · rw [indicator_of_not_mem hy,gapKernel_below K (le_of_not_gt hy),zero_mul,zero_mul]
  have hsol := volterraSolution_equation K ν U (couplingWeight_cont base σ c) C hb x
  change sol A base σ c q hq x = 1+∫ y, gapKernel K x y*U y*sol A base σ c q hq y ∂ν at hsol
  rw [hsol,add_sub_cancel_left,he]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro y _
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (1*C)*M := mul_le_mul (mul_le_mul (K.bound _ _) (hb y) (norm_nonneg _) zero_le_one)
      (sol_bound A base σ c q hq y) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem sol_uniform_approach (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℝ, ∀ x : ℝ, T ≤ x → ∀ q : ℂ, ∀ hq : 0 ≤ q.im,
      ‖sol A base σ c q hq x-1‖ < ε := by
  have ht := (measure_tail_zero (momentMeasure A base)).const_mul
    ((1+‖(σ:ℂ)*c‖)*(∑' j, major A base σ c j))
  have ht' := ht.eventually_lt tendsto_const_nhds (show _ < ε by simpa using hε)
  obtain ⟨T,hT⟩ := eventually_atTop.mp ht'
  exact ⟨T,fun x hx q hq => (sol_uniform_tail A base σ c x q hq).trans_lt (hT x hx)⟩

theorem sol_along_diverging {α : Type*} {l : Filter α} (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ)
    (q : α → ℂ) (hq : ∀ t, 0 ≤ (q t).im) (X : α → ℝ) (hX : Tendsto X l atTop) :
    Tendsto (fun t => sol A base σ c (q t) (hq t) (X t)) l (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,hT⟩ := sol_uniform_approach A base σ c ε hε
  filter_upwards [hX.eventually (eventually_ge_atTop T)] with t ht
  rw [dist_eq_norm]
  exact hT _ ht _ _

end M15.Threshold
