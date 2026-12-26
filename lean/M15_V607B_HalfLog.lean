import M15_V607B_HalfConsequences
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex M15.Threshold
open scoped Topology
namespace M15.Normalized.ComplexGeometry

/-- A finite derivative limit at the positive end determines the
leading linear growth rate without an additional growth hypothesis. -/
theorem slope_limit_of_derivative_limit {f f' : ℝ → ℝ} {a : ℝ}
    (hd : ∀ᶠ x in atTop, HasDerivAt f (f' x) x)
    (h : Tendsto f' atTop (𝓝 a)) :
    Tendsto (fun x : ℝ => f x/x) atTop (𝓝 a) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    let m := (b+a)/2
    have hm : m < a := by dsimp [m]; linarith
    have hb' : b < m := by dsimp [m]; linarith
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hd.and (tendsto_const_nhds.eventually_lt h hm))
    let F := fun x : ℝ => f x-m*x
    have hder (x : ℝ) (hx : R ≤ x) : HasDerivAt F (f' x-m) x := by
      simpa [F] using (hR x hx).1.sub ((hasDerivAt_id x).const_mul m)
    have hmono : MonotoneOn F (Ici R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici R)
      · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hder x (interior_subset hx)).deriv]
        exact sub_nonneg.mpr (hR x (interior_subset hx)).2.le
    have hh := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (F R)).const_add m
    simp only [mul_zero,add_zero] at hh
    have hlt := tendsto_const_nhds.eventually_lt hh hb'
    filter_upwards [hlt,eventually_ge_atTop (max R 1)] with x hx hxR
    have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right R 1).trans hxR)
    have hF := hmono (mem_Ici.mpr le_rfl : R ∈ Ici R) (mem_Ici.mpr ((le_max_left R 1).trans hxR)) ((le_max_left R 1).trans hxR)
    change b < m+F R*x⁻¹ at hx
    apply hx.trans_le
    apply (le_div_iff₀ hx0).mpr
    have he : x⁻¹*x = 1 := inv_mul_cancel₀ hx0.ne'
    calc
      (m+F R*x⁻¹)*x = m*x+F R := by rw [add_mul,mul_assoc,he,mul_one]
      _ ≤ f x := by dsimp [F] at hF ⊢; linarith
  · intro b hb
    let m := (b+a)/2
    have hm : a < m := by dsimp [m]; linarith
    have hb' : m < b := by dsimp [m]; linarith
    obtain ⟨R,hR⟩ := eventually_atTop.mp (hd.and (h.eventually_lt tendsto_const_nhds hm))
    let F := fun x : ℝ => m*x-f x
    have hder (x : ℝ) (hx : R ≤ x) : HasDerivAt F (m-f' x) x := by
      simpa [F] using ((hasDerivAt_id x).const_mul m).sub (hR x hx).1
    have hmono : MonotoneOn F (Ici R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici R)
      · exact fun x hx => (hder x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hder x (interior_subset hx)).deriv]
        exact sub_nonneg.mpr (hR x (interior_subset hx)).2.le
    have hh := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul (-F R)).const_add m
    simp only [mul_zero,add_zero] at hh
    have hlt := hh.eventually_lt tendsto_const_nhds hb'
    filter_upwards [hlt,eventually_ge_atTop (max R 1)] with x hx hxR
    have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right R 1).trans hxR)
    have hF := hmono (mem_Ici.mpr le_rfl : R ∈ Ici R) (mem_Ici.mpr ((le_max_left R 1).trans hxR)) ((le_max_left R 1).trans hxR)
    change m+(-F R)*x⁻¹ < b at hx
    apply lt_of_le_of_lt _ hx
    apply (div_le_iff₀ hx0).mpr
    have he : x⁻¹*x = 1 := inv_mul_cancel₀ hx0.ne'
    rw [add_mul,mul_assoc,he,mul_one]
    dsimp [F] at hF ⊢
    linarith

theorem log_distance_over_generator {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    Tendsto (fun x : ℝ => Real.log ((scaledGenerator k hk.le n).distance x)/x)
      atTop (𝓝 (2*(n:ℝ)*k)) := by
  apply slope_limit_of_derivative_limit _ (real_J_over_distance hk hn)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  let g := scaledGenerator k hk.le n
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hp : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  exact (g.distance_deriv x).log hp.ne'

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B)

/-- Conventional logarithmic normalization of the nonlinear sheet jump:
the exact inverse generator scale may be replaced by log(1/r). -/
theorem half_actual_pair_log_frequency_limit (i j : ℤ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^2*
      (g.deckCross (1/2) (j-i) (deck i (thresholdChart r))/(r:ℂ)^3))
      (𝓝[>] (0:ℝ))
      (𝓝 ((2*(n:ℂ)*(k:ℂ))^2*(-(4/3:ℂ)*halfBeta k n*((j-i:ℤ):ℂ)*(2*Real.pi*I)))) := by
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have ht := hU.comp tendsto_inv_nhdsGT_zero
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp ((log_distance_over_generator g.hk g.hn).comp ht)
  simp only [Function.comp_def,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_ofNat] at hh
  have h := (hh.pow 2).mul (g.half_actual_pair_frequency_limit i j)
  apply h.congr'
  have hp := ht.eventually (eventually_gt_atTop (0:ℝ))
  filter_upwards [hp] with r hr
  have hr0 : (g.generator.U r⁻¹:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  change ((Real.log (g.generator.distance (g.generator.U r⁻¹)):ℂ)/(g.generator.U r⁻¹:ℂ))^2*
    ((g.generator.U (1/r):ℂ)^2*(g.deckCross (1/2) (j-i) (deck i (thresholdChart r))/(r:ℂ)^3)) = _
  rw [g.generator.distance_U,one_div]
  have he : ((Real.log r⁻¹:ℂ)/(g.generator.U r⁻¹:ℂ))^2*(g.generator.U r⁻¹:ℂ)^2 =
      (Real.log r⁻¹:ℂ)^2 := by rw [← mul_pow,div_mul_cancel₀ _ hr0]
  rw [← mul_assoc,he]

theorem half_actual_pair_log_frequency_explicit (i j : ℤ) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^2*
      (g.deckCross (1/2) (j-i) (deck i (thresholdChart r))/(r:ℂ)^3))
      (𝓝[>] (0:ℝ))
      (𝓝 ((8/3:ℂ)*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^2*((j-i:ℤ):ℂ)*(2*Real.pi*I))) := by
  have h := g.half_actual_pair_log_frequency_limit i j
  have hA : (2*(n:ℂ)*(k:ℂ)) ≠ 0 := mul_ne_zero
    (mul_ne_zero (by norm_num) (by exact_mod_cast g.hn.ne')) (by exact_mod_cast g.hk.ne')
  convert h using 2
  unfold halfBeta
  field_simp [hA]
  ring

end LogGeometry
end M15.Normalized.ComplexGeometry
