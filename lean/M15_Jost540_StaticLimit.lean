import M15_Jost540_StaticVolterra
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exact limit of the globally convergent static Volterra solution.
Every finite term converges by dominated convergence and the infinite sum
commutes with the limit by a uniform factorial majorant. -/
noncomputable section
set_option maxHeartbeats 1800000
open MeasureTheory Set Filter Topology BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.Eulerian
local notation "ω" => staticMassMeasure

theorem staticJ_tendsto_zero : Tendsto staticJ atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall staticJ_nonneg) (g := fun x => (staticC^2)⁻¹*(1+x)⁻¹)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact staticJ_crude_bound x hx
  · have h : Tendsto (fun x : ℝ => 1+x) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    simpa using (tendsto_inv_atTop_zero.comp h).const_mul ((staticC^2)⁻¹)

theorem staticGap_limit (y : ℝ) : Tendsto (fun x => staticGap x y) atTop (𝓝 (staticJ y)) := by
  have h : Tendsto (fun x => staticJ y-staticJ x) atTop (𝓝 (staticJ y)) := by
    simpa using tendsto_const_nhds.sub staticJ_tendsto_zero
  apply h.congr'
  filter_upwards [eventually_ge_atTop y] with x hx
  exact (staticGap_above hx).symm

theorem staticPath_limit (n : ℕ) (a : TupleSpace (n+1)) :
    Tendsto (fun x => staticPath (n+1) x a) atTop
      (𝓝 ((strictChamber (Equiv.refl (Fin (n+1)))).indicator (fun b => (staticMinor b).re) a)) := by
  by_cases h : a ∈ strictChamber (Equiv.refl (Fin (n+1)))
  · rw [indicator_of_mem h]
    have hm : Monotone a := (show StrictMono a from h).monotone
    have hg (j : Fin n) : staticGap (a j.succ) (a j.castSucc) =
        staticJ (a j.castSucc)-staticJ (a j.succ) := staticGap_above (hm (Fin.castSucc_le_succ j))
    simp_rw [staticPath_formula,hg]
    rw [staticMinor,static_ordered_minor staticJ n a hm]
    have hc : (staticJ (a (Fin.last n)):ℂ)*∏ j : Fin n,
        ((staticJ (a j.castSucc):ℂ)-(staticJ (a j.succ):ℂ)) =
        ((staticJ (a (Fin.last n))*∏ j : Fin n,
          (staticJ (a j.castSucc)-staticJ (a j.succ)):ℝ):ℂ) := by push_cast; rfl
    rw [hc,Complex.ofReal_re]
    exact (staticGap_limit _).mul_const _
  · rw [indicator_of_not_mem h]
    have he : (fun x => staticPath (n+1) x a) = fun _ => 0 :=
      funext fun x => staticPath_zero_nonordered n x a (by simpa [strictChamber] using h)
    rw [he]
    exact tendsto_const_nhds

theorem staticIter_limit (n : ℕ) :
    Tendsto (staticIter (n+1)) atTop (𝓝 (staticOrderedReal n)) := by
  rw [show staticIter (n+1) = _ from funext (staticIter_integral (n+1)),staticOrderedReal,
    ← integral_indicator (strictChamber_measurable _)]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun a : TupleSpace (n+1) => ∏ i, staticJ (a i))
  · exact Eventually.of_forall fun x => (staticPath_integrable (n+1) x).aestronglyMeasurable
  · exact Eventually.of_forall fun x => ae_of_all _ fun a => by
      rw [Real.norm_of_nonneg (staticPath_nonneg _ _ _)]
      exact staticPath_bound _ _ _
  · exact staticDiagonal_product_integrable (n+1)
  · exact ae_of_all _ (staticPath_limit n)

theorem staticY_shifted (ξ : ℂ) (x : ℝ) :
    staticY ξ x = 1+∑' n : ℕ, (-ξ)^(n+1)*(staticIter (n+1) x:ℂ) := by
  unfold staticY
  rw [(staticY_summable ξ x).of_norm.tsum_eq_zero_add]
  simp [staticIter]

theorem staticY_limit (ξ : ℂ) : Tendsto (staticY ξ) atTop (𝓝 (staticMinorDet ξ)) := by
  let a : ℕ → ℝ := fun n => (‖ξ‖*staticTraceMass)^(n+1)/((n+1).factorial:ℝ)
  have ha : Summable a := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial _)
  have hc (n : ℕ) : Tendsto (fun x => (-ξ)^(n+1)*(staticIter (n+1) x:ℂ)) atTop
      (𝓝 ((-ξ)^(n+1)*staticCoeff n)) := by
    rw [staticCoeff_eq_real]
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (staticIter_limit n)).const_mul _
  have ht := tendsto_tsum_of_dominated_convergence ha hc
    (Eventually.of_forall fun x n => staticY_term_bound ξ (n+1) x)
  rw [show staticY ξ = _ from funext (staticY_shifted ξ),staticMinorDet]
  exact tendsto_const_nhds.add ht

end M15.Jost522.Fredholm.Eulerian
