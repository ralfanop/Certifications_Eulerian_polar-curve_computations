import Manuscript15.CreaseScaledLimit20261202
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! M15 equation (846), 848-equation edition: pass from the
quantitative uniform estimate to the actual M^(-1/4) limit. -/
noncomputable section
open Filter
open scoped Topology
namespace Manuscript15.CreaseFilterLimit20261202
open Manuscript15.CreaseScaledLimit20261202

def eps (M : ℝ) : ℝ := M ^ (-(1/4:ℝ))

theorem eps_tendsto : Tendsto eps atTop (𝓝 0) :=
  Real.tendsto_rpow_neg_atTop (by norm_num : 0 < (1/4:ℝ))

theorem eps_positive : ∀ᶠ M : ℝ in atTop, 0 < eps M := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  exact Real.rpow_pos_of_pos hM _

theorem uniform_real_limit (R L η : ℝ) (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hη : 0 < η) :
    ∀ᶠ M : ℝ in atTop, ∀ v l : ℝ, |v| ≤ R → |l| ≤ L →
      |scaled (eps M) v l-limitValue v l| < η := by
  obtain ⟨d,A,hd,hA,hbox⟩ := uniform_box R L hR hL
  have hsmall : ∀ᶠ M : ℝ in atTop, eps M < d :=
    (tendsto_order.1 eps_tendsto).2 d hd
  have ht : Tendsto (fun M : ℝ => A*(eps M)^2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A)).mul (eps_tendsto.pow 2)
  have herr : ∀ᶠ M : ℝ in atTop, A*(eps M)^2 < η :=
    (tendsto_order.1 ht).2 η hη
  filter_upwards [eps_positive,hsmall,herr] with M hp hs he
  intro v l hv hl
  exact (hbox (eps M) v l hp hs.le hv hl).trans_lt he

theorem actual_limit_real (v l : ℝ) :
    Tendsto (fun M : ℝ => scaled (eps M) v l) atTop (𝓝 (limitValue v l)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  filter_upwards [uniform_real_limit |v| |l| η (abs_nonneg _) (abs_nonneg _) hη] with M hM
  simpa [Real.dist_eq] using hM v l le_rfl le_rfl

theorem actual_limit_nat (v l : ℝ) :
    Tendsto (fun M : ℕ => scaled (eps (M:ℝ)) v l) atTop (𝓝 (limitValue v l)) :=
  (actual_limit_real v l).comp tendsto_natCast_atTop_atTop

end Manuscript15.CreaseFilterLimit20261202
#print axioms Manuscript15.CreaseFilterLimit20261202.eps_tendsto
#print axioms Manuscript15.CreaseFilterLimit20261202.eps_positive
#print axioms Manuscript15.CreaseFilterLimit20261202.uniform_real_limit
#print axioms Manuscript15.CreaseFilterLimit20261202.actual_limit_real
#print axioms Manuscript15.CreaseFilterLimit20261202.actual_limit_nat
