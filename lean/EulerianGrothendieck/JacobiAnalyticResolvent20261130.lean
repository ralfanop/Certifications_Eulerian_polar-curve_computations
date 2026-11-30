import EulerianGrothendieck.JacobiLocalJetCutoff20261130
import EulerianGrothendieck.JacobiStrongCompressions20261127
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Algebra.Spectrum

noncomputable section
open Filter Set Finset
open scoped Topology ENNReal
namespace M12AnalyticResolvent
open M12BilateralJacobi M12DKBilateral M12StrongCompressions
open M12LocalJetCutoff M12JacobiPropagation

/-- Literal inverses of the bounded bilateral operators exist uniformly
outside the unit disk, independently of the compression index. -/
theorem exterior_resolvent (u : Bonds) (z : ℂ) (hz : 1 < ‖z‖) :
    z ∈ resolventSet ℂ (J u) := by
  apply spectrum.mem_resolventSet_of_norm_lt_mul
  calc
    _ ≤ 1*1 := mul_le_mul (J_norm_le u) ContinuousLinearMap.norm_id_le
      (norm_nonneg _) zero_le_one
    _ < _ := by simpa using hz

theorem resolvent_inverse_equations (A : Op) (z : ℂ) (hz : z ∈ resolventSet ℂ A) :
    (z • (1:Op)-A)*resolvent A z = 1 ∧
      resolvent A z*(z • (1:Op)-A) = 1 := by
  rw [spectrum.resolvent_eq hz]
  have hu : (↑hz.unit : Op) = z • (1:Op)-A := by
    rw [hz.unit_spec,Algebra.algebraMap_eq_smul_one]
  rw [← hu]
  exact ⟨Units.mul_inv _,Units.inv_mul _⟩

/-- Resolvent norm estimate from the inverse equation and the triangle
inequality, with no spectral measure or unverified contour premise. -/
theorem resolvent_norm_bound (A : Op) (B : ℝ) (hA : ‖A‖ ≤ B)
    (z : ℂ) (hz : B < ‖z‖) (hu : z ∈ resolventSet ℂ A) :
    ‖resolvent A z‖ ≤ 1/(‖z‖-B) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let y := resolvent A z x
  have h := congrArg (fun T : Op => T x) (resolvent_inverse_equations A z hu).1
  change z • y-A y = x at h
  have he : z • y = x+A y := by rw [← h]; abel
  have hn : ‖z‖*‖y‖ ≤ ‖x‖+B*‖y‖ := by
    rw [← norm_smul,he]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl ((A.le_opNorm y).trans
        (mul_le_mul_of_nonneg_right hA (norm_nonneg y))))
  change ‖y‖ ≤ (1/(‖z‖-B))*‖x‖
  rw [one_div,inv_mul_eq_div]
  apply (le_div_iff₀ (sub_pos.mpr hz)).2
  nlinarith

/-- Strong removal of the actual bounded Jacobi cutoff for the entire
exterior resolvent, not merely a finite-power coefficient. -/
theorem cutoff_resolvent_strong (u : Bonds) (z : ℂ) (hz : 1 < ‖z‖) (x : H) :
    Tendsto (fun N : ℕ => resolvent (J (cut u N)) z x) atTop
      (𝓝 (resolvent (J u) z x)) := by
  let y := resolvent (J u) z x
  let d : ℕ → H := fun N => (J (cut u N)-J u) y
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d,ContinuousLinearMap.sub_apply] using
      (cutoff_strong u y).sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => J u y) atTop (𝓝 (J u y)))
  have hN (N : ℕ) : ‖resolvent (J (cut u N)) z‖ ≤ 1/(‖z‖-1) :=
    resolvent_norm_bound _ 1 (J_norm_le _) z hz (exterior_resolvent _ z hz)
  have he (N : ℕ) :
      resolvent (J (cut u N)) z x - resolvent (J u) z x =
        resolvent (J (cut u N)) z (d N) := by
    have h := congrArg (fun T : Op => T x)
      (spectrum.resolvent_sub_resolvent (exterior_resolvent (cut u N) z hz)
        (exterior_resolvent u z hz))
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => (1/(‖z‖-1))*‖d N‖) atTop (𝓝 0) := by
    simpa using hd.norm.const_mul (1/(‖z‖-1))
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hlim
  filter_upwards [] with N
  rw [he N]
  exact ((resolvent (J (cut u N)) z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hN N) (norm_nonneg _))

def jetFamily (A : Op) (jet : ℕ → ℕ → ℝ) (R N : ℕ) (e : ℂ) : Op :=
  A + ∑ q ∈ range N, e^(q+1) • jetOperator jet (q+1) R

theorem jetFamily_zero (A : Op) (jet : ℕ → ℕ → ℝ) (R N : ℕ) :
    jetFamily A jet R N 0 = A := by
  unfold jetFamily
  have hs : (∑ q ∈ range N, (0:ℂ)^(q+1) • jetOperator jet (q+1) R) = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    rw [zero_pow (Nat.succ_ne_zero q),zero_smul]
  rw [hs,add_zero]

theorem jetFamily_analytic (A : Op) (jet : ℕ → ℕ → ℝ) (R N : ℕ) (e : ℂ) :
    AnalyticAt ℂ (jetFamily A jet R N) e := by
  unfold jetFamily
  apply analyticAt_const.add
  have he : (fun t : ℂ => ∑ q ∈ range N, t^(q+1) • jetOperator jet (q+1) R) =
      ∑ q ∈ range N, (fun t : ℂ => t^(q+1) • jetOperator jet (q+1) R) := by
    funext t
    rw [Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ (fun q _ => (analyticAt_id.pow (q+1)).smul analyticAt_const)

/-- Actual analytic resolvent for the literal position-dependent jet
polynomial at the frozen point. Invertibility is obtained from the
exterior resolvent rather than assumed for the family. -/
theorem cutoff_jet_resolvent_analytic (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ)
    (z : ℂ) (hz : 1 < ‖z‖) :
    AnalyticAt ℂ (fun e : ℂ => resolvent (jetFamily (J u) jet R N e) z) 0 := by
  let F : ℂ → Op := fun e => z • (1:Op)-jetFamily (J u) jet R N e
  have hF : AnalyticAt ℂ F 0 :=
    analyticAt_const.sub (jetFamily_analytic (J u) jet R N 0)
  have hu : IsUnit (F 0) := by
    unfold F
    rw [jetFamily_zero,← Algebra.algebraMap_eq_smul_one]
    exact exterior_resolvent u z hz
  have hi : AnalyticAt ℂ Ring.inverse (F 0) :=
    analyticOnNhd_inverse (𝕜 := ℂ) (F 0) hu
  simpa only [Function.comp_def,F,resolvent,Algebra.algebraMap_eq_smul_one] using hi.comp hF

theorem cutoff_jet_entry_analytic (u : Bonds) (jet : ℕ → ℕ → ℝ) (R N : ℕ)
    (z : ℂ) (hz : 1 < ‖z‖) (k l : ℤ) :
    AnalyticAt ℂ (fun e : ℂ => entry (resolvent (jetFamily (J u) jet R N e) z) k l) 0 := by
  exact ((entryMap k l).analyticAt _).comp (cutoff_jet_resolvent_analytic u jet R N z hz)

end M12AnalyticResolvent
#print axioms M12AnalyticResolvent.exterior_resolvent
#print axioms M12AnalyticResolvent.resolvent_inverse_equations
#print axioms M12AnalyticResolvent.resolvent_norm_bound
#print axioms M12AnalyticResolvent.cutoff_resolvent_strong
#print axioms M12AnalyticResolvent.jetFamily_zero
#print axioms M12AnalyticResolvent.jetFamily_analytic
#print axioms M12AnalyticResolvent.cutoff_jet_resolvent_analytic
#print axioms M12AnalyticResolvent.cutoff_jet_entry_analytic
