import M15_V590T_ConnectorEstimate

noncomputable section
set_option maxHeartbeats 1100000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Threshold

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def freeAt (x v : ℝ) : ℂ := freeCross (g.movingR x) (m.distState x v) (m.posState x v) (m.momState x v)

def rayCross (x : ℝ) : ℂ := g.movingScale x*m.freeAt x (turnShift k n j)

def arcCross (x : ℝ) : ℂ := ∫ v in (0:ℝ)..turnShift k n j,
    arcKernel k g.hk.le n c x v*m.S x v

def realCross (x : ℝ) : ℂ := g.movingScale x*m.freeAt x 0

theorem rayCross_limit :
    Tendsto m.rayCross atTop
      (𝓝 (-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ))))) := by
  apply scaled_ray_freeCross_limit g.hk g.hn c (phase_turnShift g.hk g.hn j)
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  refine ⟨m.ray hx,(m.ray_R_lt hx).le,?_⟩
  unfold rayCross freeAt posState momState distState LogGeometry.movingScale LogGeometry.movingR
  rw [m.extState_endpoint hx,(m.ray hx).coordinate_exact (m.ray_R_lt hx).le]
  rfl

theorem arcCross_limit :
    Tendsto m.arcCross atTop (𝓝 ((4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I))) := by
  obtain ⟨ε,hε,h⟩ := m.S_uniform_tendsto
  exact nonlinear_arc_limit g.hk g.hn c j m.S ε hε h

theorem arc_integrand_exact (x v : ℝ) :
    g.movingScale x*(m.J x v*m.V x v*Complex.exp (-g.movingR x*m.distState x v)*m.posState x v) =
      arcKernel k g.hk.le n c x v*m.S x v := by
  let a := (g.generator.distance x:ℂ)
  let D := continuedDistance k g.hk.le n x v
  let P₀ := P k n c (shifted v x)
  let J₀ := Jplus k n (shifted v x)
  let F := m.posState x v
  change a^3*(I*J₀*P₀*Complex.exp (-(1/a)*D)*F) =
    (I*a^3*(P₀*J₀)*Complex.exp (-2*D/a))*(Complex.exp ((1/a)*D)*F)
  have he : Complex.exp (-2*D/a)*Complex.exp ((1/a)*D) =
      Complex.exp (-(1/a)*D) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [show (I*a^3*(P₀*J₀)*Complex.exp (-2*D/a))*(Complex.exp ((1/a)*D)*F) =
      I*a^3*(P₀*J₀)*(Complex.exp (-2*D/a)*Complex.exp ((1/a)*D))*F by ring,he]
  ring

theorem realCross_transport {x : ℝ} (hx : m.cutoff < x) :
    m.realCross x = m.rayCross x-m.arcCross x := by
  let y := turnShift k n j
  have hv (v : ℝ) (hv : v ∈ [[(0:ℝ),y]]) : |v| < m.T :=
    (abs_le_of_uIcc_zero hv).trans_lt m.inside
  have hJ : ContinuousOn (m.J x) [[(0:ℝ),y]] := by
    intro v h
    have hcont := (Jplus_analytic k n
        (m.endGeom.regular (m.endGeom.shifted_mem (m.end_lt hx) (hv v h))).2).continuousAt
    exact (continuousAt_const.mul (hcont.comp (f:=fun t : ℝ => shifted t x) (x:=v) (shifted_vertical_deriv x v).continuousAt)).continuousWithinAt
  have hP : ContinuousOn (m.V x) [[(0:ℝ),y]] := by
    intro v h
    have hcont := (P_analytic k n c
        (m.endGeom.regular (m.endGeom.shifted_mem (m.end_lt hx) (hv v h))).1).continuousAt
    exact (hcont.comp (f:=fun t : ℝ => shifted t x) (x:=v) (shifted_vertical_deriv x v).continuousAt).continuousWithinAt
  have hD : ContinuousOn (m.distState x) [[(0:ℝ),y]] :=
    fun v h => (m.distState_deriv hx (hv v h)).continuousAt.continuousWithinAt
  have hF : ContinuousOn (m.posState x) [[(0:ℝ),y]] :=
    fun v h => (m.pos_deriv hx (hv v h)).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun v => m.J x v*m.V x v*Complex.exp (-g.movingR x*m.distState x v)*m.posState x v) volume 0 y :=
    (((hJ.mul hP).mul (continuousOn_const.mul hD).cexp).mul hF).intervalIntegrable
  have h := freeCross_transport
    (r:=g.movingR x) (D:=m.distState x) (F:=m.posState x) (G:=m.momState x)
    (J:=m.J x) (U:=m.V x) (a:=0) (b:=y)
    (fun v h => m.distState_deriv hx (hv v h))
    (fun v h => m.pos_deriv hx (hv v h))
    (fun v h => m.mom_deriv hx (hv v h)) hi
  have he : m.arcCross x =
    g.movingScale x*(∫ v in (0:ℝ)..y, m.J x v*m.V x v*
      Complex.exp (-g.movingR x*m.distState x v)*m.posState x v) := by
    rw [← intervalIntegral.integral_const_mul]
    unfold arcCross
    apply intervalIntegral.integral_congr
    intro v _
    exact (m.arc_integrand_exact x v).symm
  unfold realCross rayCross freeAt
  rw [he,← h]
  ring

theorem realCross_limit :
    Tendsto m.realCross atTop
      (𝓝 ((-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
        ((4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I)))) := by
  apply (m.rayCross_limit.sub m.arcCross_limit).congr'
  filter_upwards [eventually_gt_atTop m.cutoff] with x hx
  exact (m.realCross_transport hx).symm

include m in
theorem actual_deck_cross_limit (m₀ : MovingFamily g c 0) :
    Tendsto (fun x : ℝ => g.movingScale x*g.crossAt c j (g.movingZ x) x) atTop
      (𝓝 (-(4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I))) := by
  have h0 := m₀.realCross_limit
  simp only [Int.cast_zero,mul_zero,zero_mul,sub_zero] at h0
  have h := (m₀.S_at_zero_limit.mul m.realCross_limit).sub (m.S_at_zero_limit.mul h0)
  simp only [one_mul] at h
  rw [show (-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) -
       ((4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I)) -
       (-(∫ s in Ioi (1:ℝ), inverseFourth k n c/(s:ℂ)^4*Complex.exp (-2*(s:ℂ)))) =
       -(4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I) by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop m.cutoff,eventually_gt_atTop m₀.cutoff] with x hx hx₀
  have he := m.extState_global hx
  have h₀ := m₀.extState_global hx₀
  rw [LogGeometry.deck_zero] at h₀
  unfold S realCross freeAt distState posState momState modulation
  simp only [continuedDistance_real,show shifted 0 x=(x:ℂ) by simp [shifted],he,h₀]
  exact (scaled_cross_free_identity (g.movingScale x) (g.movingR x) (g.generator.distance x:ℂ)
    (g.state c (g.movingZ x) x).1 (g.state c (g.movingZ x) x).2
    (g.state c (LogGeometry.deck j (g.movingZ x)) x).1
    (g.state c (LogGeometry.deck j (g.movingZ x)) x).2).symm

end MovingFamily

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem concrete_deck_cross_limit (j : ℤ) :
    Tendsto (fun x : ℝ => ((g.generator.distance x:ℂ)^3)*
      g.crossAt c j (thresholdChart (1/g.generator.distance x)) x)
       atTop (𝓝 (-(4/3:ℂ)*inverseFourth k n c*(j:ℂ)*(2*Real.pi*I))) := by
  let m := Classical.choice (movingFamily_exists g c j)
  let m₀ := Classical.choice (movingFamily_exists g c 0)
  exact m.actual_deck_cross_limit m₀

/-- For the actual Eulerian potential with a nonzero inverse-fourth
coefficient, the projective continued resolvent has no nontrivial
integer deck period. No matching or sheetwise asymptotic hypotheses. -/
theorem actual_deck_period_subgroup (hc : c ≠ 1/2) :
    g.deckPeriodSubgroup c = ⊥ :=
  g.period_subgroup_of_far_cross c (fun j _ => g.concrete_deck_cross_limit c j) hc

theorem actual_deck_nonperiod (hc : c ≠ 1/2) {j : ℤ} (hj : j ≠ 0) :
    ¬ g.deckPeriod c j := by
  intro h
  have hm : j ∈ g.deckPeriodSubgroup c := h
  rw [g.actual_deck_period_subgroup c hc,AddSubgroup.mem_bot] at hm
  exact hj hm

end LogGeometry
end M15.Normalized.ComplexGeometry
