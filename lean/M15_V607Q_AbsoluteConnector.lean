import M15_V607Q_MixedBounds

/-! Instantiate the actual connector transport with the canonical absolute
sheet profile arrays. -/
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Interval
namespace M15.Normalized.ComplexGeometry.MovingFamily
open M15.Threshold M15.CentralODE RayData
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

def absoluteProfileEndpoint (_m : MovingFamily g c j) (N L : ℕ) (x : ℝ) : ℂ :=
  absoluteSheetEndpoint g.hk g.hn c (phase_turnShift g.hk g.hn j) x N L

def absoluteProfileConnector (x : ℝ) (N L J : ℕ) (t : ℝ) : State :=
  m.connectorStateOf (m.absoluteProfileEndpoint N L) x J t

theorem absoluteProfileEndpoint_estimate (N L : ℕ) :
    ∃ E F : ℝ, 0≤E ∧ 0≤F ∧ ∀ᶠ x in atTop, ∀ hx : m.cutoff<x,
      ‖(m.ray hx).scaledRiccati (rayScale g.generator x) x-
        m.absoluteProfileEndpoint N L x‖≤
        E*(1/g.generator.distance x^2)^(N+1)+F/(Real.log (g.generator.distance x))^(L+1) := by
  obtain ⟨E,F,hE,hF,h⟩ := absoluteSheetEndpoint_accuracy g.hk g.hn c (phase_turnShift g.hk g.hn j) N L
  refine ⟨E,F,hE,hF,?_⟩
  filter_upwards [h] with x hx
  intro hcut
  exact hx (m.ray hcut) (m.ray_R_lt hcut)

theorem absoluteProfileConnector_accuracy (N L : ℕ) :
    ∃ H : ℝ, 0≤H ∧ ∀ᶠ x : ℝ in atTop, ∀ t∈uIcc (turnShift k n j) 0,
      ‖m.interactionState x t-m.absoluteProfileConnector x N L (N+2) t‖≤
        H/g.generator.distance x^2*mixedFactor (g.generator.distance x)
          (Real.log (g.generator.distance x)) N L := by
  obtain ⟨E,F,hE,hF,hEnd⟩ := m.absoluteProfileEndpoint_estimate N L
  let err : ℝ → ℝ := fun x =>
    E*(1/g.generator.distance x^2)^(N+1)+F/(Real.log (g.generator.distance x))^(L+1)
  have hlog := log_distance_tendsto g.hk n
  have hd := real_distance_atTop g.hk n
  have hErr : ∀ᶠ x in atTop, 0≤err x := by
    filter_upwards [hd.eventually (eventually_ge_atTop (1:ℝ)),
      hlog.eventually (eventually_ge_atTop (1:ℝ))] with x hx he
    have hdx : 0<g.generator.distance x := zero_lt_one.trans_le hx
    have hex : 0<Real.log (g.generator.distance x) := zero_lt_one.trans_le he
    dsimp only [err]
    positivity
  obtain ⟨K,A,hK,hA,hPic⟩ :=
    m.approximate_connector_transport (m.absoluteProfileEndpoint N L) err hErr hEnd
  let H := 2*Real.exp 4*(E+F)+2*A*K^(N+2)
  refine ⟨H,by dsimp [H]; positivity,?_⟩
  filter_upwards [hPic,hd.eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_ge_atTop (1:ℝ))] with x hx hdx hex
  intro t ht
  have hdp : 0<g.generator.distance x := zero_lt_one.trans_le hdx
  have hep : 0<Real.log (g.generator.distance x) := zero_lt_one.trans_le hex
  exact (hx (N+2) t ht).trans
    (mixed_picard_bound hdp hep hE hF hK hA (Real.exp_pos 4).le N L)

end M15.Normalized.ComplexGeometry.MovingFamily
