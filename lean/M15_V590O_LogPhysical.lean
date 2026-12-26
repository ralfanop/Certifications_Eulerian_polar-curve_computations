import M15_V590O_FarWronskian
import M15_V590O_LogCover

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

namespace FarChart
variable {k : ℝ} {n : ℕ} {c : ℂ} {B : ℝ} {D : Set ℂ} (d : FarChart k n c B D)

def zeroCentral (ha : d.a < 0) (hb : 0 < d.b) : CentralData k n c d.a d.b B D :=
  ⟨d.band,d.Bpos,d.reg,0,ha,hb,by simpa using d.Bpos⟩

theorem agrees_zeroCentral (ha : d.a < 0) (hb : 0 < d.b) {q z : ℂ}
    (hq : q ∈ D) (hz : z ∈ globalStrip B) :
    d.rightState q z = (d.zeroCentral ha hb).right q z := by
  let e := d.zeroCentral ha hb
  have hs : d.realSeed ∈ d.band.spatial := by
    change d.band.R < d.realSeed.re ∧ d.a < d.realSeed.im ∧ d.realSeed.im < d.b
    simp [realSeed,ha,hb]
  have hseed : e.seed = d.realSeed := by simp [e,zeroCentral,CentralData.seed,realSeed,shifted]
  have h0 : d.rightState q d.realSeed = e.right q d.realSeed := by
    rw [d.rightState_far hq ⟨d.realSeed_central,d.realSeed_far⟩,d.farState_match hq hs,
      ← hseed,e.right_seed hq]
    rfl
  exact initial_unique (globalStrip_convex B) d.realSeed_central hz
    (d.central.A_continuous hq) (fun w hw => d.rightState_deriv hq hw)
    (fun w hw => e.right_deriv hq hw) h0

theorem W_agrees_zeroCentral (ha : d.a < 0) (hb : 0 < d.b) {q : ℂ} (hq : q ∈ D) :
    d.W q = (d.zeroCentral ha hb).W q := by
  unfold W globalW left CentralData.W CentralData.globalW CentralData.left
  simp only [neg_zero]
  rw [d.agrees_zeroCentral ha hb hq (by simpa using globalStrip_real d.Bpos 0)]

end FarChart

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def generator := scaledGenerator k g.hk.le n
def rightProper (ζ : ℂ) (x : ℝ) := (g.state c ζ (g.generator.U x)).1
def leftProper (ζ : ℂ) (x : ℝ) := g.rightProper c ζ (-x)
def W (ζ : ℂ) : ℂ := 2*(g.state c ζ 0).1*(g.state c ζ 0).2

theorem W_chart (ζ : ℂ) : g.W c ζ = (g.chart c ζ).data.W (Complex.exp ζ) := by
  unfold W state FarChart.W FarChart.globalW FarChart.left
  simp only [neg_zero]
  ring

theorem W_entire : AnalyticOnNhd ℂ (g.W c) univ := by
  have h := g.state_analytic c (show (0:ℂ) ∈ globalStrip B by simpa using globalStrip_real g.Bpos 0)
  exact (analyticOnNhd_const.mul (fun ζ hζ => analytic_fst (h ζ hζ))).mul (fun ζ hζ => analytic_snd (h ζ hζ))

theorem right_entire (x : ℝ) : AnalyticOnNhd ℂ (fun ζ => g.rightProper c ζ x) univ :=
  fun ζ hζ => analytic_fst (g.state_analytic c (globalStrip_real g.Bpos _) ζ hζ)

def numerator (x y : ℝ) (ζ : ℂ) := -(g.leftProper c ζ (min x y)*g.rightProper c ζ (max x y))
def green (x y : ℝ) (ζ : ℂ) := g.numerator c x y ζ/g.W c ζ

theorem numerator_entire (x y : ℝ) : AnalyticOnNhd ℂ (g.numerator c x y) univ :=
  ((g.right_entire c (-min x y)).mul (g.right_entire c (max x y))).neg

theorem green_log_meromorphic (x y : ℝ) : MeromorphicOn (g.green c x y) univ :=
  (g.numerator_entire c x y).meromorphicOn.div (g.W_entire c).meromorphicOn

theorem physical_axis {ζ : ℂ} (hζ : ζ.im=Real.pi/2) :
    g.W c ζ = frequencyWronskian g.generator.scatteringProfile 1 c (Complex.exp ζ) ∧
    ∀ x : ℝ, g.rightProper c ζ x = rightJost (openWave (Complex.exp ζ)
      (by rw [upperHalf,mem_setOf_eq,Complex.exp_im,hζ,Real.sin_pi_div_two,mul_one]; exact Real.exp_pos _))
        g.generator.scatteringProfile 1 c x := by
  let d := (g.chart c ζ).data
  have hy : logShift k n ζ = 0 := by simp [logShift,hζ]
  have hs : d.y=0 := ((g.chart c ζ).shift_eq).trans hy
  have ha : d.a < 0 := by rw [← hs]; exact d.ya
  have hb : 0 < d.b := by rw [← hs]; exact d.yb
  let e := d.zeroCentral ha hb
  have hq : Complex.exp ζ ∈ upperHalf := by
    change 0 < (Complex.exp ζ).im
    rw [Complex.exp_im,hζ,Real.sin_pi_div_two,mul_one]
    exact Real.exp_pos _
  have hqD : Complex.exp ζ ∈ ball (Complex.exp ζ) (g.chart c ζ).r := mem_ball_self (g.chart c ζ).rpos
  let T := bridgeUpper k n
  have hT : 0 < T := (bridge_bounds g.hk g.hn).1.trans (bridge_bounds g.hk g.hn).2
  have hp (v : ℝ) (hv : v ∈ Icc 0 T) : 0 < (Complex.exp ζ*phase k n v).im := by
    have H := bridge_phase_bounds g.hk g.hn hv
    apply phase_positive_quadrant hq _ H.1 H.2
    rw [Complex.exp_re,hζ,Real.cos_pi_div_two,mul_zero]
  have hw := e.W_physical (w:=openWave (Complex.exp ζ) hq) hqD le_rfl hT hT hp
  constructor
  · rw [g.W_chart c ζ,d.W_agrees_zeroCentral ha hb hqD]
    change e.W (Complex.exp ζ) = _
    rw [show e.W (Complex.exp ζ) = 2*I*(Complex.exp ζ)*determinant (openWave (Complex.exp ζ) hq) e.generator.scatteringProfile 1 c from hw,frequencyWronskian_agrees _ _ _ _ hq 0,wronskian_identity]
    rfl
  · intro x
    unfold rightProper state
    rw [d.agrees_zeroCentral ha hb hqD (globalStrip_real g.Bpos _)]
    exact congrFun (e.rightProper_matches (w:=openWave (Complex.exp ζ) hq) hqD le_rfl hT hT hp) x

end LogGeometry
end M15.Normalized.ComplexGeometry
