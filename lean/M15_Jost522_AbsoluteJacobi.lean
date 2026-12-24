import M15_Jost522_TraceDerivative
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The local trace-log definition of the absolute determinant on a genuinely
norm-small nuclear pencil. Jacobi variation is a theorem, not a hypothesis. -/
noncomputable section
set_option linter.unusedSectionVars false
open Filter Topology Metric Set
open scoped InnerProductSpace
namespace M15.Fredholm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
variable {ι : Type*} (e : HilbertBasis ι ℂ E)
local notation "Op" => E →L[ℂ] E

def absoluteLogTerm (A : Op) (n : ℕ) : ℂ := -tr e (A^(n+1))/((n+1:ℕ):ℂ)
def absoluteLog (A : Op) : ℂ := ∑' n, absoluteLogTerm e A n
def absoluteDet (A : Op) : ℂ := Complex.exp (absoluteLog e A)

theorem absoluteDet_ne_zero (A : Op) : absoluteDet e A ≠ 0 := Complex.exp_ne_zero _

theorem absoluteLog_summable {A : Op} (hA : Nuclear A) (hn : ‖A‖ < 1) :
    Summable (fun n => ‖absoluteLogTerm e A n‖) := by
  obtain ⟨C,hC,hb⟩ := hA.bound e
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((summable_geometric_of_lt_one (norm_nonneg _) hn).mul_left C)
  intro n
  rw [absoluteLogTerm,norm_div,norm_neg,Complex.norm_natCast,Nat.cast_succ]
  exact (div_le_self (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n) : 1 ≤ (n:ℝ)+1)).trans (hb n)

theorem absoluteLogTerm_deriv (G M0 M1 : Op) (hG : Nuclear G) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => absoluteLogTerm e (affineA G M0 M1 w) n)
      (-tr e (affineA G M0 M1 z^n*(G*M1))) z := by
  have hd := (trace_affine_power_deriv e G M0 M1 hG n z).neg.div_const ((n+1:ℕ):ℂ)
  convert hd using 1
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hn' : (n:ℂ)+1 ≠ 0 := by simpa only [Nat.cast_succ] using hn
  field_simp [hn']
  ring

theorem affineA_cont (G M0 M1 : Op) : Continuous (affineA G M0 M1) :=
  continuous_iff_continuousAt.mpr fun z => (affineA_deriv G M0 M1 z).continuousAt

theorem affineA_zero (G M0 M1 : Op) : affineA G M0 M1 0 = G*M0 := by simp [affineA,affineM]

theorem affine_small_ball (G M0 M1 : Op) (hsmall : ‖G*M0‖ < 1) :
    ∃ r ρ : ℝ, 0 < r ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ z ∈ ball (0:ℂ) r, ‖affineA G M0 M1 z‖ ≤ ρ := by
  let ρ := (‖G*M0‖+1)/2
  have hρ : ‖G*M0‖ < ρ := by unfold ρ; linarith
  have hρ' : ρ < 1 := by unfold ρ; linarith
  have hc := (affineA_cont G M0 M1).norm
  have he : {z : ℂ | ‖affineA G M0 M1 z‖ < ρ} ∈ 𝓝 0 :=
    hc.continuousAt (x := 0) (gt_mem_nhds (by simpa only [affineA_zero] using hρ))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp he
  exact ⟨r,ρ,hr,(norm_nonneg _).trans hρ.le,hρ',fun z hz => (hs hz).le⟩

theorem absolute_neumann_trace (A H : Op) (hH : Nuclear H) (hn : ‖A‖ < 1) :
    (∑' n : ℕ, tr e (A^n*H)) = tr e (Ring.inverse (1-A)*H) := by
  obtain ⟨L,hL⟩ := trace_pairing e hH
  have hs : HasSum (fun n : ℕ => A^n) (Ring.inverse (1-A)) := by
    rw [(summable_geometric_of_norm_lt_one hn).hasSum_iff]
    exact (NormedRing.inverse_one_sub _ hn).symm
  have ht := hs.mapL L
  simp_rw [hL] at ht
  exact ht.tsum_eq

theorem absoluteLog_jacobi (G M0 M1 : Op) (hG : Nuclear G) (hsmall : ‖G*M0‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball (0:ℂ) r,
      ‖affineA G M0 M1 z‖ < 1 ∧
      HasDerivAt (fun w => absoluteLog e (affineA G M0 M1 w))
        (-tr e (Ring.inverse (1-affineA G M0 M1 z)*(G*M1))) z := by
  obtain ⟨r,ρ,hr,hρ,hρ',hb⟩ := affine_small_ball G M0 M1 hsmall
  obtain ⟨L,hL⟩ := trace_pairing e (hG.right M1)
  let T := affineA G M0 M1
  let H := G*M1
  have hmaj (n : ℕ) (z : ℂ) (hz : z ∈ ball 0 r) :
      ‖-tr e (T z^n*H)‖ ≤ ‖L‖*ρ^n := by
    rw [norm_neg,← hL]
    calc
      ‖L (T z^n)‖ ≤ ‖L‖*‖T z^n‖ := L.le_opNorm _
      _ ≤ ‖L‖*‖T z‖^n := mul_le_mul_of_nonneg_left (norm_pow_le _ _) (norm_nonneg L)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb z hz) n) (norm_nonneg L)
  have hsum : Summable (fun n => absoluteLogTerm e (T 0) n) := by
    have h0 : ‖T 0‖ < 1 := by simpa only [T,affineA_zero] using hsmall
    exact (absoluteLog_summable e (hG.right (affineM M0 M1 0)) h0).of_norm
  refine ⟨r,hr,fun z hz => ⟨(hb z hz).trans_lt hρ',?_⟩⟩
  have hd := hasDerivAt_tsum_of_isPreconnected
    ((summable_geometric_of_lt_one hρ hρ').mul_left ‖L‖)
    isOpen_ball (convex_ball (0:ℂ) r).isPreconnected
    (fun n w _ => absoluteLogTerm_deriv e G M0 M1 hG n w) hmaj
    (mem_ball_self hr) hsum hz
  change HasDerivAt (fun w => absoluteLog e (T w)) (∑' n, -tr e (T z^n*H)) z at hd
  rw [tsum_neg,absolute_neumann_trace e _ H (hG.right M1) ((hb z hz).trans_lt hρ')] at hd
  exact hd

theorem absoluteDet_jacobi (G M0 M1 : Op) (hG : Nuclear G) (hsmall : ‖G*M0‖ < 1) :
    AnalyticAt ℂ (fun z => absoluteDet e (affineA G M0 M1 z)) 0 ∧
    (∀ᶠ z : ℂ in 𝓝 0,
      HasDerivAt (fun w => absoluteDet e (affineA G M0 M1 w))
        (-absoluteDet e (affineA G M0 M1 z) *
          tr e (Ring.inverse (1-affineA G M0 M1 z)*(G*M1))) z) := by
  obtain ⟨r,hr,h⟩ := absoluteLog_jacobi e G M0 M1 hG hsmall
  have ha : AnalyticAt ℂ (fun z => absoluteLog e (affineA G M0 M1 z)) 0 := by
    apply DifferentiableOn.analyticAt _ (Metric.ball_mem_nhds _ hr)
    exact fun z hz => (h z hz).2.differentiableAt.differentiableWithinAt
  refine ⟨ha.cexp',?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℂ) hr] with z hz
  convert (h z hz).2.cexp using 1
  unfold absoluteDet
  ring

end M15.Fredholm
