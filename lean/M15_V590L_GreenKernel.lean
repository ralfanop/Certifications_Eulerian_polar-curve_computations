import M15_V590L_CentralDisk
import Mathlib.Analysis.Meromorphic.Basic

noncomputable section
set_option maxHeartbeats 1000000
open Set Complex Filter Topology
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.CentralODE M15.SpatialContinuation
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem rightProper_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun q => d.rightProper q x) D :=
  fun q hq => analytic_fst (d.right_spectral (globalStrip_real d.Bpos (d.generator.U x)) q hq)

theorem leftProper_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun q => d.leftProper q x) D :=
  fun q hq => analytic_fst (d.left_spectral (globalStrip_real d.Bpos (d.generator.U x)) q hq)

def numerator (x y : ℝ) (q : ℂ) : ℂ :=
  -(d.leftProper q (min x y)*d.rightProper q (max x y))

def green (x y : ℝ) (q : ℂ) : ℂ := d.numerator x y q / d.W q

theorem numerator_analytic (x y : ℝ) : AnalyticOnNhd ℂ (d.numerator x y) D :=
  ((d.leftProper_analytic (min x y)).mul (d.rightProper_analytic (max x y))).neg

theorem green_meromorphic (x y : ℝ) : MeromorphicOn (d.green x y) D :=
  (d.numerator_analytic x y).meromorphicOn.div d.W_analytic.meromorphicOn

theorem green_regular (x y : ℝ) {q : ℂ} (hq : q ∈ D) (hn : d.W q ≠ 0) :
    AnalyticAt ℂ (d.green x y) q :=
  (d.numerator_analytic x y q hq).div (d.W_analytic q hq) hn

theorem green_symm (x y : ℝ) (q : ℂ) : d.green x y q = d.green y x q := by
  simp [green,numerator,min_comm,max_comm]

theorem green_left {x y : ℝ} (h : x ≤ y) (q : ℂ) :
    d.green x y q = -(d.leftProper q x*d.rightProper q y)/d.W q := by
  simp [green,numerator,min_eq_left h,max_eq_right h]

theorem green_right {x y : ℝ} (h : y ≤ x) (q : ℂ) :
    d.green x y q = -(d.leftProper q y*d.rightProper q x)/d.W q := by
  simp [green,numerator,min_eq_right h,max_eq_left h]

theorem green_continuous {q : ℂ} (hq : q ∈ D) (y : ℝ) :
    Continuous (fun x => d.green x y q) := by
  unfold green numerator
  have hl : Continuous (d.leftProper q) := (d.leftProper_solves hq).1.continuous
  exact (((hl.comp (continuous_id.min continuous_const)).mul
    ((d.rightProper_solves hq).1.continuous.comp (continuous_id.max continuous_const))).neg).div_const _

theorem green_jump {q : ℂ} (hq : q ∈ D) (hn : d.W q ≠ 0) (y : ℝ) :
    -(d.leftProper q y*d.rightMom q y)/d.W q -
      (-(d.leftMom q y*d.rightProper q y)/d.W q) = -1 := by
  have hW := d.W_proper hq y
  rw [realWronskian,(d.leftProper_deriv hq y).deriv,(d.rightProper_deriv hq y).deriv] at hW
  rw [← sub_div]
  apply (div_eq_iff hn).mpr
  linear_combination -hW

theorem green_left_solves {q : ℂ} (hq : q ∈ D) (y : ℝ) :
    solvesReal (d.coeff q) (fun x => -(d.leftProper q x*d.rightProper q y)/d.W q) := by
  have h := solvesReal_smul (d.leftProper_solves hq) (-d.rightProper q y/d.W q)
  convert h using 1
  funext x
  ring

theorem green_right_solves {q : ℂ} (hq : q ∈ D) (y : ℝ) :
    solvesReal (d.coeff q) (fun x => -(d.leftProper q y*d.rightProper q x)/d.W q) := by
  have h := solvesReal_smul (d.rightProper_solves hq) (-d.leftProper q y/d.W q)
  convert h using 1
  funext x
  ring

theorem green_physical {w : UpperWave} (hw : w.q ∈ D)
    (hy0 : 0 ≤ d.y) {T : ℝ} (hT : 0 < T) (hyT : d.y < T)
    (hp : ∀ v ∈ Icc 0 T, 0 < (w.q*phase k n v).im) (x y : ℝ) :
    d.green x y w.q =
      -(leftJost w d.generator.scatteringProfile 1 c (min x y)*
        rightJost w d.generator.scatteringProfile 1 c (max x y)) /
        (2*I*w.q*determinant w d.generator.scatteringProfile 1 c) := by
  rw [green,numerator,d.leftProper_matches hw hy0 hT hyT hp,
    d.rightProper_matches hw hy0 hT hyT hp,d.W_physical hw hy0 hT hyT hp]

theorem green_mode_pole {q : ℂ} (hq : q ∈ D) (hn : ¬ ∀ᶠ w in 𝓝 q, d.W w = 0)
    (hm : commonOutgoingMode (d.leftProper q) (d.rightProper q)) :
    ∃ x : ℝ, ∃ m : ℕ, localPole (d.green x x) q m := by
  have hW := (d.W_mode_iff hq).mpr hm
  obtain ⟨m,hp⟩ := analytic_inverse_pole (d.W_analytic q hq) hn hW
  obtain ⟨x,hx⟩ := common_mode_nonzero_product (d.leftProper_ne hq) (d.rightProper_ne hq) hm
  have hN : d.numerator x x q ≠ 0 := by simpa [numerator] using hx
  exact ⟨x,m,pole_nonzero_factor hp (d.numerator_analytic x x q hq) hN⟩

theorem green_pole_mode {q : ℂ} (hq : q ∈ D) {x y : ℝ} {m : ℕ}
    (hp : localPole (d.green x y) q m) :
    commonOutgoingMode (d.leftProper q) (d.rightProper q) := by
  apply (d.W_mode_iff hq).mp
  by_contra hn
  exact localPole_not_analytic hp (d.green_regular x y hq hn)

end M15.Normalized.ComplexGeometry.CentralData
