import M15_V590L_CentralConclusion
import Mathlib.Analysis.ODE.Gronwall

noncomputable section
set_option maxHeartbeats 800000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B : ℝ} {D : Set ℂ}
variable (d : CentralData k n c a b B D)

theorem potential_bound_complex (x : ℝ) :
    ‖Parametric.physicalPotential d.generator.scatteringProfile 1 c x‖ ≤
      d.generator.C*(1+4*‖c‖) := by
  change ‖(d.generator.v x:ℂ)-1*c*(d.generator.W x:ℂ)‖ ≤ _
  rw [one_mul]
  calc
    _ ≤ ‖(d.generator.v x:ℂ)‖+‖c*(d.generator.W x:ℂ)‖ := norm_sub_le _ _
    _ = d.generator.v x+‖c‖*d.generator.W x := by
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (d.generator.v_pos x).le,Real.norm_of_nonneg (d.generator.W_pos x).le]
    _ ≤ d.generator.C+‖c‖*(4*d.generator.C) :=
      add_le_add (d.generator.v_bound x) (mul_le_mul_of_nonneg_left (d.generator.W_bound x) (norm_nonneg _))
    _ = _ := by ring

def stateProper (q : ℂ) (x : ℝ) : ℂ × ℂ := (d.rightProper q x,d.rightMom q x)

theorem stateProper_deriv {q : ℂ} (hq : q ∈ D) (x : ℝ) :
    HasDerivAt (d.stateProper q) (d.rightMom q x,d.coeff q x*d.rightProper q x) x :=
  (d.rightProper_deriv hq x).prodMk (d.rightMom_deriv hq x)

theorem stateProper_growth {q : ℂ} (hq : q ∈ D) {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ x, ‖d.coeff q x‖ ≤ L) (x : ℝ) :
    ‖d.stateProper q x‖ ≤ ‖d.stateProper q 0‖*Real.exp (L*|x|) := by
  have hd (t : ℝ) : ‖(d.rightMom q t,d.coeff q t*d.rightProper q t)‖ ≤ L*‖d.stateProper q t‖ := by
    apply norm_prod_le_iff.mpr
    constructor
    · exact (norm_snd_le (d.stateProper q t)).trans (le_mul_of_one_le_left (norm_nonneg _) hL)
    · rw [norm_mul]
      exact mul_le_mul (hc t) (norm_fst_le (d.stateProper q t)) (norm_nonneg _) (by linarith)
  have hf (u : ℝ) (hu : 0 ≤ u) : ‖d.stateProper q u‖ ≤ ‖d.stateProper q 0‖*Real.exp (L*u) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=u) (δ:=‖d.stateProper q 0‖) (K:=L) (ε:=0)
      (fun t ht => (d.stateProper_deriv hq t).continuousAt.continuousWithinAt)
      (fun t ht => (d.stateProper_deriv hq t).hasDerivWithinAt)
      le_rfl (fun t ht => by simpa using hd t) u ⟨hu,le_rfl⟩
    simpa [gronwallBound_ε0] using h
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using hf x hx
  · have hneg (t : ℝ) := (d.stateProper_deriv hq (-t)).scomp t (hasDerivAt_neg t)
    have hder (t : ℝ) : HasDerivAt (fun u => d.stateProper q (-u))
        (-(d.rightMom q (-t),d.coeff q (-t)*d.rightProper q (-t))) t := by
      simpa [neg_smul,one_smul,Function.comp_def] using hneg t
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=-x) (δ:=‖d.stateProper q 0‖) (K:=L) (ε:=0)
      (fun t ht => (hder t).continuousAt.continuousWithinAt)
      (fun t ht => (hder t).hasDerivWithinAt)
      (by simp) (fun t ht => by simpa using hd (-t)) (-x) ⟨by linarith,le_rfl⟩
    simpa [gronwallBound_ε0,abs_of_neg (lt_of_not_ge hx)] using h

theorem uniform_growth {q : ℂ} (hq : q ∈ D) :
    ∃ r L A : ℝ, 0 < r ∧ 1 ≤ L ∧ 0 ≤ A ∧ ball q (3*r) ⊆ D ∧
      ∀ p ∈ ball q (3*r), ∀ x : ℝ,
        ‖d.rightProper p x‖ ≤ A*Real.exp (L*|x|) ∧
        ‖d.leftProper p x‖ ≤ A*Real.exp (L*|x|) := by
  have hs : AnalyticOnNhd ℂ (fun p => d.stateProper p 0) D := by
    have h := d.right_spectral (globalStrip_real d.Bpos (d.generator.U 0))
    exact h
  have hc := (hs q hq).continuousAt
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp d.band.openD q hq
  obtain ⟨δ,hδ,hcl⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let r := min ε δ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  have hrε : 3*r < ε := by dsimp [r]; linarith [min_le_left ε δ,lt_min hε hδ]
  have hrδ : 3*r < δ := by dsimp [r]; linarith [min_le_right ε δ,lt_min hε hδ]
  let L := 1+d.generator.C*(1+4*‖c‖)+(‖q‖+3*r)^2
  let A := ‖d.stateProper q 0‖+1
  have hC : 0 ≤ d.generator.C*(1+4*‖c‖) := mul_nonneg d.generator.C_pos.le (by positivity)
  have hL : 1 ≤ L := by dsimp [L]; linarith [sq_nonneg (‖q‖+3*r)]
  refine ⟨r,L,A,hr,hL,by dsimp [A]; positivity,(ball_subset_ball hrε.le).trans hball,?_⟩
  intro p hp x
  have hpD := hball (ball_subset_ball hrε.le hp)
  have hdist : ‖p-q‖ < 3*r := by simpa [mem_ball,dist_eq_norm] using hp
  have hnorm : ‖p‖ ≤ ‖q‖+3*r := by
    linarith [norm_sub_norm_le p q,hdist]
  have hstart : ‖d.stateProper p 0‖ ≤ A := by
    have hh := hcl (show dist p q < δ from (mem_ball.mp hp).trans hrδ)
    rw [dist_eq_norm] at hh
    dsimp [A]
    linarith [norm_sub_norm_le (d.stateProper p 0) (d.stateProper q 0)]
  have hb (t : ℝ) : ‖d.coeff p t‖ ≤ L := by
    unfold coeff
    calc
      _ ≤ ‖Parametric.physicalPotential d.generator.scatteringProfile 1 c t‖+‖p^2‖ := norm_sub_le _ _
      _ ≤ d.generator.C*(1+4*‖c‖)+(‖q‖+3*r)^2 := by
        rw [norm_pow]
        exact add_le_add (d.potential_bound_complex t) (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      _ ≤ L := by dsimp [L]; linarith
  have hh (t : ℝ) : ‖d.rightProper p t‖ ≤ A*Real.exp (L*|t|) :=
    (norm_fst_le (d.stateProper p t)).trans ((d.stateProper_growth hpD hL hb t).trans
      (mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le))
  exact ⟨hh x,by rw [d.leftProper_reflect,← abs_neg x]; exact hh (-x)⟩

end M15.Normalized.ComplexGeometry.CentralData
