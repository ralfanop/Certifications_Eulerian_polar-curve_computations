import M15_V590P_ProjectiveThresholdAudit

noncomputable section
set_option maxHeartbeats 950000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm M15.CentralODE M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem basisState_eq (v : State) (e : ℂ) (x : ℝ) :
    g.basisState c v e x = (g.basis c v e x,g.basisMom c v e x) := by
  rfl

theorem basisState_deriv (v : State) (e : ℂ) (x : ℝ) :
    HasDerivAt (g.basisState c v e)
      (g.basisMom c v e x,g.energyCoeff c e x*g.basis c v e x) x := by
  exact (g.basis_deriv c v e x).prodMk (g.basisMom_deriv c v e x)

theorem basisState_growth (v : State) (e : ℂ) {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ x, ‖g.energyCoeff c e x‖ ≤ L) (x : ℝ) :
    ‖g.basisState c v e x‖ ≤ ‖v‖*Real.exp (L*|x|) := by
  have hd (t : ℝ) : ‖(g.basisMom c v e t,g.energyCoeff c e t*g.basis c v e t)‖ ≤ L*‖g.basisState c v e t‖ := by
    apply norm_prod_le_iff.mpr
    constructor
    · exact (norm_snd_le (g.basisState c v e t)).trans (le_mul_of_one_le_left (norm_nonneg _) hL)
    · rw [norm_mul]
      exact mul_le_mul (hc t) (norm_fst_le (g.basisState c v e t)) (norm_nonneg _) (by linarith)
  have hf (u : ℝ) (hu : 0 ≤ u) : ‖g.basisState c v e u‖ ≤ ‖v‖*Real.exp (L*u) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=u) (δ:=‖v‖) (K:=L) (ε:=0)
      (fun t ht => (g.basisState_deriv c v e t).continuousAt.continuousWithinAt)
      (fun t ht => (g.basisState_deriv c v e t).hasDerivWithinAt)
      (by rw [g.basisState_zero]) (fun t ht => by simpa using hd t) u ⟨hu,le_rfl⟩
    simpa [gronwallBound_ε0] using h
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using hf x hx
  · have hneg (t : ℝ) := (g.basisState_deriv c v e (-t)).scomp t (hasDerivAt_neg t)
    have hder (t : ℝ) : HasDerivAt (fun u => g.basisState c v e (-u))
        (-(g.basisMom c v e (-t),g.energyCoeff c e (-t)*g.basis c v e (-t))) t := by
      simpa [neg_smul,one_smul,Function.comp_def] using hneg t
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=-x) (δ:=‖v‖) (K:=L) (ε:=0)
      (fun t ht => (hder t).continuousAt.continuousWithinAt)
      (fun t ht => (hder t).hasDerivWithinAt)
      (by simp [g.basisState_zero]) (fun t ht => by simpa using hd (-t)) (-x) ⟨by linarith,le_rfl⟩
    simpa [gronwallBound_ε0,abs_of_neg (lt_of_not_ge hx)] using h

def coreExponent (R : ℝ) := 1+g.generator.C*(1+4*‖c‖)+max R 0

theorem coreExponent_ge (R : ℝ) : 1 ≤ g.coreExponent c R := by
  unfold coreExponent
  have hC := g.generator.C_pos
  nlinarith [mul_nonneg hC.le (show 0 ≤ 1+4*‖c‖ by positivity),le_max_right R 0]

theorem energyCoeff_uniform (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (x : ℝ) :
    ‖g.energyCoeff c e x‖ ≤ g.coreExponent c R := by
  have hr : ‖e‖ ≤ R := by simpa [dist_eq_norm] using (mem_ball.mp he).le
  unfold energyCoeff coreExponent
  exact (norm_sub_le _ _).trans (by linarith [g.potential_bound_complex c x,le_max_left R 0])

theorem basis_uniform (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (v : State) (x : ℝ) :
    ‖g.basis c v e x‖ ≤ ‖v‖*Real.exp (g.coreExponent c R*|x|) :=
  (norm_fst_le (g.basisState c v e x)).trans
    (g.basisState_growth c v e (g.coreExponent_ge c R) (g.energyCoeff_uniform c R he) x)

theorem evenBasis_uniform (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (x : ℝ) :
    ‖g.evenBasis c e x‖ ≤ Real.exp (g.coreExponent c R*|x|) := by
  simpa [evenBasis,Prod.norm_def] using g.basis_uniform c R he ((1:ℂ),0) x

theorem oddBasis_uniform (R : ℝ) {e : ℂ} (he : e ∈ ball 0 R) (x : ℝ) :
    ‖g.oddBasis c e x‖ ≤ Real.exp (g.coreExponent c R*|x|) := by
  simpa [oddBasis,Prod.norm_def] using g.basis_uniform c R he ((0:ℂ),1) x

end M15.Normalized.ComplexGeometry.LogGeometry
