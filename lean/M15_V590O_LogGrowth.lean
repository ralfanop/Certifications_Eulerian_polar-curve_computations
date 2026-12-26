import M15_V590O_PrincipalSheet
import Mathlib.Analysis.ODE.Gronwall

noncomputable section
set_option maxHeartbeats 900000
open Set Complex Filter Topology Metric
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm M15.CentralODE M15.SpatialContinuation
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def rightMom (ζ : ℂ) (x : ℝ) := (g.state c ζ (g.generator.U x)).2
def coeff (ζ : ℂ) (x : ℝ) := Parametric.physicalPotential g.generator.scatteringProfile 1 c x-(Complex.exp ζ)^2

theorem rightProper_deriv (ζ : ℂ) (x : ℝ) :
    HasDerivAt (g.rightProper c ζ) (g.rightMom c ζ x) x :=
  (g.chart c ζ).data.rightProper_deriv (mem_ball_self (g.chart c ζ).rpos) x

theorem rightMom_deriv (ζ : ℂ) (x : ℝ) :
    HasDerivAt (g.rightMom c ζ) (g.coeff c ζ x*g.rightProper c ζ x) x :=
  (g.chart c ζ).data.rightMom_deriv (mem_ball_self (g.chart c ζ).rpos) x

theorem rightProper_solves (ζ : ℂ) : solvesReal (g.coeff c ζ) (g.rightProper c ζ) :=
  (g.chart c ζ).data.rightProper_solves (mem_ball_self (g.chart c ζ).rpos)

theorem leftProper_reflect (ζ : ℂ) (x : ℝ) : g.leftProper c ζ x = g.rightProper c ζ (-x) := rfl

theorem leftProper_solves (ζ : ℂ) : solvesReal (g.coeff c ζ) (g.leftProper c ζ) := by
  have h := solvesReal_reflect (g.rightProper_solves c ζ)
  have hc : (fun x => g.coeff c ζ (-x)) = g.coeff c ζ := by ext x; simp [coeff,Parametric.physicalPotential_even]
  rwa [hc] at h

theorem leftProper_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun ζ => g.leftProper c ζ x) univ :=
  g.right_entire c (-x)

theorem rightProper_analytic (x : ℝ) : AnalyticOnNhd ℂ (fun ζ => g.rightProper c ζ x) univ :=
  g.right_entire c x

theorem potential_bound_complex (x : ℝ) :
    ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c x‖ ≤
      g.generator.C*(1+4*‖c‖) := by
  change ‖(g.generator.v x:ℂ)-1*c*(g.generator.W x:ℂ)‖ ≤ _
  rw [one_mul]
  calc
    _ ≤ ‖(g.generator.v x:ℂ)‖+‖c*(g.generator.W x:ℂ)‖ := norm_sub_le _ _
    _ = g.generator.v x+‖c‖*g.generator.W x := by
      rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (g.generator.v_pos x).le,Real.norm_of_nonneg (g.generator.W_pos x).le]
    _ ≤ g.generator.C+‖c‖*(4*g.generator.C) :=
      add_le_add (g.generator.v_bound x) (mul_le_mul_of_nonneg_left (g.generator.W_bound x) (norm_nonneg _))
    _ = _ := by ring

def stateProper (ζ : ℂ) (x : ℝ) : State := (g.rightProper c ζ x,g.rightMom c ζ x)

theorem stateProper_deriv (ζ : ℂ) (x : ℝ) :
    HasDerivAt (g.stateProper c ζ) (g.rightMom c ζ x,g.coeff c ζ x*g.rightProper c ζ x) x :=
  (g.rightProper_deriv c ζ x).prodMk (g.rightMom_deriv c ζ x)

theorem stateProper_growth (q : ℂ) {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ x, ‖g.coeff c q x‖ ≤ L) (x : ℝ) :
    ‖g.stateProper c q x‖ ≤ ‖g.stateProper c q 0‖*Real.exp (L*|x|) := by
  have hd (t : ℝ) : ‖(g.rightMom c q t,g.coeff c q t*g.rightProper c q t)‖ ≤ L*‖g.stateProper c q t‖ := by
    apply norm_prod_le_iff.mpr
    constructor
    · exact (norm_snd_le (g.stateProper c q t)).trans (le_mul_of_one_le_left (norm_nonneg _) hL)
    · rw [norm_mul]
      exact mul_le_mul (hc t) (norm_fst_le (g.stateProper c q t)) (norm_nonneg _) (by linarith)
  have hf (u : ℝ) (hu : 0 ≤ u) : ‖g.stateProper c q u‖ ≤ ‖g.stateProper c q 0‖*Real.exp (L*u) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=u) (δ:=‖g.stateProper c q 0‖) (K:=L) (ε:=0)
      (fun t ht => (g.stateProper_deriv c q t).continuousAt.continuousWithinAt)
      (fun t ht => (g.stateProper_deriv c q t).hasDerivWithinAt)
      le_rfl (fun t ht => by simpa using hd t) u ⟨hu,le_rfl⟩
    simpa [gronwallBound_ε0] using h
  by_cases hx : 0 ≤ x
  · simpa [abs_of_nonneg hx] using hf x hx
  · have hneg (t : ℝ) := (g.stateProper_deriv c q (-t)).scomp t (hasDerivAt_neg t)
    have hder (t : ℝ) : HasDerivAt (fun u => g.stateProper c q (-u))
        (-(g.rightMom c q (-t),g.coeff c q (-t)*g.rightProper c q (-t))) t := by
      simpa [neg_smul,one_smul,Function.comp_def] using hneg t
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=-x) (δ:=‖g.stateProper c q 0‖) (K:=L) (ε:=0)
      (fun t ht => (hder t).continuousAt.continuousWithinAt)
      (fun t ht => (hder t).hasDerivWithinAt)
      (by simp) (fun t ht => by simpa using hd (-t)) (-x) ⟨by linarith,le_rfl⟩
    simpa [gronwallBound_ε0,abs_of_neg (lt_of_not_ge hx)] using h

theorem stateProper_spectral (x : ℝ) : AnalyticOnNhd ℂ (fun ζ => g.stateProper c ζ x) univ := by
  have h := g.state_analytic c (globalStrip_real g.Bpos (g.generator.U x))
  exact fun ζ hζ => (analytic_fst (h ζ hζ)).prod (analytic_snd (h ζ hζ))

def growthExponent (M : ℝ) := 1+g.generator.C*(1+4*‖c‖)+(Real.exp M)^2

theorem growthExponent_ge (M : ℝ) : 1 ≤ g.growthExponent c M := by
  unfold growthExponent
  have hC := g.generator.C_pos
  nlinarith [mul_nonneg hC.le (show 0 ≤ 1+4*‖c‖ by positivity),sq_nonneg (Real.exp M)]

theorem uniform_log_growth (M : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ζ ∈ ball (0:ℂ) M, ∀ x : ℝ,
      ‖g.rightProper c ζ x‖ ≤ A*Real.exp (g.growthExponent c M*|x|) ∧
      ‖g.leftProper c ζ x‖ ≤ A*Real.exp (g.growthExponent c M*|x|) := by
  have hc := (g.stateProper_spectral c 0).continuousOn
  have hcont : Continuous (fun ζ => g.stateProper c ζ 0) := continuous_iff_continuousOn_univ.mpr hc
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0:ℂ) M).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max A 0,le_max_right _ _,fun ζ hζ x => ?_⟩
  have hb (t : ℝ) : ‖g.coeff c ζ t‖ ≤ g.growthExponent c M := by
    have hζ' : ‖ζ‖ ≤ M := by simpa [dist_eq_norm] using (mem_ball.mp hζ).le
    have hr : ζ.re ≤ M := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hζ')
    have hpow : ‖Complex.exp ζ‖^2 ≤ (Real.exp M)^2 := by
      rw [Complex.norm_exp]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr hr) 2
    unfold coeff growthExponent
    calc
      _ ≤ ‖Parametric.physicalPotential g.generator.scatteringProfile 1 c t‖+‖(Complex.exp ζ)^2‖ := norm_sub_le _ _
      _ ≤ g.generator.C*(1+4*‖c‖)+(Real.exp M)^2 := by rw [norm_pow]; exact add_le_add (g.potential_bound_complex c t) hpow
      _ ≤ _ := by linarith
  have hstart : ‖g.stateProper c ζ 0‖ ≤ max A 0 :=
    (hA ζ (ball_subset_closedBall hζ)).trans (le_max_left _ _)
  have h (t : ℝ) : ‖g.rightProper c ζ t‖ ≤ max A 0*Real.exp (g.growthExponent c M*|t|) :=
    (norm_fst_le (g.stateProper c ζ t)).trans ((g.stateProper_growth c ζ (g.growthExponent_ge c M) hb t).trans
      (mul_le_mul_of_nonneg_right hstart (Real.exp_pos _).le))
  exact ⟨h x,by rw [g.leftProper_reflect,← abs_neg x]; exact h (-x)⟩

end M15.Normalized.ComplexGeometry.LogGeometry
