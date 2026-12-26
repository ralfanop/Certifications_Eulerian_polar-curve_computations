import M15_V590Q_ProjectiveOperator

noncomputable section
set_option maxHeartbeats 1000000
open Set Filter Topology Complex Metric
namespace M15.Normalized.ComplexGeometry

theorem ellis_H (z : ℂ) : H (1/2) 1 z = Complex.cosh z := by
  by_cases hz : z=0
  · simp [hz,H]
  · have hhalf : ((1/2:ℝ):ℂ)*z ≠ 0 := mul_ne_zero (by norm_num) hz
    rw [H,pow_one,sinhc_formula hhalf]
    have he : z*(Complex.sinh (((1/2:ℝ):ℂ)*z)/(((1/2:ℝ):ℂ)*z)) =
        2*Complex.sinh (z/2) := by
      push_cast
      rw [show (1/2:ℂ)*z=z/2 by ring]
      field_simp [hz]; ring
    rw [he]
    -- Use the double-angle identity without changing the argument on the left.
    have h := Complex.cosh_two_mul (z/2)
    have h' := Complex.cosh_sq_sub_sinh_sq (z/2)
    rw [show 2*(z/2)=z by ring] at h
    linear_combination -h-h'

theorem ellis_H1 (z : ℂ) : H1 (1/2) 1 z=Complex.sinh z := by
  rw [H1,funext ellis_H,Complex.deriv_cosh]

theorem ellis_H2 (z : ℂ) : H2 (1/2) 1 z=Complex.cosh z := by
  rw [H2,funext ellis_H1,Complex.deriv_sinh]

theorem ellis_S (z : ℂ) : S (1/2) 1 z=Complex.cosh z^2 := by
  rw [S,ellis_H1]
  linear_combination -(Complex.cosh_sq_sub_sinh_sq z)

theorem ellis_V_eq_K (z : ℂ) : V (1/2) 1 z=K (1/2) 1 z := by
  rw [V,K,ellis_H,ellis_H2,ellis_S]
  by_cases hz : Complex.cosh z=0
  · simp [hz]
  · field_simp [hz]; ring

theorem ellis_P_half (z : ℂ) : P (1/2) 1 (1/2) z=0 := by
  rw [P,W,ellis_V_eq_K]
  ring

namespace LogGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.SpatialContinuation
variable {B : ℝ} (g : LogGeometry (1/2) 1 B)

theorem ellis_physical_zero (x : ℝ) :
    Parametric.physicalPotential g.generator.scatteringProfile 1 (1/2) x = 0 := by
  rw [← g.generator.distance_U x,← g.basis_potential_real]
  exact ellis_P_half _

theorem ellis_solution_one (w : UpperWave) (x : ℝ) :
    solution w g.generator.scatteringProfile 1 (1/2) x=1 := by
  rw [solution_equation]
  simp only [g.ellis_physical_zero,mul_zero,zero_mul,MeasureTheory.integral_zero,add_zero]

theorem ellis_principal_free {ζ : ℂ} (hz : ζ ∈ principalUpper) (x : ℝ) :
    g.rightProper (1/2) ζ x=Complex.exp (I*Complex.exp ζ*(x:ℂ)) := by
  rw [(g.principal_physical (1/2) hz).2 x,rightJost,g.ellis_solution_one]
  simp only [mul_one,expPhase,openWave]

theorem principalUpper_open : IsOpen principalUpper :=
  (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem ellis_free_entire (x : ℝ) :
    ∀ ζ : ℂ, g.rightProper (1/2) ζ x=Complex.exp (I*Complex.exp ζ*(x:ℂ)) := by
  have h : AnalyticOnNhd ℂ (fun ζ => Complex.exp (I*Complex.exp ζ*(x:ℂ))) univ :=
    fun ζ _ => ((analyticAt_const.mul analyticAt_cexp).mul analyticAt_const).cexp
  let z := M15.Threshold.thresholdChart 1
  have hz : z ∈ principalUpper := by
    change 0 < z.im ∧ z.im < Real.pi
    rw [M15.Threshold.thresholdChart_im]
    constructor <;> linarith [Real.pi_pos]
  have he : ∀ᶠ ζ in 𝓝 z, g.rightProper (1/2) ζ x=Complex.exp (I*Complex.exp ζ*(x:ℂ)) :=
    by filter_upwards [principalUpper_open.mem_nhds hz] with ζ hζ; exact g.ellis_principal_free hζ x
  have hi := (g.right_entire (1/2) x).eqOn_of_preconnected_of_eventuallyEq h isPreconnected_univ (mem_univ z) he
  exact fun ζ => hi (mem_univ ζ)

theorem ellis_centerA (ζ : ℂ) : g.centerA (1/2) ζ=1 := by
  rw [centerA,g.ellis_free_entire]; simp

theorem ellis_centerB (ζ : ℂ) : g.centerB (1/2) ζ=I*Complex.exp ζ := by
  rw [centerB,← (g.rightProper_deriv (1/2) ζ 0).deriv,funext (fun x => g.ellis_free_entire x ζ)]
  change deriv (expPhase (I*Complex.exp ζ)) 0 = _
  simp [(expPhase_deriv _ _).deriv,expPhase]

theorem ellis_W (ζ : ℂ) : g.W (1/2) ζ=2*I*Complex.exp ζ := by
  rw [g.W_center,g.ellis_centerA,g.ellis_centerB]
  ring

theorem ellis_W_ne (ζ : ℂ) : g.W (1/2) ζ≠0 := by
  rw [g.ellis_W]
  exact mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (Complex.exp_ne_zero _)

theorem ellis_deckCross (j : ℤ) (ζ : ℂ) : g.deckCross (1/2) j ζ=0 := by
  simp only [deckCross,g.ellis_centerA,g.ellis_centerB,deck_exp,one_mul,sub_self]

theorem ellis_deckPeriod (j : ℤ) : g.deckPeriod (1/2) j :=
  fun ζ => g.ellis_deckCross j ζ

theorem ellis_deck_subgroup :
    g.deckPeriodSubgroup (1/2) = ⊤ := by
  apply top_unique
  intro j _
  exact g.ellis_deckPeriod j

theorem ellis_green_exp (ζ : ℂ) (x y : ℝ) :
    g.green (1/2) x y ζ = -(Complex.exp (I*Complex.exp ζ*(|x-y|:ℝ)))/(2*I*Complex.exp ζ) := by
  rw [green,numerator,leftProper,g.ellis_free_entire,g.ellis_free_entire,g.ellis_W,← Complex.exp_add]
  congr 2
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
    push_cast; ring
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    push_cast; ring

theorem ellis_green_deck (j : ℤ) (ζ : ℂ) (x y : ℝ) :
    g.green (1/2) x y (deck j ζ)=g.green (1/2) x y ζ := by
  simp only [g.ellis_green_exp,deck_exp]

end LogGeometry
end M15.Normalized.ComplexGeometry
