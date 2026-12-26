import M15_V590N_ThresholdSections

noncomputable section
set_option maxHeartbeats 950000
open Set Filter Topology Complex MeasureTheory
namespace M15.Threshold
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave
open M15.Jost522.Fredholm.Parametric (physicalPotential physicalPotential_cont couplingWeight couplingWeight_density couplingWeight_norm)

theorem potential_norm_all (base : Profile) (σ : ℝ) (c : ℂ) (y : ℝ) :
    ‖physicalPotential base σ c y‖ ≤ (1+‖(σ:ℂ)*c‖)*base.density y := by
  rw [show physicalPotential base σ c y = couplingWeight base σ c y*(base.density y:ℂ) from
    (couplingWeight_density base σ c y).symm]
  rw [norm_mul,Complex.norm_real]
  have hden : 0 ≤ base.density y := (base.density_pos y).le
  rw [Real.norm_of_nonneg hden]
  exact mul_le_mul_of_nonneg_right (couplingWeight_norm base σ c y) (base.density_pos y).le

def modulated (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) (q : ClosedWave) : ℂ :=
    ∫ y in Ioi x, Complex.exp (2*I*q.val*((y-x:ℝ):ℂ)) *
      (physicalPotential base σ c y*sol A base σ c q.val q.property y)

theorem modulated_cont (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Continuous (modulated A base σ c x) := by
  rw [continuous_iff_continuousAt]
  intro q
  unfold modulated
  let B := ∑' n, major A base σ c n
  have hB : 0 ≤ B := (norm_nonneg _).trans (sol_bound A base σ c q.val q.property x)
  let C := 1+‖(σ:ℂ)*c‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  apply tendsto_integral_filter_of_dominated_convergence (fun y => (C*B)*base.density y)
  · exact Eventually.of_forall fun r =>
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)))).mul
        ((physicalPotential_cont base σ c).mul
          (sol_fixed_cont A base σ c r))).aestronglyMeasurable
  · refine Eventually.of_forall fun r => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul,norm_mul]
    have he : ‖Complex.exp (2*I*r.val*((y-x:ℝ):ℂ))‖ ≤ 1 := by
      simpa using (exp_norm_le_one r.property (sub_nonneg.mpr hy.le) (show (0:ℝ) ≤ 1 by norm_num))
    have hp : ‖physicalPotential base σ c y‖ ≤ C*base.density y := potential_norm_all base σ c y
    have hs : ‖sol A base σ c r.val r.property y‖ ≤ B := sol_bound A base σ c r.val r.property y
    calc
      _ ≤ 1*((C*base.density y)*B) :=
        mul_le_mul he (mul_le_mul hp hs (norm_nonneg _) (mul_nonneg hC (base.density_pos y).le)) (by positivity) zero_le_one
      _ = _ := by ring
  · exact (base.density_integrable.const_mul (C*B)).integrableOn
  · exact ae_of_all _ fun y => by
      have he : Continuous (fun r : ClosedWave => Complex.exp (2*I*r.val*((y-x:ℝ):ℂ))) :=
        Complex.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)
      have hs := sol_fixed_q_cont A base σ c y
      exact (he.mul (continuous_const.mul hs)).continuousAt.tendsto

theorem modulated_nonzero {A x : ℝ} (hx : A ≤ x) (base : Profile) (σ : ℝ) (c : ℂ) (w : UpperWave) :
    modulated A base σ c x ⟨w.q,w.im_nonneg⟩ = complexModulated w (source w base σ c) x := by
  unfold modulated complexModulated
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [sol_agrees_nonzero]
  have h : A ≤ y := hx.trans hy.le
  simp [max_eq_right h,expPhase,source]

def rightData (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) (q : ClosedWave) : ℂ :=
  Complex.exp (I*q.val*(x:ℂ))*sol A base σ c q.val q.property x

def momentumData (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) (q : ClosedWave) : ℂ :=
  Complex.exp (I*q.val*(x:ℂ))*(I*q.val*sol A base σ c q.val q.property x-modulated A base σ c x q)

theorem rightData_cont (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Continuous (rightData A base σ c x) :=
  (Complex.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).mul
    (sol_fixed_q_cont A base σ c x)

theorem momentumData_cont (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) (x : ℝ) :
    Continuous (momentumData A base σ c x) :=
  (Complex.continuous_exp.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).mul
    (((continuous_const.mul continuous_subtype_val).mul
      (sol_fixed_q_cont A base σ c x)).sub
      (modulated_cont A base σ c x))

theorem rightData_agrees (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : A ≤ x) (w : UpperWave) :
    rightData A base σ c x ⟨w.q,w.im_nonneg⟩ = rightJost w base σ c x := by
  simp [rightData,rightJost,sol_agrees_nonzero,max_eq_right hx,expPhase]

theorem momentumData_agrees (A : ℝ) (base : Profile) (σ : ℝ) (c : ℂ) {x : ℝ} (hx : A ≤ x) (w : UpperWave) :
    momentumData A base σ c x ⟨w.q,w.im_nonneg⟩ = deriv (rightJost w base σ c) x := by
  rw [(rightJost_deriv w base σ c x).deriv,(solution_deriv w base σ c x).deriv]
  unfold momentumData
  rw [modulated_nonzero hx,sol_agrees_nonzero]
  simp [max_eq_right hx,expPhase,sub_eq_add_neg]

def thresholdW (base : Profile) (σ : ℝ) (c : ℂ) (q : ClosedWave) : ℂ :=
    2*rightData 0 base σ c 0 q*momentumData 0 base σ c 0 q

theorem thresholdW_cont (base : Profile) (σ : ℝ) (c : ℂ) : Continuous (thresholdW base σ c) :=
  (continuous_const.mul (rightData_cont 0 base σ c 0)).mul (momentumData_cont 0 base σ c 0)

theorem thresholdW_matches (base : Profile) (σ : ℝ) (c : ℂ) (w : UpperWave) :
    thresholdW base σ c ⟨w.q,w.im_nonneg⟩ = 2*I*w.q*determinant w base σ c := by
  unfold thresholdW
  rw [rightData_agrees 0 base σ c le_rfl,momentumData_agrees 0 base σ c le_rfl,determinant_center]
  field_simp [I_ne_zero,w.nonzero]; ring

theorem thresholdW_limit (base : Profile) (σ : ℝ) (c : ℂ) (q : ℕ → UpperWave)
    (h : Tendsto (fun j => (⟨(q j).q,(q j).im_nonneg⟩:ClosedWave)) atTop (𝓝 zeroWave)) :
    Tendsto (fun j => 2*I*(q j).q*determinant (q j) base σ c) atTop (𝓝 (thresholdW base σ c zeroWave)) := by
  apply ((thresholdW_cont base σ c).continuousAt.tendsto.comp h).congr'
  exact Eventually.of_forall fun j => thresholdW_matches base σ c (q j)

end M15.Threshold
