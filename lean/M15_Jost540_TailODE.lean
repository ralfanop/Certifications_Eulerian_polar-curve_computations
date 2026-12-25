import M15_Jost540_VolterraOperator
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The right Volterra solution is genuinely twice differentiable and solves
the real-frequency differential equation. No ODE hypothesis is assumed. -/
noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Filter Set Topology
open scoped Interval
namespace M15.Jost522.Fredholm

def rightTail (g : ℝ → ℂ) (x : ℝ) : ℂ := ∫ y in Ioi x, g y

theorem rightTail_sub_interval (g : ℝ → ℂ) (hg : Integrable g) (a b : ℝ) :
    rightTail g a = (∫ y in a..b, g y) + rightTail g b := by
  unfold rightTail
  by_cases h : a ≤ b
  · rw [intervalIntegral.integral_of_le h,← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi hg.integrableOn hg.integrableOn,Ioc_union_Ioi_eq_Ioi h]
  · have h' : b ≤ a := (le_of_not_ge h)
    have hh : (∫ y in Ioi b, g y) = (∫ y in b..a, g y) + ∫ y in Ioi a, g y := by
      rw [intervalIntegral.integral_of_le h',← setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi hg.integrableOn hg.integrableOn,Ioc_union_Ioi_eq_Ioi h']
    rw [← neg_neg (∫ y in a..b, g y),intervalIntegral.integral_symm,hh]
    abel

theorem rightTail_cont (g : ℝ → ℂ) (hg : Integrable g) : Continuous (rightTail g) := by
  have he : rightTail g = fun x => rightTail g 0 - (∫ y in (0:ℝ)..x, g y) := by
    funext x
    rw [rightTail_sub_interval g hg 0 x]
    abel
  rw [he]
  exact continuous_const.sub (hg.continuous_primitive 0)

theorem rightTail_deriv (g : ℝ → ℂ) (hg : Integrable g) (hc : Continuous g) (x : ℝ) :
    HasDerivAt (rightTail g) (-g x) x := by
  have he : rightTail g = fun x => rightTail g 0 - (∫ y in (0:ℝ)..x, g y) := by
    funext y
    rw [rightTail_sub_interval g hg 0 y]
    abel
  rw [he]
  simpa only [zero_sub] using (hasDerivAt_const x (rightTail g 0)).sub
    (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

def expPhase (c : ℂ) (x : ℝ) : ℂ := Complex.exp (c*(x:ℂ))

theorem expPhase_deriv (c : ℂ) (x : ℝ) : HasDerivAt (expPhase c) (c*expPhase c x) x := by
  have h : HasDerivAt (fun y : ℝ => (y:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h' := (h.const_mul c).cexp
  simpa [expPhase,mul_comm] using h'

theorem expPhase_cont (c : ℂ) : Continuous (expPhase c) :=
  continuous_iff_continuousAt.mpr fun x => (expPhase_deriv c x).continuousAt

theorem expPhase_imag_norm (a x : ℝ) : ‖expPhase ((a:ℂ)*Complex.I) x‖ = 1 := by
  rw [expPhase,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im]

def rightModulated (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  expPhase (-2*Complex.I) x * rightTail (fun y => expPhase (2*Complex.I) y * g y) x

theorem modulated_integrable (g : ℝ → ℂ) (hg : Integrable g) :
    Integrable (fun y => expPhase (2*Complex.I) y * g y) := by
  apply hg.bdd_mul (expPhase_cont _).aestronglyMeasurable
  exact ⟨1,fun x => by simpa only [Complex.ofReal_ofNat] using (expPhase_imag_norm 2 x).le⟩

theorem rightModulated_cont (g : ℝ → ℂ) (hg : Integrable g) :
    Continuous (rightModulated g) :=
  (expPhase_cont _).mul (rightTail_cont _ (modulated_integrable g hg))

theorem opposite_expPhase (x : ℝ) :
    expPhase (-2*Complex.I) x * expPhase (2*Complex.I) x = 1 := by
  unfold expPhase
  rw [← Complex.exp_add,show -2*Complex.I*(x:ℂ)+2*Complex.I*(x:ℂ)=0 by ring,Complex.exp_zero]

theorem rightModulated_deriv (g : ℝ → ℂ) (hg : Integrable g) (hc : Continuous g) (x : ℝ) :
    HasDerivAt (rightModulated g) (-2*Complex.I*rightModulated g x-g x) x := by
  have ht := rightTail_deriv _ (modulated_integrable g hg) ((expPhase_cont _).mul hc) x
  have h := (expPhase_deriv (-2*Complex.I) x).mul ht
  convert h using 1
  unfold rightModulated
  have he := opposite_expPhase x
  calc
    _ = -2*Complex.I*(expPhase (-2*Complex.I) x*rightTail (fun y => expPhase (2*Complex.I) y*g y) x) -
      1*g x := by ring
    _ = _ := by rw [← he]; ring

theorem gap_integral_tails (g : ℝ → ℂ) (hg : Integrable g) (x : ℝ) :
    (∫ y, gapKernel x y*g y) =
      (Complex.I/2)*(rightTail g x-rightModulated g x) := by
  have heq : (fun y => gapKernel x y*g y) = (Ioi x).indicator (fun y => gapKernel x y*g y) := by
    funext y
    by_cases hy : x < y
    · rw [indicator_of_mem (show y ∈ Ioi x from hy)]
    · rw [indicator_of_not_mem (show y ∉ Ioi x from hy),gapKernel_below (le_of_not_gt hy),zero_mul]
  rw [heq]
  rw [integral_indicator measurableSet_Ioi]
  unfold rightModulated rightTail
  have hmod := modulated_integrable g hg
  rw [← integral_const_mul,← integral_sub hg.integrableOn (hmod.const_mul _).integrableOn,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change gapKernel x y*g y = (Complex.I/2)*(g y-expPhase (-2*Complex.I) x*(expPhase (2*Complex.I) y*g y))
  rw [gapKernel_above (le_of_lt hy), ← mul_assoc (expPhase (-2*Complex.I) x)]
  have he : expPhase (-2*Complex.I) x*expPhase (2*Complex.I) y =
      Complex.exp (2*Complex.I*((y-x:ℝ):ℂ)) := by
    unfold expPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he]
  ring

namespace Eulerian

def physicalPotential (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  (v x:ℂ)-(σ:ℂ)*z*(W x:ℂ)

def solutionSource (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  physicalPotential σ z x * concreteVolterraSolution σ z x

theorem physicalPotential_cont (σ : ℝ) (z : ℂ) : Continuous (physicalPotential σ z) :=
  (Complex.continuous_ofReal.comp v_cont).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp W_cont))

theorem solutionSource_integrable (σ : ℝ) (z : ℂ) : Integrable (solutionSource σ z) := by
  let C := 1+‖(σ:ℂ)*z‖
  let B := ∑' n : ℕ, (C*potential.measure.real univ)^n/(n.factorial:ℝ)
  apply (density_integrable.const_mul (C*B)).mono'
  · exact ((physicalPotential_cont σ z).stronglyMeasurable.mul
      (concrete_solution_meas σ z)).aestronglyMeasurable
  · filter_upwards [] with x
    have hd : 0 ≤ v x+W x := add_nonneg (v_pos x).le (W_pos x).le
    have hb : ‖concreteVolterraSolution σ z x‖ ≤ B := concrete_solution_bounded σ z x
    have hu : ‖physicalPotential σ z x‖ ≤ C*(v x+W x) := by
      change ‖physicalPotential σ z x‖ ≤ C*potential.density x
      rw [show physicalPotential σ z x = couplingWeight σ z x*(potential.density x:ℂ) from
        (couplingWeight_density σ z x).symm,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg (show 0 ≤ potential.density x from (potential.density_pos x).le)]
      exact mul_le_mul_of_nonneg_right (couplingWeight_norm σ z x) (potential.density_pos x).le
    rw [solutionSource,norm_mul]
    have hC0 : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ ≤ (C*(v x+W x))*B := mul_le_mul hu hb (norm_nonneg _) (mul_nonneg hC0 hd)
      _ = _ := by ring

theorem concrete_solution_tails (σ : ℝ) (z : ℂ) (x : ℝ) :
    concreteVolterraSolution σ z x = 1 + (Complex.I/2) *
      (rightTail (solutionSource σ z) x - rightModulated (solutionSource σ z) x) := by
  rw [concrete_volterra_equation]
  congr 1
  rw [← gap_integral_tails _ (solutionSource_integrable σ z)]
  apply integral_congr_ae
  filter_upwards [] with y
  unfold solutionSource physicalPotential
  ring

theorem concrete_solution_cont (σ : ℝ) (z : ℂ) :
    Continuous (concreteVolterraSolution σ z) := by
  have he := funext (concrete_solution_tails σ z)
  rw [he]
  exact continuous_const.add (continuous_const.mul
    ((rightTail_cont _ (solutionSource_integrable σ z)).sub
      (rightModulated_cont _ (solutionSource_integrable σ z))))

theorem solutionSource_cont (σ : ℝ) (z : ℂ) : Continuous (solutionSource σ z) :=
  (physicalPotential_cont σ z).mul (concrete_solution_cont σ z)

theorem concrete_solution_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (concreteVolterraSolution σ z) (-rightModulated (solutionSource σ z) x) x := by
  rw [funext (concrete_solution_tails σ z)]
  have hA := rightTail_deriv _ (solutionSource_integrable σ z) (solutionSource_cont σ z) x
  have hB := rightModulated_deriv _ (solutionSource_integrable σ z) (solutionSource_cont σ z) x
  convert (hasDerivAt_const x (1:ℂ)).add ((hA.sub hB).const_mul (Complex.I/2)) using 1
  ring_nf
  rw [Complex.I_sq]
  ring

theorem concrete_solution_second_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (concreteVolterraSolution σ z))
      (solutionSource σ z x - 2*Complex.I*deriv (concreteVolterraSolution σ z) x) x := by
  have he : deriv (concreteVolterraSolution σ z) = fun y => -rightModulated (solutionSource σ z) y :=
    funext fun y => (concrete_solution_deriv σ z y).deriv
  rw [he]
  convert (rightModulated_deriv _ (solutionSource_integrable σ z) (solutionSource_cont σ z) x).neg using 1
  ring

def rightJost (σ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  expPhase Complex.I x * concreteVolterraSolution σ z x

theorem rightJost_deriv (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (rightJost σ z) (expPhase Complex.I x *
      (Complex.I*concreteVolterraSolution σ z x + deriv (concreteVolterraSolution σ z) x)) x := by
  have hm := concrete_solution_deriv σ z x
  rw [← hm.deriv] at hm
  convert (expPhase_deriv Complex.I x).mul hm using 1
  ring

theorem rightJost_ode (σ : ℝ) (z : ℂ) (x : ℝ) :
    HasDerivAt (deriv (rightJost σ z))
      ((physicalPotential σ z x - 1)*rightJost σ z x) x := by
  rw [show deriv (rightJost σ z) = fun y => expPhase Complex.I y *
    (Complex.I*concreteVolterraSolution σ z y+deriv (concreteVolterraSolution σ z) y) from
    funext fun y => (rightJost_deriv σ z y).deriv]
  have hm := concrete_solution_deriv σ z x
  rw [← hm.deriv] at hm
  have h2 := concrete_solution_second_deriv σ z x
  convert (expPhase_deriv Complex.I x).mul ((hm.const_mul Complex.I).add h2) using 1
  unfold rightJost solutionSource
  linear_combination (-expPhase Complex.I x * concreteVolterraSolution σ z x) * Complex.I_mul_I

end Eulerian
end M15.Jost522.Fredholm
