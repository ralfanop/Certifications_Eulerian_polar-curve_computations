import M12Interchange
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
open Filter MeasureTheory Set
open scoped Topology
namespace M12Joint
variable {E : Type} [NormedRing E] [NormedAlgebra ℂ E] [CompleteSpace E]
set_option maxHeartbeats 2000000
theorem joint_inverse (A : ℂ → E) (w z : ℂ)
    (ha : AnalyticAt ℂ A w) (hz : z ∉ spectrum ℂ (A w)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => resolvent (A p.1) p.2) (w,z) := by
  have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (w,z)
  have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (w,z)
  have ha' : AnalyticAt ℂ (fun p : ℂ × ℂ => A p.1) (w,z) :=
    ha.comp (f := fun p : ℂ × ℂ => p.1) h₁
  let U := fun p : ℂ × ℂ => algebraMap ℂ E p.2 - A p.1
  have hu : AnalyticAt ℂ U (w,z) := by
    simp only [U,Algebra.algebraMap_eq_smul_one]
    exact (h₂.smul analyticAt_const).sub ha'
  have hi : AnalyticAt ℂ Ring.inverse (U (w,z)) :=
    analyticOnNhd_inverse (𝕜 := ℂ) _ (spectrum.notMem_iff.mp hz)
  exact hi.comp (f := U) hu

theorem resolvent_coefficient (A : ℂ → E) (γ : ℝ → ℂ) (c C : ℂ) (q : ℕ)
    (L : E →L[ℂ] ℂ) (K : ℝ → ℂ) (W : ℂ)
    (hA : ∀ w, AnalyticAt ℂ A w) (hγ : ContDiff ℝ 1 γ)
    (hs : ∀ᶠ x : ℝ in 𝓝 0, ∀ v ∈ Icc (0:ℝ) 1, γ v ∉ spectrum ℂ (A x))
    (he : ∀ᶠ x : ℝ in 𝓝 0,
      (∫ v in Ioc (0:ℝ) 1, (C*Complex.exp (c*γ v)*deriv γ v) • resolvent (A x) (γ v)) =
        NormedSpace.exp ℂ (c • A x))
    (hk : ∀ v ∈ Icc (0:ℝ) 1,
      L ((q.factorial:ℂ)⁻¹ • iteratedDeriv q (fun w => resolvent (A w) (γ v)) 0) = K v)
    (hw : (q.factorial:ℂ)⁻¹ * iteratedDeriv q (fun w => L (NormedSpace.exp ℂ (c • A w))) 0 = W) :
    C * (∫ v in (0:ℝ)..1, Complex.exp (c*γ v)*K v*deriv γ v) = W := by
  let F := fun p : ℂ × ℂ => resolvent (A p.1) p.2
  let D := fun v => C*Complex.exp (c*γ v)*deriv γ v
  have hd : Continuous D :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul hγ.continuous))).mul
      (hγ.continuous_deriv le_rfl)
  have hf : ∀ᶠ x : ℝ in 𝓝 0, ∀ v ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F (x,γ v) :=
    hs.mono fun x hx v hv => joint_inverse A x (γ v) (hA _) (hx v hv)
  have hb (w : ℂ) : AnalyticAt ℂ (fun y => NormedSpace.exp ℂ (c • A y)) w :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (f := fun y => c • A y)
      ((show AnalyticAt ℂ (fun _ : ℂ => c) w from analyticAt_const).smul (hA w))
  rw [← hw, ← interchange q D γ L F _ hd hγ.continuous hf hb he,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro v hv
  dsimp only
  rw [← hk v hv, map_smul,smul_eq_mul]
  simp only [part,F,D]
  ring
#print axioms joint_inverse
#print axioms resolvent_coefficient
end M12Joint
