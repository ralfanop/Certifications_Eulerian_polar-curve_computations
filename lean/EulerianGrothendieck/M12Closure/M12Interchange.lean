import M12Joint
import M12Transfer
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.Mul
open Filter Set MeasureTheory Metric
open scoped Topology
namespace M12Joint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 2000000
theorem interchange (q : ℕ) (D γ : ℝ → ℂ) (L : E →L[ℂ] ℂ)
    (F : ℂ × ℂ → E) (B : ℂ → E)
    (hD : Continuous D) (hγ : Continuous γ)
    (hf : ∀ᶠ x : ℝ in 𝓝 0, ∀ v ∈ Icc (0:ℝ) 1, AnalyticAt ℂ F (x,γ v))
    (hb : ∀ w, AnalyticAt ℂ B w)
    (he : ∀ᶠ x : ℝ in 𝓝 0, (∫ v in Ioc (0:ℝ) 1, D v • F (x,γ v)) = B x) :
    (∫ v in (0:ℝ)..1, D v * L (part F q (0,γ v))) =
    iteratedDeriv q (fun w => L (B w)) 0 := by
  obtain ⟨ρ,hρ,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  let U := fun (n : ℕ) (x v : ℝ) => D v * L (part F n (x,γ v))
  have H (n : ℕ) : ContinuousOn (fun p : ℝ × ℝ => U n p.1 p.2)
      (closedBall 0 ρ ×ˢ Icc 0 1) := by
    intro p hp
    have ht : Continuous (fun p : ℝ × ℝ => ((p.1:ℂ),γ p.2)) :=
      (Complex.continuous_ofReal.comp continuous_fst).prodMk (hγ.comp continuous_snd)
    have h := (analytic_part F n _ (hr hp.1 _ hp.2)).continuousAt.comp (f := fun p : ℝ × ℝ => ((p.1:ℂ),γ p.2))
      (ht.continuousAt (x := p))
    exact ((hD.comp continuous_snd).continuousAt.mul (L.continuous.continuousAt.comp h)).continuousWithinAt
  have ht : (∫ v in (0:ℝ)..1, U q 0 v) = iteratedDeriv q (fun w => L (B w)) 0 := by
    apply M12Transfer.extract q ρ hρ U _ (fun n _ => H n)
    · intro n _ x hx v hv
      have h := hr (ball_subset_closedBall hx) v hv
      have hy : AnalyticAt ℂ (fun w => F (w,γ v)) (x:ℂ) :=
        h.comp (f := fun w : ℂ => (w,γ v)) (analyticAt_id.prod analyticAt_const)
      have hd := (analytic_iter hy n).differentiableAt.hasDerivAt
      have hl := L.hasFDerivAt.comp_hasDerivAt (x:ℂ) hd
      simpa only [U,part,iteratedDeriv_succ,Function.comp_def] using
        hl.comp_ofReal.const_mul (D v)
    · intro n _ x _
      exact (analytic_iter ((L.analyticAt _).comp (hb (x:ℂ))) n).differentiableAt
    · filter_upwards [he,hf] with x hx h
      have hi : ContinuousOn (fun v => D v • F (x,γ v)) (Icc (0:ℝ) 1) := by
        intro v hv
        exact (hD.continuousAt.smul ((h v hv).continuousAt.comp (f := fun u : ℝ => ((x:ℂ),γ u))
          ((continuous_const.prodMk hγ).continuousAt (x := v)))).continuousWithinAt
      have hi' : IntegrableOn (fun v => D v • F (x,γ v)) (Ioc (0:ℝ) 1) volume := (hi.integrableOn_Icc).mono_set Ioc_subset_Icc_self
      rw [intervalIntegral.integral_of_le zero_le_one, ← hx, ← L.integral_comp_comm hi']
      simp only [U,part,iteratedDeriv_zero,map_smul,smul_eq_mul]
  simpa only [U,Complex.ofReal_zero] using ht
#print axioms interchange
end M12Joint
