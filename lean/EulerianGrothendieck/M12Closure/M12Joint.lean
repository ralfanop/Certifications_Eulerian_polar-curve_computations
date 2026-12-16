import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
open Filter Set
open scoped Topology
namespace M12Joint
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
noncomputable def part (F : ℂ × ℂ → E) (n : ℕ) (p : ℂ × ℂ) : E :=
  iteratedDeriv n (fun w => F (w,p.2)) p.1

theorem analytic_part (F : ℂ × ℂ → E) (n : ℕ) (p : ℂ × ℂ)
    (h : AnalyticAt ℂ F p) : AnalyticAt ℂ (part F n) p := by
  induction n with
  | zero => simpa [part] using h
  | succ n ih =>
    have H := ((ContinuousLinearMap.apply ℂ E ((1,0) : ℂ × ℂ)).analyticAt _).comp ih.fderiv
    apply H.congr
    filter_upwards [ih.eventually_analyticAt] with y hy
    have hd : HasDerivAt (fun w : ℂ => (w,y.2)) (1,0) y.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    simpa only [part,iteratedDeriv_succ,Function.comp_def,ContinuousLinearMap.apply_apply] using (hy.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun w => (w,y.2)) y.1 hd).deriv.symm

theorem analytic_iter {G : ℂ → E} {w : ℂ} (h : AnalyticAt ℂ G w) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n G) w := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
end M12Joint
