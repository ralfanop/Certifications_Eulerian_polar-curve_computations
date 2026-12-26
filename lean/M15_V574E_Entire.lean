import M15_V574E_Trace
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Entire dependence on the independent coupling and scalar scaling of
the physical complex-frequency minor series. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
open MeasureTheory Filter Topology Set Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight couplingWeight_cont couplingWeight_norm)
variable (k : UpperWave)

private def coeffIntegrand (f g : ℝ → ℂ) {n : ℕ} (s : Finset (Fin n))
    (x : TupleSpace n) : ℂ :=
  (weightedMinor k) (fun _ => 1) x * ((∏ j ∈ s, f (x j)) *
    ∏ j ∈ Finset.univ \ s, g (x j))

private theorem coeffIntegrand_integrable (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (C D : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (n : ℕ) (s : Finset (Fin (n+1))) :
    Integrable ((coeffIntegrand k) f g s) (productMeasure (n+1) ν) := by
  have hC0 := (norm_nonneg (f 0)).trans (hC 0)
  have hD0 := (norm_nonneg (g 0)).trans (hD 0)
  have hc1 : Continuous (fun x : TupleSpace (n+1) => ∏ j ∈ s, f (x j)) :=
    continuous_finset_prod (f := fun j (x : TupleSpace (n+1)) => f (x j)) s fun j _ => hf.comp (continuous_apply j)
  have hc2 : Continuous (fun x : TupleSpace (n+1) => ∏ j ∈ Finset.univ \ s, g (x j)) :=
    continuous_finset_prod (f := fun j (x : TupleSpace (n+1)) => g (x j)) _ fun j _ => hg.comp (continuous_apply j)
  have hm : Continuous ((coeffIntegrand k) f g s) :=
    ((weightedMinor_cont k) (fun _ => 1) continuous_const).mul (hc1.mul hc2)
  refine (integrable_const ((1/2:ℝ)*(C^s.card*D^(Finset.univ \ s).card))).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  unfold coeffIntegrand
  rw [norm_mul,norm_mul]
  simp only [norm_prod]
  have hdet : ‖(weightedMinor k) (fun _ => 1) x‖ ≤ 1/2 := by
    simpa using (weightedMinor_bound k) n (fun _ => 1) 1 (fun _ => by simp) x
  have h1 : (∏ j ∈ s, ‖f (x j)‖) ≤ C ^ s.card := by
    simpa using Finset.prod_le_prod (f := fun j => ‖f (x j)‖) (g := fun _ => C)
      (s := s) (fun _ _ => norm_nonneg _) (fun j _ => hC (x j))
  have h2 : (∏ j ∈ Finset.univ \ s, ‖g (x j)‖) ≤ D^(Finset.univ \ s).card := by
    simpa using Finset.prod_le_prod (f := fun j => ‖g (x j)‖) (g := fun _ => D)
      (s := Finset.univ \ s) (fun _ _ => norm_nonneg _) (fun j _ => hD (x j))
  exact mul_le_mul hdet (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (pow_nonneg hC0 _)) (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by norm_num)

private theorem weighted_expansion (f g : ℝ → ℂ) (z : ℂ) (n : ℕ) (x : TupleSpace n) :
    (weightedMinor k) (fun y => f y + g y*z) x =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (coeffIntegrand k) f g s x * z^((Finset.univ \ s).card) := by
  classical
  unfold weightedMinor
  rw [Finset.prod_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  unfold coeffIntegrand weightedMinor
  simp only [Finset.prod_const_one,mul_one]
  ring

theorem affine_minor_term_polynomial (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (C D : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (n : ℕ) (z : ℂ) :
    (fullFredholmTerm k) n ν (fun y => f y + g y*z) =
      (∑ s ∈ (Finset.univ : Finset (Fin (n+1))).powerset,
        (∫ x, (coeffIntegrand k) f g s x ∂productMeasure (n+1) ν) *
          z^((Finset.univ \ s).card)) / ((n+1).factorial:ℂ) := by
  classical
  unfold fullFredholmTerm
  congr 1
  simp_rw [(weighted_expansion k) f g z (n+1)]
  rw [integral_finset_sum]
  · simp_rw [integral_mul_const]
  · intro s _
    exact ((coeffIntegrand_integrable k) ν f g hf hg C D hC hD n s).mul_const _

theorem affine_minor_term_entire (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (C D : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (n : ℕ) :
    Differentiable ℂ (fun z : ℂ => (fullFredholmTerm k) n ν (fun y => f y + g y*z)) := by
  rw [show (fun z : ℂ => (fullFredholmTerm k) n ν (fun y => f y + g y*z)) = _ from
    funext ((affine_minor_term_polynomial k) ν f g hf hg C D hC hD n)]
  apply Differentiable.div_const
  exact Differentiable.sum (fun s _ => (differentiable_const _).mul (differentiable_id.pow _))

theorem affine_minor_det_entire (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (C D : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D) :
    Differentiable ℂ (fun z : ℂ => (minorDet k) ν (fun y => f y + g y*z)) := by
  intro z
  let R := ‖z‖+1
  let B := C+D*R
  let a : ℕ → ℝ := fun n => (1/2)*((B*ν.real univ)^(n+1)/((n+1).factorial:ℝ))
  have ha : Summable a :=
    ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (B*ν.real univ))).mul_left (1/2:ℝ)
  have hb (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) R) (x : ℝ) : ‖f x + g x*w‖ ≤ B := by
    have hn : ‖w‖ ≤ R := (by simpa [Metric.mem_ball,dist_zero_right] using hw : ‖w‖ < R).le
    calc
      _ ≤ ‖f x‖ + ‖g x*w‖ := norm_add_le _ _
      _ ≤ B := by
        rw [norm_mul]
        exact add_le_add (hC x) (mul_le_mul (hD x) hn (norm_nonneg _) ((norm_nonneg (g 0)).trans (hD 0)))
  have hterm (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) R) :
      ‖(fullFredholmTerm k) n ν (fun y => f y + g y*w)‖ ≤ a n := by
    rw [(fullFredholm_eq_ordered k) n _ _ (hf.add (hg.mul continuous_const)) _ (hb w hw)]
    exact (orderedTerm_bound k) n _ _ B (hb w hw)
  have hd := Complex.differentiableOn_tsum_of_summable_norm ha
    (fun n => ((affine_minor_term_entire k) ν f g hf hg C D hC hD n).differentiableOn)
    Metric.isOpen_ball hterm
  have hz : z ∈ Metric.ball (0:ℂ) R := by simp [R,Metric.mem_ball,dist_zero_right]
  have hsum := hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  exact (differentiableAt_const (1:ℂ)).add hsum

variable (base : Profile)

theorem determinant_entire (σ : ℝ) : Differentiable ℂ (determinant k base σ) := by
  have he (z : ℂ) : scaledWeight k base σ z = fun y =>
      (base.mv y:ℂ)/k.q + ((-((σ:ℂ)*(base.mw y:ℂ)))/k.q)*z := by
    funext y
    unfold scaledWeight couplingWeight
    ring
  rw [show determinant k base σ = fun z => minorDet k base.measure
    (fun y => (base.mv y:ℂ)/k.q + ((-((σ:ℂ)*(base.mw y:ℂ)))/k.q)*z) from
    funext fun z => by unfold determinant; rw [he]]
  have hmv : Continuous base.mv :=
    base.v_cont.div (base.v_cont.add base.W_cont) (fun x => (base.density_pos x).ne')
  have hmw : Continuous base.mw :=
    base.W_cont.div (base.v_cont.add base.W_cont) (fun x => (base.density_pos x).ne')
  refine affine_minor_det_entire k base.measure _ _ ((Complex.continuous_ofReal.comp hmv).div_const _)
    (((continuous_const.mul (Complex.continuous_ofReal.comp hmw)).neg).div_const _) (1/‖k.q‖) (‖(σ:ℂ)‖/‖k.q‖) ?_ ?_
  · intro x
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (base.mv_nonneg x)]
    exact div_le_div_of_nonneg_right (base.mv_le_one x) (norm_nonneg _)
  · intro x
    rw [norm_div,norm_neg,norm_mul,Complex.norm_real (base.mw x),Real.norm_of_nonneg (base.mw_nonneg x)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (base.mw_le_one x)) (norm_nonneg _)

theorem wronskian_coupling_entire (σ : ℝ) (x : ℝ) :
    Differentiable ℂ (fun z => wronskian k base σ z x) := by
  simp_rw [wronskian_identity]
  exact (differentiable_const _).mul (determinant_entire k base σ)

def scaledMinorDet (σ : ℝ) (z t : ℂ) : ℂ :=
    minorDet k base.measure (fun y => t*scaledWeight k base σ z y)

theorem scaledMinorDet_entire (σ : ℝ) (z : ℂ) : Differentiable ℂ (scaledMinorDet k base σ z) := by
  have he : scaledMinorDet k base σ z = fun t : ℂ => minorDet k base.measure
    (fun y => 0 + scaledWeight k base σ z y*t) := by
    funext t
    unfold scaledMinorDet
    congr 1
    funext y
    rw [zero_add,mul_comm]
  rw [he]
  exact affine_minor_det_entire k base.measure _ _ continuous_const (scaledWeight_cont k base σ z)
    0 (scaledBound k σ z) (fun _ => by simp) (scaledWeight_norm k base σ z)

theorem scaledMinorDet_one (σ : ℝ) (z : ℂ) :
    scaledMinorDet k base σ z 1 = determinant k base σ z := by
  unfold scaledMinorDet determinant
  simp only [one_mul]

end M15.Jost522.Fredholm.ComplexWave
