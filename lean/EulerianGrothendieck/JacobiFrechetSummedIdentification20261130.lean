import EulerianGrothendieck.JacobiSummedSchwartzLocality20261130
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.NormedSpace

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory NormedSpace Filter
open scoped SchwartzMap ENNReal Topology InnerProductSpace
namespace M12FrechetSummedIdentification
open M12BilateralJacobi M12JacobiFourier M12JacobiPropagation M12ExpFrechet
open M12SchwartzFrechetTransport M12SchwartzFourier M12FourierLocality M12SummedSchwartzLocality
set_option allowUnsafeReducibility true in
attribute [local reducible] M12JacobiFourier.skewSpace



local instance : Nontrivial Op := by
  refine ⟨⟨0,1,?_⟩⟩
  intro h
  let x : H := lp.single 2 (0:ℤ) 1
  have he := congrArg (fun T : Op => T x (0:ℤ)) h
  change (0:ℂ) = x 0 at he
  simp [x,lp.single_apply] at he

theorem actual_generator_phase (u : Bonds) (t : ℝ) :
    generator t (actualGenerator u) = ((t:ℂ)*Complex.I) • J u := by
  change t • (Complex.I • J u) = _
  rw [← smul_assoc]
  rfl

theorem actual_direction_phase (v w : Bonds) (t : ℝ) :
    generator t (actualGenerator v-actualGenerator w) =
      ((t:ℂ)*Complex.I) • (J v-J w) := by
  rw [map_sub,actual_generator_phase,actual_generator_phase,smul_sub]

theorem scaled_phase (u : Bonds) (t a : ℝ) :
    exp (a • generator t (actualGenerator u)) = U u (a*t) := by
  rw [actual_generator_phase]
  unfold U
  rw [← smul_assoc]
  have he : a • ((t:ℂ)*Complex.I) = (((a*t:ℝ):ℂ)*Complex.I) := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [he]

section GeneralIntegration
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [CompleteSpace R] [StarRing R] [ContinuousStar R] [CStarRing R] [Nontrivial R]
  [StarModule ℝ R]

local instance skewCLMSeminormed : SeminormedAddCommGroup (skewSpace R →L[ℝ] R) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

local instance skewCLMContinuousENorm : ContinuousENorm (skewSpace R →L[ℝ] R) :=
  SeminormedAddGroup.toContinuousENorm

theorem actual_integrandD_integrable (w : ℝ → R) (A : skewSpace R)
    (hw : Continuous w) (hm : Integrable (fun t : ℝ => ‖w t‖ * |t|)) :
    Integrable (integrandD w A) := by
  refine Integrable.mono_enorm (f := integrandD w A) hm
    (integrandD_continuous w hw A).aestronglyMeasurable ?_
  filter_upwards [] with t
  change ENNReal.ofReal ‖integrandD w A t‖ ≤ ENNReal.ofReal ‖‖w t‖ * |t|‖
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (integrandD_bound w A t)

private theorem integral_direction_apply (w : ℝ → R) (A X : skewSpace R)
    (hw : Continuous w) (hm : Integrable (fun t : ℝ => ‖w t‖ * |t|)) :
    ((∫ t, integrandD w A t) X = ∫ t, integrandD w A t X) ∧
      Integrable (fun t => integrandD w A t X) := by
  have hi := actual_integrandD_integrable w A hw hm
  refine ⟨ContinuousLinearMap.integral_apply hi X, ?_⟩
  have hcont : Continuous (fun t => integrandD w A t X) :=
    (integrandD_continuous w hw A).clm_apply continuous_const
  apply (hm.mul_const ‖X‖).mono' hcont.aestronglyMeasurable
  filter_upwards [] with t
  exact ((integrandD w A t).le_opNorm X).trans
    (mul_le_mul_of_nonneg_right (integrandD_bound w A t) (norm_nonneg X))
end GeneralIntegration

def fullOpDensity (u v w : Bonds) (t s : ℝ) : Op :=
  U u ((1-s)*t)*(J v-J w)*U u (s*t)

theorem fullOpDensity_continuous (u v w : Bonds) (t : ℝ) :
    Continuous (fullOpDensity u v w t) := by
  have hc : Continuous (U u) := by
    unfold U
    apply (show Continuous (exp : Op → Op) from M12ExpFrechet.exp_cont).comp
    exact (Complex.continuous_ofReal.mul (continuous_const : Continuous (fun _ : ℝ => Complex.I))).smul continuous_const
  have hl : Continuous (fun s : ℝ => (1-s)*t) := (continuous_const.sub continuous_id).mul continuous_const
  have hr : Continuous (fun s : ℝ => s*t) := continuous_id.mul continuous_const
  exact ((hc.comp hl).mul continuous_const).mul (hc.comp hr)

theorem actual_Duhamel_direction (u v w : Bonds) (t : ℝ) :
    D (generator t (actualGenerator u)) (generator t (actualGenerator u))
      (generator t (actualGenerator v-actualGenerator w)) =
    ((t:ℂ)*Complex.I) • (∫ s in (0:ℝ)..1, fullOpDensity u v w t s) := by
  rw [D_apply,← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  unfold M12Duhamel.density fullOpDensity
  rw [scaled_phase,scaled_phase,actual_direction_phase,mul_smul_comm,smul_mul_assoc]

theorem fullOpDensity_entry (u v w : Bonds) (t : ℝ) (k l : ℤ) :
    entry (∫ s in (0:ℝ)..1, fullOpDensity u v w t s) k l =
      fullDuhamelEntry u v w t k l := by
  have hi : IntervalIntegrable (fullOpDensity u v w t) volume 0 1 :=
    (fullOpDensity_continuous u v w t).intervalIntegrable 0 1
  rw [← entryMap_apply,← (entryMap k l).intervalIntegral_comp_comm hi]
  rfl

theorem actual_integrandD_entry (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (t : ℝ) (k l : ℤ) :
    entry (integrandD (actualWeight g) (actualGenerator u) t
      (actualGenerator v-actualGenerator w)) k l =
      M12SchwartzFourier.weight g t*((t:ℂ)*Complex.I)*fullDuhamelEntry u v w t k l := by
  unfold integrandD
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.mulLeftRight_apply,mul_one]
  rw [actual_Duhamel_direction]
  unfold actualWeight
  rw [smul_mul_assoc,one_mul,smul_smul,← entryMap_apply,map_smul,entryMap_apply,smul_eq_mul,fullOpDensity_entry]

/-- Identification of the actual norm Frechet derivative, evaluated at
an arbitrary difference of bounded bilateral Jacobi generators, with
the absolutely convergent full-lattice bond series. -/
theorem actual_frechet_entry_eq_sum (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ) :
    entry ((fderiv ℝ (fourierOp (actualWeight g)) (actualGenerator u))
      (actualGenerator v-actualGenerator w)) k l =
      ∑' m : ℤ, term u v w g k l m := by
  rw [(actual_fourier_hasFDerivAt g (actualGenerator u)).fderiv]
  have hW : Continuous (actualWeight g) := (weight_continuous g).smul continuous_const
  have hm : Integrable (fun t : ℝ => ‖actualWeight g t‖ * |t|) := by
    simpa [actualWeight,norm_smul] using weight_moment g 0
  obtain ⟨he,hj⟩ := integral_direction_apply (actualWeight g) (actualGenerator u)
    (actualGenerator v-actualGenerator w) hW hm
  rw [he]
  rw [← entryMap_apply,← (entryMap k l).integral_comp_comm hj]
  rw [← fullFourier_eq_sum]
  unfold fullFourierEntry
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => actual_integrandD_entry u v w g t k l)

theorem actual_frechet_entry_bound (u v w : Bonds) (g : 𝓢(ℝ,ℂ)) (k l : ℤ)
    (N : ℕ) (hN : 1 < N) :
    ‖entry ((fderiv ℝ (fourierOp (actualWeight g)) (actualGenerator u))
      (actualGenerator v-actualGenerator w)) k l‖ ≤
      momentConstant g N * ∑' m : ℤ, 1/(1+|(k:ℝ)-m|)^N := by
  rw [actual_frechet_entry_eq_sum]
  exact summed_locality_bound u v w g k l N hN

end M12FrechetSummedIdentification
#print axioms M12FrechetSummedIdentification.actual_generator_phase
#print axioms M12FrechetSummedIdentification.actual_direction_phase
#print axioms M12FrechetSummedIdentification.scaled_phase
#print axioms M12FrechetSummedIdentification.actual_integrandD_integrable
#print axioms M12FrechetSummedIdentification.fullOpDensity_continuous
#print axioms M12FrechetSummedIdentification.actual_Duhamel_direction
#print axioms M12FrechetSummedIdentification.fullOpDensity_entry
#print axioms M12FrechetSummedIdentification.actual_integrandD_entry
#print axioms M12FrechetSummedIdentification.actual_frechet_entry_eq_sum
#print axioms M12FrechetSummedIdentification.actual_frechet_entry_bound
