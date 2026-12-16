import UniformLanczos.M12PerturbedWinding
import UniformLanczos.M12CutoffExponentialTaylorTransfer
import UniformLanczos.M12MetricAssemblyFromCutoff
import UniformLanczos.M12CompactContourMajorant
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Complex Finset
open scoped Topology
open M12BilateralJacobi M12AnalyticResolvent M12JacobiPropagation M12GeneralContourComposition
open UniformLanczos.ResolventChainLocalization20261129 UniformLanczos.ActualInfiniteJetHolomorphy20261208
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.ActualFourierCauchy20261205
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.Theorem516FrozenInverse20261205
open UniformLanczos.ActualFrozenHolomorphicDomain20261208
open UniformLanczos.ActualRecursiveProfile20261204
open UniformLanczos.M12CutoffComplexOperator
open UniformLanczos.M12CutoffPerturbationNorm
open UniformLanczos.M12CutoffActualResolventJet
open UniformLanczos.M12CutoffActualTaylor
open UniformLanczos.M12CutoffCFCTransfer
open UniformLanczos.M12CutoffExponentialTaylorTransfer
open UniformLanczos.M12MetricSpatialCutoff
open UniformLanczos.M12CutoffRecursiveGrowth
open UniformLanczos.M12PerturbedWinding

namespace UniformLanczos.M12ContourTaylorTransfer

abbrev PathDomain := ↥(Icc (0:ℝ) 1)
local instance : CompactSpace PathDomain := isCompact_iff_compactSpace.mp isCompact_Icc
abbrev PathOp := C(PathDomain, Op)

def clamp (v : ℝ) : PathDomain :=
  ⟨max 0 (min 1 v), le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_continuous : Continuous clamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem clamp_of_mem (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : clamp v = ⟨v,hv⟩ := by
  apply Subtype.ext
  simp [clamp, min_eq_right hv.2,max_eq_right hv.1]

def integrand (k : C(PathDomain,ℂ)) (F : PathOp) (v : ℝ) : Op :=
  k (clamp v) • F (clamp v)

theorem integrand_integrable (k : C(PathDomain,ℂ)) (F : PathOp) :
    IntervalIntegrable (integrand k F) volume 0 1 :=
  ((k.continuous.comp clamp_continuous).smul
    (F.continuous.comp clamp_continuous)).intervalIntegrable _ _

/-- Bounded contour functional on the space of continuous operator paths. -/
def pathIntegral (k : C(PathDomain,ℂ)) : PathOp →L[ℂ] Op := by
  let L : PathOp →ₗ[ℂ] Op :=
    { toFun := fun F => ∫ v in (0:ℝ)..1, integrand k F v
      map_add' := by
        intro F G
        change (∫ v in (0:ℝ)..1, integrand k (F+G) v) = _
        simp only [integrand,ContinuousMap.add_apply,smul_add]
        exact intervalIntegral.integral_add (integrand_integrable k F) (integrand_integrable k G)
      map_smul' := by
        intro c F
        change (∫ v in (0:ℝ)..1, integrand k (c • F) v) =
          c • (∫ v in (0:ℝ)..1, integrand k F v)
        simp only [integrand,ContinuousMap.smul_apply,smul_comm (k (clamp _)) c]
        exact intervalIntegral.integral_smul c _ }
  refine LinearMap.mkContinuous (𝕜 := ℂ) (𝕜₂ := ℂ) (E := PathOp) (F := Op) L ‖k‖ ?_
  intro F
  change ‖∫ v in (0:ℝ)..1, integrand k F v‖ ≤ ‖k‖*‖F‖
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := ‖k‖*‖F‖)
    (f := integrand k F) (fun v _ => by
      rw [integrand,norm_smul]
      exact mul_le_mul (k.norm_coe_le_norm _) (F.norm_coe_le_norm _)
        (norm_nonneg _) (norm_nonneg _))
  simpa using hb

theorem pathIntegral_apply (k : C(PathDomain,ℂ)) (F : PathOp) :
    pathIntegral k F = ∫ v in (0:ℝ)..1, integrand k F v := rfl

/-- The normalized Taylor coefficient, in any complex Banach space. -/
def normalized {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : ℂ → E) (n : ℕ) : E :=
  (n.factorial:ℂ)⁻¹ • iteratedDeriv n F 0

/-- Invoke Mathlib's higher derivative/continuous linear map identity. -/
theorem normalized_comp {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : E →L[ℂ] G) (F : ℂ → E) (n : ℕ)
    (hF : AnalyticAt ℂ F 0) :
    normalized (L ∘ F) n = L (normalized F n) := by
  have hd : ContDiffAt ℂ (n : WithTop ℕ∞) F 0 := hF.contDiffAt
  simp only [normalized,iteratedDeriv_eq_iteratedFDeriv,map_smul]
  rw [L.iteratedFDeriv_comp_left hd (le_rfl : (n : WithTop ℕ∞)≤n)]
  rfl

/-- Real slice uniqueness, by the existing complex identity theorem. -/
theorem analytic_real_slice {H E : ℂ → ℂ} (hH : AnalyticAt ℂ H 0)
    (hE : AnalyticAt ℂ E 0)
    (he : ∀ᶠ r : ℝ in 𝓝 0, H (r:ℂ)=E (r:ℂ)) :
    H =ᶠ[𝓝 0] E := by
  apply (hH.frequently_eq_iff_eventually_eq hE).1
  intro hn
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp hn
  obtain ⟨δ,hδ,hr⟩ := Metric.mem_nhds_iff.mp he
  let x : ℝ := min ε δ / 2
  have hx : 0<x := by dsimp [x]; positivity
  have hxε : x<ε := by dsimp [x]; linarith [min_le_left ε δ]
  have hxδ : x<δ := by dsimp [x]; linarith [min_le_right ε δ]
  have hb : (x:ℂ)∈Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
    exact hxε
  have hnz : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hh := hsub ⟨hb,hnz⟩
  have hh' := hr (show x∈Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos hx]; exact hxδ)
  exact hh hh'

/-- Jointly invert the actual contour factor in the Banach algebra
of continuous paths, rather than assuming uniform pointwise derivatives. -/
theorem analytic_cutoff_path (b : Profiles) (a : ℝ) (q R : ℕ)
    (γ : ℝ → ℂ) (hγ : Continuous γ)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (hz : ∀ v∈Icc (0:ℝ) 1, γ v∈frozenDomain (b 0 a)) :
    ∃ G : ℂ → PathOp, AnalyticAt ℂ G 0 ∧
      ∀ᶠ w : ℂ in 𝓝 0, ∀ v : PathDomain,
        G w v = M12CutoffActualTaylor.inverse b a q R (γ v.val) w := by
  let B : PathOp := ⟨fun v => γ v.val • (1:Op),
    (hγ.comp continuous_subtype_val).smul continuous_const⟩
  let L : Op →L[ℂ] PathOp := ContinuousLinearMap.const ℂ PathDomain
  let F : ℂ → PathOp := fun w => B-L (cutoffComplexOperator b a q R w)
  let A := J (frozenBonds (b 0 a) h0 h1)
  have hT : ContinuousOn (fun z : ℂ => resolvent A z) (frozenDomain (b 0 a)) := by
    intro z hz'
    exact (actual_resolvent_holomorphic A z
      (frozen_domain_resolvent (b 0 a) h0 h1 z hz')).continuousAt.continuousWithinAt
  let T : PathOp := ⟨fun v => resolvent A (γ v.val), by
    apply continuousOn_univ.mp
    exact hT.comp (hγ.comp continuous_subtype_val).continuousOn (fun v _ => hz v.val v.property)⟩
  have hu : IsUnit (F 0) := by
    refine ⟨⟨F 0,T,?_,?_⟩,rfl⟩
    · apply ContinuousMap.ext
      intro v
      change (γ v.val • (1:Op)-cutoffComplexOperator b a q R 0)*resolvent A (γ v.val)=1
      rw [cutoff_complex_zero b a q R h0 h1]
      exact (resolvent_inverse_equations A _ (frozen_domain_resolvent _ h0 h1 _ (hz v.val v.property))).1
    · apply ContinuousMap.ext
      intro v
      change resolvent A (γ v.val)*(γ v.val • (1:Op)-cutoffComplexOperator b a q R 0)=1
      rw [cutoff_complex_zero b a q R h0 h1]
      exact (resolvent_inverse_equations A _ (frozen_domain_resolvent _ h0 h1 _ (hz v.val v.property))).2
  have hLF : AnalyticAt ℂ (fun w => L (cutoffComplexOperator b a q R w)) 0 := by
    exact (L.analyticAt _).comp (cutoff_operator_analytic b a q R 0)
  have hF : AnalyticAt ℂ F 0 := analyticAt_const.sub hLF
  let G : ℂ → PathOp := fun w => Ring.inverse (F w)
  have hG : AnalyticAt ℂ G 0 := (analyticOnNhd_inverse (𝕜 := ℂ) (F 0) hu).comp hF
  refine ⟨G,hG,?_⟩
  have hc : Continuous F := continuous_const.sub (L.continuous.comp (cutoff_complex_continuous b a q R))
  have hev : ∀ᶠ w in 𝓝 (0:ℂ), IsUnit (F w) := (Units.isOpen.preimage hc).mem_nhds hu
  filter_upwards [hev] with w hw v
  have hl := congrArg (fun U : PathOp => U v) (Ring.mul_inverse_cancel (F w) hw)
  have hr := congrArg (fun U : PathOp => U v) (Ring.inverse_mul_cancel (F w) hw)
  change (γ v.val • (1:Op)-cutoffComplexOperator b a q R w)*G w v=1 at hl
  change G w v*(γ v.val • (1:Op)-cutoffComplexOperator b a q R w)=1 at hr
  have hunit : IsUnit (γ v.val • (1:Op)-cutoffComplexOperator b a q R w) :=
    ⟨⟨_,G w v,hl,hr⟩,rfl⟩
  have hres : γ v.val∈resolventSet ℂ (cutoffComplexOperator b a q R w) := by
    rw [spectrum.mem_resolventSet_iff,Algebra.algebraMap_eq_smul_one]
    exact hunit
  have hI := (resolvent_inverse_equations _ _ hres).2
  change G w v = resolvent (cutoffComplexOperator b a q R w) (γ v.val)
  calc
    G w v = 1*G w v := (one_mul _).symm
    _ = _ := by rw [← hI,mul_assoc,hl,mul_one]

/-- The exact perturbed real slice contour identity. -/
theorem real_cutoff_contour (b : Profiles) (a t : ℝ) (q R : ℕ)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hclose : γ 0=γ 1)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (ha : ∀ v∈Icc (0:ℝ) 1, ∀ x∈Icc (-2*b 0 a) (2*b 0 a),γ v≠(x:ℂ))
    (hw : ∀ x∈Icc (-2*b 0 a) (2*b 0 a),
      contourNorm*(∫ v in (0:ℝ)..1,(γ v-(x:ℂ))⁻¹*deriv γ v)=1) :
    ∀ᶠ h : ℝ in 𝓝 0,
      (∫ v in (0:ℝ)..1, (contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ v)*deriv γ v) •
        M12CutoffActualTaylor.inverse b a q R (γ v) (h:ℂ)) =
      NormedSpace.exp ℂ (((2*t:ℝ):ℂ) • cutoffComplexOperator b a q R (h:ℂ)) := by
  obtain ⟨ε,hε,he⟩ := enlarged_band_winding γ (b 0 a) h0 hγ hclose ha hw
  have hsmall : ∀ᶠ h : ℝ in 𝓝 0, |h|<1 :=
    continuous_abs.continuousAt (Iio_mem_nhds (by norm_num : |(0:ℝ)|<1))
  have hp : ∀ᶠ h : ℝ in 𝓝 0, |h| * perturbationBound b a q R<ε :=
    (continuous_abs.mul continuous_const).continuousAt
      (Iio_mem_nhds (by simpa using hε : |(0:ℝ)| * perturbationBound b a q R<ε))
  filter_upwards [hsmall,hp] with h hh hhP
  let A := cutoffComplexOperator b a q R (h:ℂ)
  have hs := real_cutoff_spectrum_enlarged b a h ε q R h0 h1 hh.le hhP.le
  have hA := (real_cutoff_selfadjoint b a h q R).isStarNormal
  have havoid : ∀ v∈Icc (0:ℝ) 1,∀ x∈spectrum ℂ A,γ v≠x := by
    intro v hv x hx
    obtain ⟨y,hy,rfl⟩ := hs hx
    exact (he y hy).1 v hv
  have hwind : ∀ x∈spectrum ℂ A,
      contourNorm*(∫ v in (0:ℝ)..1,(γ v-x)⁻¹*deriv γ v)=1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hs hx
    exact (he y hy).2
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  change (∫ v in Ioc (0:ℝ) 1,
    (contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ v)*deriv γ v) • resolvent A (γ v)) = _
  rw [normal_contour_cfc A hA (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)) γ
    (by fun_prop : Differentiable ℂ (fun z => Complex.exp (((2*t:ℝ):ℂ)*z)))
    hγ hclose havoid hwind,normal_exponential_cfc A hA]

/-- Extract the order q coefficient of the actual contour identity.
The contour functional is continuous linear on a single Banach space,
so no pointwise-to-uniform differentiation premise remains. -/
theorem cutoff_contour_coefficient (b : Profiles) (a t : ℝ) (q R : ℕ)
    (γ : ℝ → ℂ) (hγ : ContDiff ℝ 1 γ) (hclose : γ 0=γ 1)
    (h0 : 0≤b 0 a) (h1 : b 0 a≤1/2)
    (ha : ∀ v∈Icc (0:ℝ) 1, ∀ x∈Icc (-2*b 0 a) (2*b 0 a),γ v≠(x:ℂ))
    (hw : ∀ x∈Icc (-2*b 0 a) (2*b 0 a),
      contourNorm*(∫ v in (0:ℝ)..1,(γ v-(x:ℂ))⁻¹*deriv γ v)=1) :
    contourNorm*(∫ v in (0:ℝ)..1, Complex.exp (((2*t:ℝ):ℂ)*γ v)*
      cutoffJet b a (γ v) q R q 0 0*deriv γ v) =
      ((∑' l,cutTerm b a t q R l:ℝ):ℂ) := by
  have hz : ∀ v∈Icc (0:ℝ) 1,γ v∈frozenDomain (b 0 a) := by
    intro v hv hm
    obtain ⟨x,hx,he⟩ := hm
    exact ha v hv x hx he.symm
  obtain ⟨G,hG,hGev⟩ := analytic_cutoff_path b a q R γ hγ.continuous h0 h1 hz
  let κ : ℝ → ℂ := fun v => contourNorm*Complex.exp (((2*t:ℝ):ℂ)*γ v)*deriv γ v
  have hk : Continuous κ := (continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul hγ.continuous))).mul hγ.continuous_deriv_one
  let k : C(PathDomain,ℂ) := ⟨fun v => κ v.val,hk.comp continuous_subtype_val⟩
  let L : PathOp →L[ℂ] ℂ := (entryMap 0 0).comp (pathIntegral k)
  let H : ℂ → ℂ := L ∘ G
  let E : ℂ → ℂ := expEntry b a t q R
  have hH : AnalyticAt ℂ H 0 := (L.analyticAt _).comp hG
  have hE : AnalyticAt ℂ E 0 := by
    have hA : AnalyticAt ℂ (fun w => (((2*t:ℝ):ℂ)) • cutoffComplexOperator b a q R w) 0 :=
      (cutoff_operator_analytic b a q R 0).fun_const_smul (c := (((2*t:ℝ):ℂ)))
    exact ((entryMap 0 0).analyticAt _).comp ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hA)
  have hrealG : ∀ᶠ h : ℝ in 𝓝 0, ∀ v : PathDomain,
      G (h:ℂ) v = M12CutoffActualTaylor.inverse b a q R (γ v.val) (h:ℂ) :=
    Complex.continuous_ofReal.continuousAt.tendsto hGev
  have hreal : ∀ᶠ h : ℝ in 𝓝 0,H (h:ℂ)=E (h:ℂ) := by
    filter_upwards [hrealG,real_cutoff_contour b a t q R γ hγ hclose h0 h1 ha hw] with h hh hi
    have he : pathIntegral k (G (h:ℂ)) =
        ∫ v in (0:ℝ)..1, κ v • M12CutoffActualTaylor.inverse b a q R (γ v) (h:ℂ) := by
      rw [pathIntegral_apply]
      apply intervalIntegral.integral_congr
      intro v hv
      have hv' : v∈Icc (0:ℝ) 1 := by
        simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv
      rw [integrand,clamp_of_mem v hv',hh]
      rfl
    change entryMap 0 0 (pathIntegral k (G (h:ℂ))) = E (h:ℂ)
    rw [he,hi]
    rfl
  have heq : H =ᶠ[𝓝 0] E := analytic_real_slice hH hE hreal
  have hcoeff : normalized H q = normalized E q := by
    unfold normalized
    rw [heq.iteratedDeriv_eq q]
  have hL := normalized_comp L G q hG
  have hvalue (v : PathDomain) : normalized G q v =
      M12NormalizedCauchy.taylor (M12CutoffActualTaylor.inverse b a q R (γ v.val)) q := by
    have hev : (fun w => G w v) =ᶠ[𝓝 (0:ℂ)]
        M12CutoffActualTaylor.inverse b a q R (γ v.val) := hGev.mono (fun _ h => h v)
    have hh := normalized_comp (ContinuousMap.evalCLM (R := ℂ) v : PathOp →L[ℂ] Op) G q hG
    calc
      _ = normalized (fun w => G w v) q := hh.symm
      _ = _ := by unfold normalized M12NormalizedCauchy.taylor; rw [hev.iteratedDeriv_eq q]
  have hright : normalized E q = ((∑' l,cutTerm b a t q R l:ℝ):ℂ) := by
    simpa only [normalized,scalarTaylor,smul_eq_mul,E] using actual_exponential_taylor_walk_series b a t q R
  have hleft : L (normalized G q) = contourNorm*(∫ v in (0:ℝ)..1,
      Complex.exp (((2*t:ℝ):ℂ)*γ v)*cutoffJet b a (γ v) q R q 0 0*deriv γ v) := by
    change entryMap 0 0 (pathIntegral k (normalized G q)) = _
    have hcomm : entryMap 0 0 (∫ v in (0:ℝ)..1, integrand k (normalized G q) v) =
        ∫ v in (0:ℝ)..1, entryMap 0 0 (integrand k (normalized G q) v) := by
      simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
      exact ((entryMap 0 0).integral_comp_comm (integrand_integrable k (normalized G q)).1).symm
    rw [pathIntegral_apply,hcomm,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro v hv
    have hv' : v∈Icc (0:ℝ) 1 := by
      simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hv
    rw [integrand,clamp_of_mem v hv',map_smul,hvalue,entryMap_apply,
      actual_taylor_cutoff_jet b a q R q (γ v) h0 h1 (hz v hv') le_rfl]
    change κ v * _ = _
    dsimp [κ]
    ring
  exact hleft.symm.trans (hL.symm.trans (hcoeff.trans hright))

end UniformLanczos.M12ContourTaylorTransfer
#print axioms UniformLanczos.M12ContourTaylorTransfer.normalized_comp
#print axioms UniformLanczos.M12ContourTaylorTransfer.analytic_real_slice
#print axioms UniformLanczos.M12ContourTaylorTransfer.analytic_cutoff_path
#print axioms UniformLanczos.M12ContourTaylorTransfer.real_cutoff_contour
#print axioms UniformLanczos.M12ContourTaylorTransfer.cutoff_contour_coefficient
