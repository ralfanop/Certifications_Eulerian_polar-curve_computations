import M15_V607R_ActualPhaseJet
import M15_V607R_NonlinearCausalJets

/-! Absolute nonlinear logarithmic coefficient arrays for the actual scaled
outer Volterra equation, on each deck translate. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Threshold M15.VolterraCoefficients M15.VolterraRemainder

def logPhase {k : ℝ} (hk : 0<k) (n : ℕ) (y ell : ℝ) (z : ℝ×ℝ) : ℂ :=
  (Real.exp (z.2-z.1):ℂ)*sheetScaledPhase hk n y (logarithmicRayPoint hk n ell) z.1 z.2

def logKernelFactor (z : ℝ×ℝ) : ℂ :=
  ((fixedScale z.1:ℂ)/(fixedScale z.2:ℂ))^3*fixedWeight z.2

def logKernel {k : ℝ} (hk : 0<k) (n : ℕ) (y ell : ℝ) (z : ℝ×ℝ) : ℂ :=
  logPhase hk n y ell z*logKernelFactor z*sheetScaledJacobian hk n y (logarithmicRayPoint hk n ell) z.2

def logSourceIntegrand {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y ell : ℝ) (z : ℝ×ℝ) : ℂ :=
  (logPhase hk n y ell z*fixedDensity z.2)*sheetScaledPotential hk n c y (logarithmicRayPoint hk n ell) z.2

def logSource {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y ell s : ℝ) : ℂ :=
  (fixedScale s:ℂ)^3*dampedCausalIntegral (logSourceIntegrand hk n c y ell) s

theorem logKernelFactor_bound : WeightedLogBound causalDomain Prod.snd (fun _ => logKernelFactor) 0 := by
  apply weightedBound_of_constant (C:=1) (p:=0) zero_le_one
  intro z hz
  rw [logKernelFactor,norm_mul,norm_pow,norm_div,fixedWeight,norm_div,norm_neg,norm_one,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (fixedScale_pos z.1).le,
    Real.norm_of_nonneg (fixedScale_pos z.2).le,pow_zero,mul_one]
  apply mul_le_one₀
  · apply pow_le_one₀ (div_nonneg (fixedScale_pos z.1).le (fixedScale_pos z.2).le)
    exact (div_le_one (fixedScale_pos z.2)).mpr (max_le_max_left _ hz.2.le)
  · exact div_nonneg zero_le_one (pow_nonneg (fixedScale_pos z.2).le _)
  · apply (div_le_one (pow_pos (fixedScale_pos z.2) _)).mpr
    exact one_le_pow₀ (le_max_left _ _)

theorem logKernelFactor_meas : StronglyMeasurable logKernelFactor :=
  (((Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_fst)).measurable.div
    (Complex.continuous_ofReal.comp (fixedScale_cont.comp continuous_snd)).measurable).stronglyMeasurable.pow 3).mul
    (fixedWeight_meas.measurable.comp measurable_snd).stronglyMeasurable

theorem logDensity_bound : WeightedLogBound causalDomain Prod.snd (fun _ z => fixedDensity z.2) 0 := by
  apply weightedBound_of_constant (C:=1) (p:=0) zero_le_one
  intro z hz
  rw [fixedDensity,norm_div,norm_one,norm_pow,Complex.norm_real,Real.norm_of_nonneg (fixedScale_pos z.2).le,pow_zero,mul_one]
  exact (div_le_one (pow_pos (fixedScale_pos z.2) _)).mpr (one_le_pow₀ (le_max_left _ _))

theorem logSourceScale_bound : WeightedLogBound (Ici (1:ℝ)) id (fun _ s => (fixedScale s:ℂ)^3) 0 := by
  apply weightedBound_of_constant (C:=1) (p:=3) zero_le_one
  intro s hs
  simp [norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans (show 1≤s from hs)),fixedScale_eq hs]

theorem phase_damp_cancel {k : ℝ} (hk : 0<k) (n : ℕ) (y ell s v : ℝ) :
    (Real.exp (s-v):ℂ)*logPhase hk n y ell (s,v)=
      sheetScaledPhase hk n y (logarithmicRayPoint hk n ell) s v := by
  unfold logPhase
  rw [← mul_assoc,← Complex.ofReal_mul,← Real.exp_add,show s-v+(v-s)=0 by ring,Real.exp_zero,Complex.ofReal_one,one_mul]

theorem logSource_eq {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y ell s : ℝ) (hs : 1≤s) :
    logSource hk n c y ell s=sheetScaledSource hk n c y (logarithmicRayPoint hk n ell) s := by
  unfold logSource sheetScaledSource
  congr 1
  unfold dampedCausalIntegral applyKernel
  let f := fun v => sheetScaledPhase hk n y (logarithmicRayPoint hk n ell) s v*
    (fixedDensity v*sheetScaledPotential hk n c y (logarithmicRayPoint hk n ell) v)
  have hf : f=(Ioi s).indicator f := by
    funext v
    by_cases h : s<v
    · simp [h]
    · simp [f,sheetScaledPhase,h]
  change (∫ v in Ioi s,dampedIntegrand (logSourceIntegrand hk n c y ell) s v)=∫ v in Ioi (1:ℝ),f v
  rw [hf,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hs)]
  apply integral_congr_ae
  filter_upwards with v
  simp only [dampedIntegrand,logSourceIntegrand]
  rw [← mul_assoc,← mul_assoc,phase_damp_cancel]
  simp [f,mul_assoc]

theorem logRadial_eq {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (y ell : ℝ)
    (i : ℕ) (s : ℝ) (hs : 1≤s) :
    causalRadial (logKernel hk n y) (logSource hk n c y) i ell s=
      sheetRadialCoefficient hk n c y (logarithmicRayPoint hk n ell) i s := by
  induction i using Nat.strong_induction_on generalizing s with
  | h i ih =>
    cases i with
    | zero => rw [causalRadial,sheetRadialCoefficient,radialCoefficient_zero,logSource_eq hk n c y ell s hs]
    | succ j =>
      rw [causalRadial,sheetRadialCoefficient,radialCoefficient_succ]
      unfold dampedCausalIntegral applyKernel
      let x := logarithmicRayPoint hk n ell
      let f := fun v => sheetScaledKernel hk n y x s v*(sheetScaledWeight hk n y x v*
        ∑ ij ∈ Finset.antidiagonal j,sheetRadialCoefficient hk n c y x ij.1 v*sheetRadialCoefficient hk n c y x ij.2 v)
      have hf : f=(Ioi s).indicator f := by
        funext v
        by_cases h : s<v
        · simp [h]
        · simp [f,sheetScaledKernel,sheetScaledPhase,h]
      change (∫ v in Ioi s,_) = ∫ v in Ioi (1:ℝ),f v
      rw [hf,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_left.mpr (Ioi_subset_Ioi hs)]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv' := hs.trans (le_of_lt hv)
      simp only [dampedIntegrand,logKernel,logKernelFactor]
      rw [← mul_assoc,← mul_assoc,← mul_assoc,phase_damp_cancel]
      have he : (∑ i : Fin (j+1),causalRadial (logKernel hk n y) (logSource hk n c y) i.val ell v*
          causalRadial (logKernel hk n y) (logSource hk n c y) (j-i.val) ell v)=
          ∑ ij ∈ Finset.antidiagonal j,sheetRadialCoefficient hk n c y x ij.1 v*sheetRadialCoefficient hk n c y x ij.2 v := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,← Fin.sum_univ_eq_sum_range]
        apply Finset.sum_congr rfl
        intro i hi
        have h1 := ih i.val i.isLt v hv'
        have h2 := ih (j-i.val) (by omega) v hv'
        rw [h1,h2]
      rw [he]
      simp [f,sheetScaledKernel,sheetScaledWeight,mul_assoc,x]

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)
include m

theorem logPhase_meas :
    ∀ᶠ ell in atTop, StronglyMeasurable (logPhase g.hk n (turnShift k n j) ell) := by
  filter_upwards [(logarithmicRayPoint_tendsto g.hk n).eventually (eventually_gt_atTop m.cutoff)] with ell hc
  exact ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_snd.sub continuous_fst))).stronglyMeasurable).mul
    ((m.ray hc).sheetScaledPhase_regular (hk:=g.hk) (m.pos_of_cutoff hc) (m.ray_R_lt hc).le).1

theorem actualRadial_absolute_jets :
    ∃ Q : ℕ→ℕ→ℝ→ℂ[X], ∀ i,
      JetAdmissible (Ici (1:ℝ)) id (Q i) ∧
      HasWeightedLogJet (Ici (1:ℝ)) id
        (fun ell s => sheetRadialCoefficient g.hk n c (turnShift k n j)
          (logarithmicRayPoint g.hk n ell) i s) (Q i) := by
  let y := turnShift k n j
  have hy := phase_turnShift g.hk g.hn j
  obtain ⟨F,hFA,hF⟩ := m.sheetLogPhase_jet
  obtain ⟨J,hJA,hJ⟩ := actual_relativeJacobian_jet g.hk g.hn hy
  obtain ⟨P,hPA,hP⟩ := actual_relativeSource_jet g.hk g.hn c hy
  have hJ' : HasWeightedLogJet (Ici (1:ℝ)) id
      (fun ell v => sheetScaledJacobian g.hk n y (logarithmicRayPoint g.hk n ell) v) J := by
    intro N
    exact (hJ N).congrOn (Eventually.of_forall fun ell v hv => by dsimp only; rw [sheetLogJacobian_eq g.hk n y ell v hv])
  have hP' : HasWeightedLogJet (Ici (1:ℝ)) id
      (fun ell v => sheetScaledPotential g.hk n c y (logarithmicRayPoint g.hk n ell) v) P := by
    intro N
    exact (hP N).congrOn (Eventually.of_forall fun ell v hv => by dsimp only; rw [sheetLogSource_eq g.hk n c y ell v hv])
  have hsnd (z : ℝ×ℝ) (hz : z∈causalDomain) : z.2∈Ici (1:ℝ) := causalWeight_ge z hz
  have hw (z : ℝ×ℝ) (hz : z∈causalDomain) : 0 ≤ z.2 ∧ z.2 ≤ z.2 :=
    ⟨zero_le_one.trans (causalWeight_ge z hz),le_rfl⟩
  have hK := (hF.scale causalWeight_ge logKernelFactor_bound).mul causalWeight_ge (hJ'.pullback Prod.snd hsnd hw)
  have hKA := (hFA.scale causalWeight_ge logKernelFactor_meas logKernelFactor_bound).mul causalWeight_ge
    (hJA.pullback Prod.snd measurable_snd hsnd hw)
  have hS := (hF.scale causalWeight_ge logDensity_bound).mul causalWeight_ge (hP'.pullback Prod.snd hsnd hw)
  have hSA := (hFA.scale causalWeight_ge (fixedDensity_meas.measurable.comp measurable_snd).stronglyMeasurable logDensity_bound).mul
    causalWeight_ge (hPA.pullback Prod.snd measurable_snd hsnd hw)
  have hmK : ∀ᶠ ell in atTop, StronglyMeasurable (logKernel g.hk n y ell) := by
    filter_upwards [m.logPhase_meas,(logarithmicRayPoint_tendsto g.hk n).eventually (eventually_gt_atTop m.cutoff)] with ell hf hc
    exact (hf.mul logKernelFactor_meas).mul
      (((m.ray hc).sheetScaledJacobian_cont (hk:=g.hk) (m.pos_of_cutoff hc) (m.ray_R_lt hc).le).measurable.comp measurable_snd).stronglyMeasurable
  have hmS : ∀ᶠ ell in atTop, StronglyMeasurable (logSourceIntegrand g.hk n c y ell) := by
    filter_upwards [m.logPhase_meas,(logarithmicRayPoint_tendsto g.hk n).eventually (eventually_gt_atTop m.cutoff)] with ell hf hc
    exact (hf.mul (fixedDensity_meas.measurable.comp measurable_snd).stronglyMeasurable).mul
      (((m.ray hc).sheetScaledProfiles_meas (hk:=g.hk) (m.pos_of_cutoff hc) (m.ray_R_lt hc).le).2.measurable.comp measurable_snd).stronglyMeasurable
  let T := logJetProduct (scaleLogJet logKernelFactor F) (fun m z => J m z.2)
  let U := logJetProduct (scaleLogJet (fun z => fixedDensity z.2) F) (fun m z => P m z.2)
  have hKT : HasWeightedLogJet causalDomain Prod.snd (logKernel g.hk n y) T := by
    intro N
    exact (hK N).congrOn (Eventually.of_forall fun ell z hz => by simp [logKernel,logPhase,mul_comm,mul_left_comm,y,T])
  have hSU : HasWeightedLogJet causalDomain Prod.snd (logSourceIntegrand g.hk n c y) U := by
    intro N
    exact (hS N).congrOn (Eventually.of_forall fun ell z hz => by simp [logSourceIntegrand,logPhase,mul_comm,mul_left_comm,y,U])
  have hscale := ((Complex.continuous_ofReal.comp fixedScale_cont).pow 3).stronglyMeasurable
  let V := scaleLogJet (fun s => (fixedScale s:ℂ)^3) (integralLogJet U)
  have hBV : HasWeightedLogJet (Ici (1:ℝ)) id (logSource g.hk n c y) V :=
    (hSU.causalIntegration hSA hmS).scale (fun _ hv => hv) logSourceScale_bound
  have hVA : JetAdmissible (Ici (1:ℝ)) id V :=
    (integralLogJet_admissible hSA).scale (fun _ hv => hv) hscale logSourceScale_bound
  have hmB : ∀ᶠ ell in atTop, StronglyMeasurable (logSource g.hk n c y ell) :=
    hmS.mono fun ell hm => hscale.mul (dampedCausalIntegral_meas hm)
  refine ⟨causalRadialJet T V,fun i => ?_⟩
  obtain ⟨ha,hb⟩ := causalRadial_all_orders hKT hKA hBV hVA hmK hmB i
  refine ⟨ha,fun N => (hb N).congrOn (Eventually.of_forall fun ell s hs => ?_)⟩
  rw [logRadial_eq g.hk n c y ell i s hs]

theorem actualRadial_unique_layers (i : ℕ) {s : ℝ} (hs : 1≤s) :
    ∃! A : ℕ→ℂ[X], (∀ l,(A l).natDegree≤l) ∧ HasLogLayers
      (fun ell => sheetRadialCoefficient g.hk n c (turnShift k n j)
        (logarithmicRayPoint g.hk n ell) i s) A := by
  obtain ⟨Q,hQ⟩ := m.actualRadial_absolute_jets
  exact ⟨fun l => Q i l s,⟨fun l => (hQ i).1.1 l s,(hQ i).2.scalar_layers hs⟩,
    fun A hA => logLayers_unique hA.2 ((hQ i).2.scalar_layers hs)⟩

end MovingFamily
end M15.Normalized.ComplexGeometry
