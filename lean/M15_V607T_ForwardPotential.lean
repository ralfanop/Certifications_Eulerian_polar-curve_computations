import M15_V607T_ForwardLogJet
import M15_V607S_ZeroLogEquation

/-! The inward Laplace moments of the concrete Eulerian tail, including
the entire interval down to the center. The arrays are absolute, unique,
and independently defined for each radial exponent. -/
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem centralPotential_eventually_eq :
    ∀ᶠ ell in atTop, g.centralLogPotential c ell 1 =
      actualLogProfile g.hk n (relativeSource g.hk n c 0) ell := by
  obtain ⟨T,hT,hr⟩ := strip_regular_right_estimates g.hk g.hn 0
  have hU : Tendsto g.generator.U atTop atTop := g.generator.distanceIso.symm.tendsto_atTop
  have hUL : Tendsto (fun ell => g.generator.U (Real.exp ell)) atTop atTop := hU.comp Real.tendsto_exp_atTop
  filter_upwards [hUL.eventually (eventually_ge_atTop T)] with ell he
  let u := g.generator.U (Real.exp ell)
  have hu : T≤u := he
  have hu0 : 0<u := hT.trans_le hu
  have ho : (u:ℂ)∈outer k n := lt_of_lt_of_le (by norm_num)
    (hr u (by simpa using hu) (by simp : |(0:ℝ)|≤0)).2.1
  have hD : (g.generator.D u:ℂ)≠0 := by exact_mod_cast (g.generator.D_pos u).ne'
  have hV := g.basis_potential_real c u
  change P k n c (u:ℂ)=Parametric.physicalPotential g.generator.scatteringProfile 1 c (g.generator.distance u) at hV
  symm
  unfold actualLogProfile relativeSource relativeJacobian centralLogPotential
  rw [add_sub_cancel_right]
  change (g.generator.distance u:ℂ)^4*(P k n c (shifted 0 u)*(Jplus k n (shifted 0 u)/(g.generator.D u:ℂ)))=_
  simp only [shifted,Complex.ofReal_zero,zero_mul,add_zero]
  have hJ : Jplus k n (u:ℂ)=(g.generator.D u:ℂ) := Jplus_real k g.hk.le n hu0 ho
  rw [hJ,div_self hD,mul_one,hV]
  change (g.generator.distance (g.generator.U (Real.exp ell)):ℂ)^4 *
    g.spatialPotential c (g.generator.distance (g.generator.U (Real.exp ell)))=_
  rw [g.generator.distance_U]

theorem centralPotential_flat :
    ∃ F : ℝ×ℝ→ℂ, AnalyticAt ℝ F 0 ∧
      ∀ N : ℕ, Tendsto (fun ell : ℝ => ell^N*‖g.centralLogPotential c ell 1-F (logInputs ell)‖) atTop (𝓝 0) := by
  have hF := sheetSourceRatioGerm_analytic g.hk g.hn c 0
  let F := fun p => sheetSourceRatioGerm k n c 0 (inverseLogParam k n p)
  have hG : AnalyticAt ℝ F 0 :=
    (show AnalyticAt ℝ (sheetSourceRatioGerm k n c 0) (inverseLogParam k n 0) by
      simpa [inverseLogParam,inverseGeneratorGerm_zero] using hF).comp (inverseGeneratorGerm_analytic _ _ _)
  refine ⟨F,hG,fun N => ?_⟩
  apply (actualLogProfile_flat g.hk g.hn hF (relativeSource_flat g.hk g.hn c (phase_zero k n)) N).congr'
  filter_upwards [g.centralPotential_eventually_eq c] with ell he
  rw [he]

def forwardPotential (ell s : ℝ) : ℂ := g.centralLogPotential c (ell+1-s) 1

theorem forwardPotential_cont (ell : ℝ) : Continuous (g.forwardPotential c ell) := by
  have h : Continuous (fun s : ℝ => Real.exp (ell+1-s+1-1)) := by fun_prop
  exact ((Complex.continuous_ofReal.comp h).pow 4).mul ((g.spatialPotential_continuous c).comp h)

theorem forwardPotential_jet :
    ∃ Q : ℕ→ℝ→ℂ[X], JetAdmissible (Ici (1:ℝ)) id Q ∧
      HasWeightedLogJet (Ici (1:ℝ)) id (g.forwardPotential c) Q := by
  obtain ⟨F,hF,hflat⟩ := g.centralPotential_flat c
  obtain ⟨M,hM,hb⟩ := g.centralLogPotential_bound c
  exact reverse_translated_weighted_jet (f:=fun ell => g.centralLogPotential c ell 1) (F:=F) hF hflat hM (fun ell => hb ell 1)

def forwardPotentialMoment (a ell : ℝ) : ℂ :=
  backwardLaplace a (g.forwardPotential c ell) 1

theorem forwardPotentialMoment_integral (a ell : ℝ) :
    g.forwardPotentialMoment c a ell =
      ∫ s in Ioi (1:ℝ),(Real.exp (a*(1-s)):ℂ)*g.centralLogPotential c (ell+1-s) 1 :=
  backwardLaplace_eq a _ 1

theorem forwardPotentialMoment_layers {a : ℝ} (ha : 1≤a) :
    ∃ Q : ℕ→ℂ[X], (∀ m,(Q m).natDegree≤m) ∧
      HasLogLayers (g.forwardPotentialMoment c a) Q := by
  obtain ⟨Q,hQ,h⟩ := g.forwardPotential_jet c
  have hj := backwardLogJet_admissible ha hQ
  have ht := backwardLogJet_transfer ha hQ h (Eventually.of_forall fun ell => (g.forwardPotential_cont c ell).stronglyMeasurable)
  exact ⟨fun m => backwardLogJet a Q m 1,fun m => hj.1 m 1,
    ht.scalar_layers (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl)⟩

end M15.Normalized.ComplexGeometry.LogGeometry
