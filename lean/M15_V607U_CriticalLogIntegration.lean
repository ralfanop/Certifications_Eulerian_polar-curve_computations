import M15_V607U_CriticalFinitePart

/-! Integrate the actual critical spatial source at every inverse-log
cutoff. The finite part is determined by an absolutely convergent
integral. The logarithmic model is kept as an exact integral of its
frequency-independent polynomial layers. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.Threshold

theorem logLayerSum_continuousOn (Q : ℕ→ℂ[X]) (N : ℕ) :
    ContinuousOn (logLayerSum Q N) (Ioi (0:ℝ)) := by
  unfold logLayerSum
  apply continuousOn_finset_sum
  intro m hm
  have hl : ContinuousOn (fun t : ℝ => (Real.log t:ℂ)) (Ioi (0:ℝ)) :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono (fun t ht => by simpa using (mem_Ioi.mp ht).ne'))
  have he : ContinuousOn (fun t : ℝ => (Q m).eval (Real.log t:ℂ)) (Ioi (0:ℝ)) :=
    (Q m).continuous.comp_continuousOn hl
  exact he.div (Complex.continuous_ofReal.pow m).continuousOn
    (fun t ht => pow_ne_zero _ (by exact_mod_cast (mem_Ioi.mp ht).ne'))

theorem logLayerSum_clamped_continuous (Q : ℕ→ℂ[X]) (N : ℕ) :
    Continuous (fun t : ℝ => logLayerSum Q N (max 1 t)) :=
  (logLayerSum_continuousOn Q N).comp_continuous (continuous_const.max continuous_id)
    (fun _ => mem_Ioi.mpr (zero_lt_one.trans_le (le_max_left _ _)))

/-- The asymptotic error bound is made global on [1,infinity) by
bounding the scaled continuous residual on the intervening compact set. -/
theorem logLayerSum_global_bound {f : ℝ→ℂ} (hf : Continuous f) {Q : ℕ→ℂ[X]}
    (hQ : HasLogLayers f Q) (N : ℕ) :
    ∃ A : ℝ, 0≤A ∧ ∀ ell≥1,
      ‖f ell-logLayerSum Q N (max 1 ell)‖≤A/ell^N := by
  let F := fun ell : ℝ => ell^N*‖f ell-logLayerSum Q N (max 1 ell)‖
  have hF : Continuous F := (continuous_id.pow N).mul
    (hf.sub (logLayerSum_clamped_continuous Q N)).norm
  have ht : Tendsto F atTop (𝓝 0) := by
    apply (hQ N).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with ell he
    simp [F,max_eq_right he]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually_lt_const (by norm_num : (0:ℝ)<1))
  have hcomp : IsCompact (F '' Icc (1:ℝ) (max 1 T)) := isCompact_Icc.image hF
  obtain ⟨C,hC⟩ := hcomp.bddAbove
  refine ⟨max 1 C,by positivity,fun ell he => ?_⟩
  have hb : F ell≤max 1 C := by
    by_cases h : T≤ell
    · exact (hT ell h).le.trans (le_max_left _ _)
    · exact (hC ⟨ell,⟨he,(le_of_not_ge h).trans (le_max_right _ _)⟩,rfl⟩).trans (le_max_right _ _)
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le he) N)).mpr
  simpa [F,mul_comm] using hb

namespace LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem criticalMoment_log_derivative (ell : ℝ) :
    HasDerivAt (fun s : ℝ => g.spatialMoment c 1 (Real.exp s))
      (g.centralLogPotential c ell 1) ell := by
  have H := (g.spatialMoment_deriv c 1 (Real.exp ell)).scomp ell (Real.hasDerivAt_exp ell)
  apply H.congr_deriv
  unfold centralLogPotential
  rw [add_sub_cancel_right,Complex.real_smul]
  ring

theorem centralLogPotential_scalar_continuous :
    Continuous (fun ell => g.centralLogPotential c ell 1) := by
  unfold centralLogPotential
  simp only [add_sub_cancel_right]
  exact ((Complex.continuous_ofReal.comp Real.continuous_exp).pow 4).mul
    ((g.spatialPotential_continuous c).comp Real.continuous_exp)

def criticalLogPrimitive (Q : ℕ→ℂ[X]) (N : ℕ) (ell : ℝ) : ℂ :=
  ∫ t in (1:ℝ)..ell,logLayerSum Q N (max 1 t)

theorem criticalMoment_integrated_layers :
    ∃ Q : ℕ→ℂ[X], (∀ j,(Q j).natDegree≤j) ∧
      HasLogLayers (fun ell => g.centralLogPotential c ell 1) Q ∧
      ∀ N : ℕ, 2≤N → ∃ l : ℂ, ∃ A : ℝ, 0≤A ∧
        l=g.spatialMoment c 1 (Real.exp 1)+∫ t in Ioi (1:ℝ),
          g.centralLogPotential c t 1-logLayerSum Q N (max 1 t) ∧
        Tendsto (fun ell => g.spatialMoment c 1 (Real.exp ell)-criticalLogPrimitive Q N ell) atTop (𝓝 l) ∧
        ∀ ell≥1, ‖g.spatialMoment c 1 (Real.exp ell)-(criticalLogPrimitive Q N ell+l)‖≤
          A/((N-1:ℕ):ℝ)/ell^(N-1) := by
  obtain ⟨P,hP,hjet⟩ := g.centralLogPotential_jet c
  let Q := fun j => P j 1
  have hQ := hjet.scalar_layers (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl)
  refine ⟨Q,fun j => hP.1 j 1,hQ,fun N hN => ?_⟩
  obtain ⟨A,hA,hbound⟩ := logLayerSum_global_bound (g.centralLogPotential_scalar_continuous c) hQ N
  have hp : 0<N-1 := by omega
  have hb : ∀ ell≥1, ‖g.centralLogPotential c ell 1-logLayerSum Q N (max 1 ell)‖≤A/ell^((N-1)+1) := by
    simpa only [show N-1+1=N by omega] using hbound
  obtain ⟨l,hl,ht,hr⟩ := finitePart_of_derivative
    (f:=fun ell => g.spatialMoment c 1 (Real.exp ell))
    (fun ell _ => g.criticalMoment_log_derivative c ell)
    (g.centralLogPotential_scalar_continuous c).continuousOn
    (logLayerSum_clamped_continuous Q N) hA hp hb
  refine ⟨l,A,hA,hl,ht,fun ell he => (hr ell he).trans_eq ?_⟩
  rw [div_div]

end LogGeometry
end M15.Normalized.ComplexGeometry
