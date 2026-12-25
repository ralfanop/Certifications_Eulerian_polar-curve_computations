import M15_V574D_SignedJost

/-! The signed determinant equals the full integrated minor expansion with
the actual outgoing free Green function, not a formal sign substitution. -/
noncomputable section
set_option maxHeartbeats 1500000
open MeasureTheory Filter Topology Matrix
open scoped ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric.General

def signedGreen (q x y : ℝ) : ℂ :=
  Complex.I/(2*(q:ℂ))*Complex.exp (Complex.I*(q:ℂ)*(|x-y|:ℝ))

theorem positive_signedGreen (q : ℝ) (hq : 0 < q) (x y : ℝ) :
    signedGreen q x y = freeGreenQ q x y := by
  unfold signedGreen freeGreenQ freeGreen waveKernel
  rw [← mul_sub,abs_mul,abs_of_pos hq,Complex.ofReal_mul]
  have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [show Complex.I*(q:ℂ)*(↑|x-y|:ℂ) = Complex.I*((q:ℂ)*↑|x-y|) by ring]
  field_simp

theorem signedGreen_neg (q x y : ℝ) : signedGreen (-q) x y = conj (signedGreen q x y) := by
  unfold signedGreen
  rw [map_mul,map_div₀,← Complex.exp_conj]
  simp only [map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg]
  congr 1
  · rw [mul_neg,div_neg,neg_div]
  · congr 1
    ring

variable (base : Profile)

theorem couplingWeight_conj (σ : ℝ) (z : ℂ) (x : ℝ) :
    conj (couplingWeight base σ (conj z) x) = couplingWeight base σ z x := by
  simp [couplingWeight]

def signedPhysicalMinor (q : ℝ) {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => signedGreen q (x i) (x j)).det * ∏ j, couplingWeight base σ z (x j)

theorem signedPhysicalMinor_pos (q : ℝ) (hq : 0 < q) {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) :
    signedPhysicalMinor base q σ z x = general_physicalWeightedMinor base q σ z x := by
  unfold signedPhysicalMinor general_physicalWeightedMinor
  simp_rw [positive_signedGreen q hq]

theorem signedPhysicalMinor_neg (q : ℝ) {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) :
    signedPhysicalMinor base (-q) σ z x = conj (signedPhysicalMinor base q σ (conj z) x) := by
  unfold signedPhysicalMinor
  rw [map_mul,map_prod, (starRingEnd ℂ).map_det]
  simp_rw [couplingWeight_conj]
  congr 1
  congr 1
  ext i j
  exact signedGreen_neg q _ _

def signedMinorTerm (q : ℝ) (σ : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (∫ x, signedPhysicalMinor base q σ z x ∂productMeasure (n+1) base.measure) / ((n+1).factorial:ℂ)

theorem signedMinorTerm_neg (q : ℝ) (σ : ℝ) (z : ℂ) (n : ℕ) :
    signedMinorTerm base (-q) σ z n = conj (signedMinorTerm base q σ (conj z) n) := by
  unfold signedMinorTerm
  rw [map_div₀,map_natCast]
  congr 1
  simp_rw [signedPhysicalMinor_neg]
  exact integral_conj

theorem signedDet_full_minors (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    signedDet base q hq σ z = 1+∑' n : ℕ, signedMinorTerm base q σ z n := by
  by_cases hp : 0 < q
  · rw [signedDet,dif_pos hp,general_frequency_det_physical_minors]
    simp_rw [signedMinorTerm,signedPhysicalMinor_pos base q hp]
  · rw [signedDet,dif_neg hp,general_frequency_det_physical_minors,map_add,map_one,Complex.conj_tsum]
    congr 1
    apply tsum_congr
    intro n
    have he : signedMinorTerm base (-(-q)) σ z n =
        conj (signedMinorTerm base (-q) σ (conj z) n) := signedMinorTerm_neg base (-q) σ z n
    rw [neg_neg] at he
    have ht' : signedMinorTerm base (-q) σ (conj z) n =
        (∫ x, general_physicalWeightedMinor base (-q) σ (conj z) x ∂productMeasure (n+1) base.measure) / ((n+1).factorial:ℂ) := by
      unfold signedMinorTerm
      simp_rw [signedPhysicalMinor_pos base (-q) (neg_frequency_pos q hq hp)]
    rw [ht'] at he
    exact he.symm

theorem signedMinorTerm_norm_summable (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖signedMinorTerm base q σ z n‖) := by
  by_cases hp : 0 < q
  · have h := generalFrequencyDet_norm_summable base q hp σ z
    simp_rw [general_frequency_full_minor_physical base q hp] at h
    simpa only [signedMinorTerm,signedPhysicalMinor_pos base q hp] using h
  · have hh := generalFrequencyDet_norm_summable base (-q) (neg_frequency_pos q hq hp) σ (conj z)
    simp_rw [general_frequency_full_minor_physical base (-q) (neg_frequency_pos q hq hp)] at hh
    have ht : (fun n => ‖signedMinorTerm base q σ z n‖) =
        fun n => ‖signedMinorTerm base (-q) σ (conj z) n‖ := by
      funext n
      have h := signedMinorTerm_neg base (-q) σ z n
      rw [neg_neg] at h
      rw [h,Complex.norm_conj]
    rw [ht]
    simpa only [signedMinorTerm,signedPhysicalMinor_pos base (-q) (neg_frequency_pos q hq hp)] using hh

theorem signedWronskian_full_minors (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) (x : ℝ) :
    signedWronskian base q hq σ z x =
      2*Complex.I*(q:ℂ)*(1+∑' n : ℕ, signedMinorTerm base q σ z n) := by
  rw [signedWronskian_identity,signedDet_full_minors]

end M15.Jost522.Fredholm.Parametric.General
