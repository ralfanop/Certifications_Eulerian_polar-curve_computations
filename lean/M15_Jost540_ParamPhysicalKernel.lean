import M15_Jost540_ParamFrequency
import M15_Jost540_ParamMeasure

/-! Relate the rescaled Hilbert-space operator and all its minors to the
unscaled physical Eulerian measure and the genuine q-dependent Green kernel. -/
noncomputable section
set_option maxHeartbeats 500000
open MeasureTheory Set Filter Topology Matrix ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.Parametric

variable (q : ℝ) (hq : 0 < q)
local notation "P" => frequencyProfile q hq
local notation "ν" => Eulerian.potential.measure
local notation "H" => Ltwo (Profile.measure P)

theorem frequencyWeight_at (σ : ℝ) (z : ℂ) (x : ℝ) :
    couplingWeight P σ z (q*x) = Eulerian.couplingWeight σ z x := by
  unfold couplingWeight Eulerian.couplingWeight Profile.mv Profile.mw PotentialData.mv PotentialData.mw
  rw [frequencyProfile_v_at,frequencyProfile_W_at,frequencyProfile_density,
    mul_comm q x,mul_div_cancel_right₀ _ hq.ne']
  have hd : Eulerian.v x+Eulerian.W x ≠ 0 := (Eulerian.potential.density_pos x).ne'
  change (↑(Eulerian.v x/q^2/((Eulerian.v x+Eulerian.W x)/q^2)):ℂ) -
    (σ:ℂ)*z*(↑(Eulerian.W x/q^2/((Eulerian.v x+Eulerian.W x)/q^2)):ℂ) = _
  have hv : Eulerian.v x/q^2/((Eulerian.v x+Eulerian.W x)/q^2) = Eulerian.v x/(Eulerian.v x+Eulerian.W x) := by
    field_simp [hq.ne',hd]
  have hw : Eulerian.W x/q^2/((Eulerian.v x+Eulerian.W x)/q^2) = Eulerian.W x/(Eulerian.v x+Eulerian.W x) := by
    field_simp [hq.ne',hd]
  rw [hv,hw]
  rfl

theorem frequencyOperator_physical_kernel (σ : ℝ) (z : ℂ) (f : H) :
    (fun s => frequencyOperator q hq σ z f s) =ᵐ[Profile.measure P]
      fun s => ∫ y, freeGreenQ q (s/q) y * Eulerian.physicalPotential σ z y * f (q*y) := by
  filter_upwards [concrete_pencil_kernel P σ z f] with s hs
  rw [show frequencyOperator q hq σ z f s = _ from hs]
  calc
    _ = ∫ w, freeGreen s w * physicalPotential P σ z w * f w := by
      calc
        _ = ∫ w, couplingWeight P σ z w * (freeGreen s w * f w) ∂Profile.measure P := by
          apply integral_congr_ae
          exact ae_of_all _ (fun _ => by ring)
        _ = _ := by
          rw [coupling_integral_density P]
          apply integral_congr_ae
          exact ae_of_all _ (fun w => by unfold physicalPotential; ring)
    _ = (q:ℂ) * ∫ y, freeGreen s (q*y) * physicalPotential P σ z (q*y) * f (q*y) := by
      let g : ℝ → ℂ := fun w => freeGreen s w * physicalPotential P σ z w * f w
      change (∫ w, g w) = (q:ℂ)*(∫ y, g (q*y))
      rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr hq),Complex.real_smul]
      push_cast
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp [hn]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [scaled_physicalPotential_at q hq]
      unfold freeGreenQ
      rw [mul_comm q (s/q),div_mul_cancel₀ _ hq.ne']
      have hn : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      ring

def frequencyDilation : ℝ ≃ᵐ ℝ :=
  (MeasurableEquiv.smul (Units.mk0 q hq.ne') : ℝ ≃ᵐ ℝ).symm

theorem frequencyDilation_apply (s : ℝ) : frequencyDilation q hq s = s/q := by
  change q⁻¹*s = s/q
  ring

theorem frequencyDilation_preserving :
    MeasurePreserving (frequencyDilation q hq) (Profile.measure P) (ENNReal.ofReal q⁻¹ • ν) := by
  refine ⟨(frequencyDilation q hq).measurable,?_⟩
  rw [show (frequencyDilation q hq : ℝ → ℝ) = fun s => s/q from funext (frequencyDilation_apply q hq)]
  exact frequency_measure_map q hq

theorem productMeasure_smul (n : ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    productMeasure n (c • ν) = c^n • productMeasure n ν := by
  letI : IsFiniteMeasure (c • ν) := Eulerian.potential.measure.smul_finite hc
  unfold productMeasure
  apply Measure.pi_eq
  intro S hS
  rw [Measure.smul_apply,Measure.pi_pi]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

def frequencyTupleDilation (n : ℕ) : TupleSpace n ≃ᵐ TupleSpace n :=
  MeasurableEquiv.piCongrRight (fun _ : Fin n => frequencyDilation q hq)

theorem frequencyTupleDilation_apply (n : ℕ) (s : TupleSpace n) (j : Fin n) :
    frequencyTupleDilation q hq n s j = s j/q := by
  change frequencyDilation q hq (s j) = _
  exact frequencyDilation_apply q hq _

theorem frequencyTupleDilation_preserving (n : ℕ) :
    MeasurePreserving (frequencyTupleDilation q hq n) (productMeasure n (Profile.measure P))
      (productMeasure n (ENNReal.ofReal q⁻¹ • ν)) := by
  letI := Eulerian.potential.measure.smul_finite (ENNReal.ofReal_ne_top (r := q⁻¹))
  exact measurePreserving_pi _ _ (fun _ : Fin n => frequencyDilation_preserving q hq)

def physicalWeightedMinor {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => freeGreenQ q (x i) (x j)).det * ∏ j, Eulerian.couplingWeight σ z (x j)

theorem physicalWeightedMinor_dilation {n : ℕ} (σ : ℝ) (z : ℂ) (s : TupleSpace n) :
    physicalWeightedMinor q σ z (frequencyTupleDilation q hq n s) =
      ((q:ℂ)⁻¹)^n * weightedMinor (couplingWeight P σ z) s := by
  unfold physicalWeightedMinor weightedMinor
  simp only [frequencyTupleDilation_apply]
  have hx (j : Fin n) : q*(s j/q) = s j := by rw [mul_comm q,div_mul_cancel₀ _ hq.ne']
  have hM : (Matrix.of fun i j => freeGreenQ q (s i/q) (s j/q)) =
      (q:ℂ)⁻¹ • (Matrix.of fun i j => freeGreen (s i) (s j)) := by
    ext i j
    change freeGreenQ q (s i/q) (s j/q) = (q:ℂ)⁻¹*freeGreen (s i) (s j)
    unfold freeGreenQ
    rw [hx,hx,div_eq_mul_inv,mul_comm]
  rw [hM,Matrix.det_smul,Fintype.card_fin]
  have hw (j : Fin n) : Eulerian.couplingWeight σ z (s j/q) = couplingWeight P σ z (s j) := by
    rw [← frequencyWeight_at q hq σ z (s j/q),hx]
  simp_rw [hw]
  ring

theorem frequency_full_minor_physical (n : ℕ) (σ : ℝ) (z : ℂ) :
    fullFredholmTerm n (Profile.measure P) (couplingWeight P σ z) =
      (∫ x, physicalWeightedMinor q σ z x ∂productMeasure (n+1) ν) / ((n+1).factorial:ℂ) := by
  have h := (frequencyTupleDilation_preserving q hq (n+1)).integral_comp'
    (physicalWeightedMinor q σ z)
  simp_rw [physicalWeightedMinor_dilation q hq] at h
  rw [integral_const_mul,productMeasure_smul _ _ ENNReal.ofReal_ne_top,integral_smul_measure,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (inv_nonneg.mpr hq.le),Complex.real_smul] at h
  push_cast at h
  have hn : ((q:ℂ)⁻¹)^(n+1) ≠ 0 := pow_ne_zero _ (inv_ne_zero (by exact_mod_cast hq.ne'))
  unfold fullFredholmTerm
  rw [mul_left_cancel₀ hn h]

theorem frequency_det_physical_minors (σ : ℝ) (z : ℂ) :
    frequencyDet q hq σ z = 1 + ∑' n : ℕ,
      (∫ x, physicalWeightedMinor q σ z x ∂productMeasure (n+1) ν) / ((n+1).factorial:ℂ) := by
  rw [frequencyDet_full_minors]
  simp_rw [frequency_full_minor_physical q hq]

theorem frequency_one_measure :
    Profile.measure (frequencyProfile 1 (by norm_num)) = Eulerian.potential.measure := by
  unfold Profile.measure PotentialData.measure
  congr 1
  funext x
  rw [frequencyProfile_density]
  simp [PotentialData.density]
  rfl

theorem frequency_one_det (σ : ℝ) (z : ℂ) :
    frequencyDet 1 (by norm_num) σ z = Eulerian.concreteMinorDet σ z := by
  unfold frequencyDet concreteMinorDet Eulerian.concreteMinorDet
  rw [frequency_one_measure]
  congr 1
  funext x
  simpa only [one_mul] using frequencyWeight_at 1 (by norm_num) σ z x

end M15.Jost522.Fredholm.Parametric
