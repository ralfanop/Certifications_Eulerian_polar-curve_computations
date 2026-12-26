import M15_V607E_ActualRiccati

noncomputable section
set_option maxHeartbeats 400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.RayData
open M15.VolterraRemainder
variable {k : ℝ} {n : ℕ} {c q : ℂ} {y : ℝ} (d : RayData k n c y q)

def causalPhase (t u : ℝ) : ℂ := if t < u then d.riccatiPhase t u else 0

theorem causalPhase_meas : StronglyMeasurable (fun p : ℝ × ℝ => d.causalPhase p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => d.riccatiPhase p.1 p.2) := by
    unfold riccatiPhase
    exact (continuous_const.mul ((d.coordinate_cont.comp continuous_snd).sub
      (d.coordinate_cont.comp continuous_fst))).cexp
  exact h.stronglyMeasurable.indicator (measurableSet_lt measurable_fst measurable_snd)

theorem causalPhase_norm (t u : ℝ) : ‖d.causalPhase t u‖ ≤ 1 := by
  by_cases h : t < u
  · rw [causalPhase,if_pos h]; exact d.riccatiPhase_bound t u h.le
  · simp [causalPhase,h]

/-- The actual logarithmic derivative, scaled by an increasing positive
distance weight. For the concrete moving ray take rho(t)=D(max x t). -/
def scaledRiccati (rho : ℝ → ℝ) : ℝ → ℂ :=
  fun t => (rho t:ℂ)^3*d.riccati t

def riccatiKernel (rho : ℝ → ℝ) (t u : ℝ) : ℂ :=
  d.causalPhase t u * ((rho t:ℂ)/(rho u:ℂ))^3

def riccatiWeight (rho : ℝ → ℝ) (u : ℝ) : ℂ :=
  -d.jac u/(rho u:ℂ)^3

def riccatiBase (x : ℝ) (rho : ℝ → ℝ) (t : ℝ) : ℂ :=
  (rho t:ℂ)^3*applyKernel (volume.restrict (Ioi x)) d.causalPhase d.weight (fun _ => 1) t

theorem scaledRiccati_meas (rho : ℝ → ℝ) (hr : Continuous rho) :
    StronglyMeasurable (d.scaledRiccati rho) :=
  ((Complex.continuous_ofReal.comp hr).pow 3).stronglyMeasurable.mul
    (d.modTail_cont.measurable.div d.normalizedJost_meas.measurable).stronglyMeasurable

theorem riccatiKernel_meas (rho : ℝ → ℝ) (hr : Continuous rho) :
    StronglyMeasurable (fun p : ℝ × ℝ => d.riccatiKernel rho p.1 p.2) := by
  exact d.causalPhase_meas.mul
    (((Complex.continuous_ofReal.comp (hr.comp continuous_fst)).measurable.div
      (Complex.continuous_ofReal.comp (hr.comp continuous_snd)).measurable).stronglyMeasurable.pow 3)

theorem riccatiKernel_norm (rho : ℝ → ℝ) (hr : ∀ t, 0 < rho t) (hm : Monotone rho)
    (t u : ℝ) : ‖d.riccatiKernel rho t u‖ ≤ 1 := by
  by_cases h : t < u
  · rw [riccatiKernel,norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (hr t).le,Real.norm_of_nonneg (hr u).le]
    have hh : rho t/rho u ≤ 1 := (div_le_one (hr u)).mpr (hm h.le)
    exact (mul_le_mul (d.causalPhase_norm t u)
      (pow_le_pow_left₀ (div_nonneg (hr t).le (hr u).le) hh 3) (pow_nonneg (div_nonneg (hr t).le (hr u).le) _) zero_le_one).trans_eq (by norm_num)
  · simp [riccatiKernel,causalPhase,h]

theorem riccatiWeight_meas (rho : ℝ → ℝ) (hr : Continuous rho) :
    StronglyMeasurable (d.riccatiWeight rho) := by
  have hJ : Continuous d.jac := rayJac_cont k n y d.R (fun _ hz => d.ray_outer hz)
  exact (hJ.measurable.neg.div ((Complex.continuous_ofReal.comp hr).measurable.pow_const 3)).stronglyMeasurable

theorem riccatiBase_meas (x : ℝ) (rho : ℝ → ℝ) (hr : Continuous rho) :
    StronglyMeasurable (d.riccatiBase x rho) :=
  ((Complex.continuous_ofReal.comp hr).pow 3).stronglyMeasurable.mul
    (applyKernel_meas _ _ _ _ d.causalPhase_meas d.weight_cont.stronglyMeasurable stronglyMeasurable_const)

theorem causalPhase_apply_restrict {x t : ℝ} (ht : x ≤ t) (w f : ℝ → ℂ) :
    applyKernel (volume.restrict (Ioi x)) d.causalPhase w f t =
      ∫ u in Ioi t, d.riccatiPhase t u*(w u*f u) := by
  unfold applyKernel
  have he : (fun u => d.causalPhase t u*(w u*f u)) =
      (Ioi t).indicator (fun u => d.riccatiPhase t u*(w u*f u)) := by
    funext u
    by_cases h : t < u
    · simp [causalPhase,h,show u ∈ Ioi t from h]
    · simp [causalPhase,h,show u ∉ Ioi t from h]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi ht)]

theorem riccatiKernel_apply_restrict {x t : ℝ} (ht : x ≤ t) (rho : ℝ → ℝ) (w f : ℝ → ℂ) :
    applyKernel (volume.restrict (Ioi x)) (d.riccatiKernel rho) w f t =
      ∫ u in Ioi t, (d.riccatiPhase t u*((rho t:ℂ)/(rho u:ℂ))^3)*(w u*f u) := by
  unfold applyKernel
  have he : (fun u => d.riccatiKernel rho t u*(w u*f u)) =
      (Ioi t).indicator (fun u => (d.riccatiPhase t u*((rho t:ℂ)/(rho u:ℂ))^3)*(w u*f u)) := by
    funext u
    by_cases h : t < u
    · simp [riccatiKernel,causalPhase,h,show u ∈ Ioi t from h]
    · simp [riccatiKernel,causalPhase,h,show u ∉ Ioi t from h]
  rw [he,integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Ioi_subset_Ioi ht)]

/-- The genuine normalized Riccati equation in the integrable-weight
form. Boundedness of the scaled solution and integrability of its
quadratic weight suffice for absolute convergence of the improper
integral established in ActualRiccati. -/
theorem scaledRiccati_equation {x : ℝ} (hx : d.R < x)
    (hzero : ∀ t ≥ x, d.normalizedJost t ≠ 0)
    (rho : ℝ → ℝ) (hr : Continuous rho) (hpos : ∀ t, 0 < rho t)
    (hmono : Monotone rho)
    (hw : IntegrableOn (d.riccatiWeight rho) (Ioi x))
    {R : ℝ} (_hR : 0 ≤ R) (hb : ∀ t ≥ x, ‖d.scaledRiccati rho t‖ ≤ R)
    (t : ℝ) (ht : x ≤ t) :
    d.scaledRiccati rho t = d.riccatiBase x rho t+
      applyKernel (volume.restrict (Ioi x)) (d.riccatiKernel rho) (d.riccatiWeight rho)
        (fun u => d.scaledRiccati rho u^2) t := by
  let a : ℂ := (rho t:ℂ)^3
  have ha : a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (hpos t).ne')
  let μ := volume.restrict (Ioi t)
  have hwi : Integrable d.weight μ :=
    (d.physicalMass_integrable.mono_set (Ioi_subset_Ioi (hx.le.trans ht))).mono'
      d.weight_cont.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)
  have hb2 : ∀ᵐ u ∂μ, ‖(d.scaledRiccati rho u)^2‖ ≤ R^2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb u (ht.trans (show t < u from hu).le)) _
  have hquad : Integrable (fun u => d.riccatiKernel rho t u*
      (d.riccatiWeight rho u*d.scaledRiccati rho u^2)) μ :=
    kernel_integrable μ (d.riccatiKernel rho) (d.riccatiWeight rho)
      (fun u => (d.scaledRiccati rho u)^2) (d.riccatiKernel_meas rho hr)
      (d.riccatiKernel_norm rho hpos hmono) (hw.mono_set (Ioi_subset_Ioi ht))
      ((d.scaledRiccati_meas rho hr).pow 2) (E:=R^2) (by positivity) hb2 t
  have hlin : Integrable (fun u => d.causalPhase t u*d.weight u) μ := by
    simpa only [mul_one] using
      kernel_integrable μ d.causalPhase d.weight (fun _ => 1) d.causalPhase_meas
        d.causalPhase_norm hwi stronglyMeasurable_const (E:=1) (by norm_num) (by simp) t
  let F := fun u => d.riccatiPhase t u*(d.weight u-d.jac u*d.riccati u^2)
  have he (u : ℝ) (hu : t < u) :
      a*F u = a*(d.causalPhase t u*d.weight u)+
        d.riccatiKernel rho t u*(d.riccatiWeight rho u*d.scaledRiccati rho u^2) := by
    have hru : (rho u:ℂ) ≠ 0 := by exact_mod_cast (hpos u).ne'
    simp only [a,F,riccatiKernel,riccatiWeight,scaledRiccati,causalPhase,if_pos hu]
    field_simp [hru]
    <;> ring
  have hi : Integrable F μ := by
    have hh := ((hlin.const_mul a).add hquad).const_mul a⁻¹
    apply hh.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    change a⁻¹*(a*(d.causalPhase t u*d.weight u)+
        d.riccatiKernel rho t u*(d.riccatiWeight rho u*d.scaledRiccati rho u^2))=F u
    rw [← he u hu,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  have hlim := intervalIntegral_tendsto_integral_Ioi t hi tendsto_id
  have hval : (∫ u in Ioi t, F u) = d.riccati t :=
    tendsto_nhds_unique hlim (d.riccati_improper_volterra (hx.trans_le ht)
      (fun u hu => hzero u (ht.trans hu)))
  change a*d.riccati t = _
  rw [← hval,← integral_const_mul]
  have hsum : (∫ u in Ioi t, a*F u) =
      (∫ u in Ioi t, a*(d.causalPhase t u*d.weight u))+
      ∫ u in Ioi t, d.riccatiKernel rho t u*(d.riccatiWeight rho u*d.scaledRiccati rho u^2) := by
    rw [← integral_add (hlin.const_mul a) hquad]
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => he u hu)
  rw [hsum,integral_const_mul,riccatiBase,causalPhase_apply_restrict d ht,
    riccatiKernel_apply_restrict d ht]
  congr 1
  · congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => by simp [causalPhase,show t < u from hu])
  · exact setIntegral_congr_fun measurableSet_Ioi (fun u hu => by simp [riccatiKernel,causalPhase,show t < u from hu])

/-- All orders for the actual quadratic Volterra equation in the scaled
logarithmic derivative. A controls the true L1 nonlinear weight. -/
theorem scaledRiccati_picard_error {x : ℝ} (hx : d.R < x)
    (hzero : ∀ t ≥ x, d.normalizedJost t ≠ 0)
    (rho : ℝ → ℝ) (hr : Continuous rho) (hpos : ∀ t, 0 < rho t) (hmono : Monotone rho)
    (hw : IntegrableOn (d.riccatiWeight rho) (Ioi x))
    {R A : ℝ} (hR : 0 ≤ R) (hA : 0 ≤ A) (hsmall : A*R ≤ 1/2)
    (hm : (∫ u in Ioi x, ‖d.riccatiWeight rho u‖) ≤ A)
    (hb : ∀ t ≥ x, ‖d.scaledRiccati rho t‖ ≤ R)
    (hbase : ∀ t ≥ x, ‖d.riccatiBase x rho t‖ ≤ R/2) (N : ℕ) :
    ∀ t ≥ x, ‖d.scaledRiccati rho t -
        quadraticPicard (volume.restrict (Ioi x)) (d.riccatiKernel rho)
          (d.riccatiWeight rho) (d.riccatiBase x rho) N t‖ ≤ A*R^2*(2*R*A)^N := by
  have hs : ∀ᵐ u ∂volume.restrict (Ioi x), u ∈ Ici x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show x < u from hu).le
  exact quadraticPicard_error (volume.restrict (Ioi x)) (d.riccatiKernel rho)
    (d.riccatiWeight rho) (d.riccatiBase x rho) (d.scaledRiccati rho) (Ici x)
    (d.riccatiKernel_meas rho hr) (d.riccatiKernel_norm rho hpos hmono)
    (d.riccatiWeight_meas rho hr) hw (d.riccatiBase_meas x rho hr)
    (d.scaledRiccati_meas rho hr) hs hR hA hsmall hm hbase hb
    (fun t ht => d.scaledRiccati_equation hx hzero rho hr hpos hmono hw hR hb t ht) N

end M15.Normalized.ComplexGeometry.RayData
