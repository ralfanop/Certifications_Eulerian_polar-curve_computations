import M15_V607N_LogTail
import M15_V607I_LogGlobalTransfer

/-! Frequency-independent coefficients of each genuine principal-ray
radial Volterra sector. The stronger little-o remainder makes each
inverse-log polynomial uniquely determined by the exact sector, rather
than just by a choice of analytic germ. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry
open M15.Threshold RayData M15.VolterraCoefficients M15.VolterraRemainder

def principalRadialSector {k : ℝ} (hk : 0<k) (n : ℕ) (c : ℂ) (j : ℕ) (s ell : ℝ) : ℂ :=
  fixedRadialCoefficient (fun v => logPotentialProfile hk n c (ell+Real.log v)) j s

theorem principalSector_rescaled_eq {k : ℝ} {n : ℕ} {c : ℂ} {hk : 0<k} {x : ℝ}
    (d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)))
    (hx : 0<x) (j : ℕ) {s : ℝ} (hs : 1≤s) :
    fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j s =
      principalRadialSector hk n c j s (Real.log ((scaledGenerator k hk.le n).distance x)) := by
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u∈Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  unfold principalRadialSector fixedRadialCoefficient
  apply radialCoefficient_congr_on μ fixedKernel fixedWeight _ _ (Ici 1) hset _ j s hs
  intro u hu
  unfold fixedSource applyKernel
  congr 1
  apply integral_congr_ae
  filter_upwards [hset] with v hv
  rw [rescaledPotential_logProfile d hx hv]

theorem principalSector_polynomial_bound {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ N : ℕ, ∃ T : ℝ, Real.exp 1≤T ∧ ∃ H : ℕ→ℝ, (∀ j, 0≤H j) ∧
        ∀ ell≥T, ∀ j : ℕ, ∀ s≥1,
          ‖principalRadialSector hk n c j s ell-
            (fixedLogRadialPolynomial p N (Real.log ell) j s).eval ((ell:ℂ)⁻¹)‖≤
            H j*(Real.log ell/ell)^N := by
  obtain ⟨p,hp,happrox⟩ := weighted_moving_log_source hk hn c
  obtain ⟨M,hM,hb⟩ := logPotentialProfile_bound hk hn c
  obtain ⟨R,hR⟩ := eventually_atTop.1 hb
  refine ⟨p,hp,fun N => ?_⟩
  obtain ⟨C,T,hC,hT,herr⟩ := happrox N
  let L := (M+C)/2
  have hL : 0≤L := by unfold L; positivity
  let H := fun j => catalanLipschitz (1/2) L j*(C/2)
  refine ⟨max R T,hT.trans (le_max_right _ _),H,fun j => by
    exact mul_nonneg (catalanLipschitz_nonneg (by norm_num) hL j) (by positivity),?_⟩
  intro ell he j s hs
  let f := fun v => logPotentialProfile hk n c (ell+Real.log v)
  let f' := fun v => p.partialSum N (movingLogInputs ell v)
  have heT : T≤ell := (le_max_right R T).trans he
  have heR : R≤ell := (le_max_left R T).trans he
  have he1 := hT.trans heT
  have he0 := (Real.exp_pos 1).trans_le he1
  let ε := C*(Real.log ell/ell)^N
  have hz : 0≤Real.log ell/ell := by
    have hh : 1≤Real.log ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he1
    positivity
  have hz1 : Real.log ell/ell≤1 := (div_le_iff₀ he0).mpr
    ((Real.log_le_sub_one_of_pos he0).trans (by linarith : ell-1≤1*ell))
  have hε : 0≤ε := by unfold ε; positivity
  have hεC : ε≤C := mul_le_of_le_one_right hC.le (pow_le_one₀ hz hz1)
  have fmeas : StronglyMeasurable f := by
    unfold f logPotentialProfile
    have hc : Continuous (fun u : ℝ => P k n c (u:ℂ)) := by
      apply continuous_iff_continuousAt.mpr
      intro u
      exact (P_analytic k n c (real_regular k n u)).continuousAt.comp
        Complex.continuous_ofReal.continuousAt
    have hU := (scaledGenerator k hk.le n).U_cont
    have hs' : Measurable (fun v : ℝ => ell+Real.log v) := measurable_const.add Real.measurable_log
    have he' := Real.continuous_exp.measurable.comp hs'
    have hU' := hU.measurable.comp he'
    have hcc := hc.measurable.comp hU'
    have hre := (Complex.continuous_ofReal.measurable.comp he').pow_const 4
    simpa [shifted] using (hre.mul hcc).stronglyMeasurable
  have f'meas := movingPartialSum_meas p N ell
  have hclose (v : ℝ) (hv : 1≤v) : ‖f v-f' v‖≤ε*v := herr ell heT v hv
  have hf0 (v : ℝ) (hv : 1≤v) : ‖f v‖≤M :=
    hR _ (by linarith [Real.log_nonneg hv])
  have hf (v : ℝ) (hv : 1≤v) : ‖f v‖≤M*v :=
    (hf0 v hv).trans (le_mul_of_one_le_right hM.le hv)
  have hf' (v : ℝ) (hv : 1≤v) : ‖f' v‖≤(M+C)*v := by
    calc
      _ = ‖f v-(f v-f' v)‖ := by congr 1; ring
      _ ≤ ‖f v‖+‖f v-f' v‖ := norm_sub_le _ _
      _ ≤ M*v+ε*v := add_le_add (hf v hv) (hclose v hv)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hεC (zero_le_one.trans hv)]
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  have hh := radialCoefficient_lipschitz μ fixedKernel fixedWeight (fixedSource f) (fixedSource f')
    (Ici 1) fixedKernel_meas fixedKernel_norm fixedWeight_meas fixedWeight_mass.1 hset
    (fixedSource_meas f fmeas) (fixedSource_meas f' f'meas) (A:=1/2) (B:=L) (ε:=ε/2)
    (by norm_num) hL (by positivity) fixedWeight_mass.2.le
    (fun u hu => (fixedSource_bound fmeas hM.le hf hu).trans (by unfold L; linarith))
    (fun u hu => fixedSource_bound f'meas (by positivity) hf' hu)
    (fun u hu => fixedSource_difference fmeas f'meas hM.le (by positivity) hε hf hf' hclose hu) j s hs
  rw [fixedLogRadialPolynomial_eval p N ell j hs]
  change ‖fixedRadialCoefficient f j s-fixedRadialCoefficient f' j s‖≤_ at hh
  exact hh.trans_eq (by unfold H ε; ring)

theorem principalSector_all_log_layers {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ j : ℕ, ∀ s≥1, HasLogLayers (principalRadialSector hk n c j s)
        (fun m => iteratedLogRadialPolynomial p j m s) := by
  obtain ⟨p,hp,h⟩ := principalSector_polynomial_bound hk hn c
  refine ⟨p,hp,fun j s hs N => ?_⟩
  obtain ⟨T,hT,H,hH,hb⟩ := h (N+1)
  have ht : Tendsto (fun ell : ℝ => ell^N*(Real.log ell/ell)^(N+1)) atTop (𝓝 0) := by
    have H' : Tendsto (fun ell : ℝ => Real.log ell^(N+1)/ell) atTop (𝓝 0) := by
      simpa only [one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 (N+1) one_ne_zero
    apply H'.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ell he
    rw [div_pow,pow_succ]
    field_simp [he.ne'] <;> ring
  have h0 := ht.const_mul (H j)
  simp only [mul_zero] at h0
  have hpoly : Tendsto (fun ell : ℝ => ell^N*‖principalRadialSector hk n c j s ell-
      (fixedLogRadialPolynomial p (N+1) (Real.log ell) j s).eval ((ell:ℂ)⁻¹)‖) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he; positivity
    filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (0:ℝ)] with ell he he0
    exact (mul_le_mul_of_nonneg_left (hb ell he j s hs) (pow_nonneg he0 N)).trans_eq (by ring)
  have H' := hpoly.add (fixedLogRadialPolynomial_tail_flat p j N hs)
  simp only [add_zero] at H'
  refine squeeze_zero' ?_ ?_ H'
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he; positivity
  filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) (pow_nonneg he N)

theorem principalSector_log_unique {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (j : ℕ) {s : ℝ} (hs : 1≤s) :
    ∃! Q : ℕ→ℂ[X], (∀ m, (Q m).natDegree≤m) ∧
      HasLogLayers (principalRadialSector hk n c j s) Q := by
  obtain ⟨p,_,hp⟩ := principalSector_all_log_layers hk hn c
  exact ⟨fun m => iteratedLogRadialPolynomial p j m s,
    ⟨fun m => iteratedLogRadialPolynomial_degree p j m s,hp j s hs⟩,
    fun Q hQ => logLayers_unique hQ.2 (hp j s hs)⟩

def absolutePrincipalRadialPolynomial {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (j : ℕ) {s : ℝ} (hs : 1≤s) : ℕ→ℂ[X] :=
  Classical.choose (principalSector_log_unique hk hn c j hs)

theorem absolutePrincipalRadialPolynomial_spec {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (j : ℕ) {s : ℝ} (hs : 1≤s) :
    (∀ m, (absolutePrincipalRadialPolynomial hk hn c j hs m).natDegree≤m) ∧
      HasLogLayers (principalRadialSector hk n c j s) (absolutePrincipalRadialPolynomial hk hn c j hs) :=
  (Classical.choose_spec (principalSector_log_unique hk hn c j hs)).1

theorem absolutePrincipalRadialPolynomial_eq {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n)
    (c : ℂ) (j : ℕ) {s : ℝ} (hs : 1≤s) (p : FormalMultilinearSeries ℝ LogTriple ℂ)
    (hp : HasLogLayers (principalRadialSector hk n c j s) (fun m => iteratedLogRadialPolynomial p j m s)) :
    absolutePrincipalRadialPolynomial hk hn c j hs = fun m => iteratedLogRadialPolynomial p j m s :=
  logLayers_unique (absolutePrincipalRadialPolynomial_spec hk hn c j hs).2 hp

end M15.Normalized.ComplexGeometry
