import M15_V607H_WeightedLogSource
import M15_V607G_IndependentRadial

/-! All-order moving source approximation on the actual real ray, and
its propagation through every nonlinear radial layer. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem rescaledPotential_logProfile {k : ℝ} {n : ℕ} {c : ℂ} {x : ℝ} {hk : 0<k}
    (d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)))
    (hx : 0<x) {v : ℝ} (hv : 1≤v) :
    d.rescaledPotential (hk:=hk) v =
      logPotentialProfile hk n c (Real.log ((scaledGenerator k hk.le n).distance x)+Real.log v) := by
  let g := scaledGenerator k hk.le n
  have hD : 0<g.distance x := hx.trans_le (g.distance_ge hx.le)
  have hu := rayScaledPoint_ge g hx.le hv
  unfold rescaledPotential logPotentialProfile
  rw [d.normalizedPotential_eq hu]
  change (g.distance (rayScaledPoint g x v):ℂ)^4*P k n c (shifted 0 (rayScaledPoint g x v)) =
    (Real.exp (Real.log (g.distance x)+Real.log v):ℂ)^4*
      P k n c (shifted 0 (g.U (Real.exp (Real.log (g.distance x)+Real.log v))))
  rw [Real.exp_add,Real.exp_log hD,Real.exp_log (zero_lt_one.trans_le hv),rayScaledPoint,g.distance_U]

theorem movingPartialSum_meas (p : FormalMultilinearSeries ℝ LogTriple ℂ) (N : ℕ) (ell : ℝ) :
    StronglyMeasurable (fun v => p.partialSum N (movingLogInputs ell v)) := by
  apply (p.partialSum_continuous N).measurable.comp
    (show Measurable (movingLogInputs ell) from
      measurable_const.prodMk (measurable_const.prodMk (Real.measurable_log.div_const ell))) |>.stronglyMeasurable

theorem actual_moving_log_radial {k : ℝ} (hk : 0<k) {n : ℕ} (hn : 0<n) (c : ℂ) :
    ∃ p : FormalMultilinearSeries ℝ LogTriple ℂ,
      (∀ᶠ z in 𝓝 (0:LogTriple), HasSum (fun m => p m (fun _ => z)) (movingPotentialLogGerm k n c z)) ∧
      ∀ N : ℕ, ∃ X : ℝ, 1≤X ∧ ∃ H : ℕ→ℝ, (∀ j, 0≤H j) ∧
        ∀ x ≥ X, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
          ∀ j : ℕ, ∀ s ≥ 1, ‖fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j s -
            fixedRadialCoefficient (fun v => p.partialSum N (movingLogInputs (Real.log ((scaledGenerator k hk.le n).distance x)) v)) j s‖ ≤
          H j*(Real.log (Real.log ((scaledGenerator k hk.le n).distance x))/Real.log ((scaledGenerator k hk.le n).distance x))^N := by
  let g := scaledGenerator k hk.le n
  obtain ⟨p,hp,happrox⟩ := weighted_moving_log_source hk hn c
  obtain ⟨M,hM,hb⟩ := logPotentialProfile_bound hk hn c
  obtain ⟨R,hR⟩ := eventually_atTop.1 hb
  refine ⟨p,hp,fun N => ?_⟩
  obtain ⟨C,T,hC,hT,herr⟩ := happrox N
  have htail : ∀ᶠ x : ℝ in atTop, max R T ≤ Real.log (g.distance x) :=
    (log_distance_tendsto hk n).eventually (eventually_ge_atTop _)
  obtain ⟨X,hX⟩ := eventually_atTop.1 htail
  let L := (M+C)/2
  have hL : 0≤L := by unfold L; positivity
  let H := fun j => catalanLipschitz (1/2) L j*(C/2)
  refine ⟨max X 1,le_max_right _ _,H,fun j => mul_nonneg
    (catalanLipschitz_nonneg (by norm_num) hL j) (by positivity),?_⟩
  intro x hx d hd j s hs
  let ell := Real.log (g.distance x)
  let f := d.rescaledPotential (hk:=hk)
  let f' := fun v => p.partialSum N (movingLogInputs ell v)
  have hx0 := zero_lt_one.trans_le ((le_max_right X 1).trans hx)
  have he := hX x ((le_max_left X 1).trans hx)
  have heT : T≤ell := (le_max_right R T).trans he
  have heR : R≤ell := (le_max_left R T).trans he
  have he1 := hT.trans heT
  have he0 := (Real.exp_pos 1).trans_le he1
  let ε := C*(Real.log ell/ell)^N
  have hz : 0≤Real.log ell/ell := by
    have hh : 1≤Real.log ell := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he1
    positivity
  have hz1 : Real.log ell/ell≤1 := (div_le_iff₀ he0).mpr (by simpa using (Real.log_le_sub_one_of_pos he0).trans (by linarith : ell-1≤ell))
  have hε : 0≤ε := by unfold ε; positivity
  have hεC : ε≤C := mul_le_of_le_one_right hC.le (pow_le_one₀ hz hz1)
  have fmeas := d.rescaledPotential_meas (hk:=hk) hd
  have f'meas := movingPartialSum_meas p N ell
  have hclose (v : ℝ) (hv : 1≤v) : ‖f v-f' v‖≤ε*v := by
    dsimp [f,f',ε]
    rw [rescaledPotential_logProfile d hx0 hv]
    exact herr ell heT v hv
  have hf0 (v : ℝ) (hv : 1≤v) : ‖f v‖≤M := by
    dsimp [f]
    rw [rescaledPotential_logProfile d hx0 hv]
    exact hR _ (by linarith [Real.log_nonneg hv])
  have hf (v : ℝ) (hv : 1≤v) : ‖f v‖≤M*v := (hf0 v hv).trans (le_mul_of_one_le_right hM.le hv)
  have hf' (v : ℝ) (hv : 1≤v) : ‖f' v‖≤(M+C)*v := by
    calc
      _ = ‖f v-(f v-f' v)‖ := by congr 1; ring
      _ ≤ ‖f v‖+‖f v-f' v‖ := norm_sub_le _ _
      _ ≤ M*v+ε*v := add_le_add (hf v hv) (hclose v hv)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hεC (zero_le_one.trans hv)]
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  have hmass : (∫ v, ‖fixedWeight v‖ ∂μ) ≤ 1/2 := fixedWeight_mass.2.le
  have hh := radialCoefficient_lipschitz μ fixedKernel fixedWeight (fixedSource f) (fixedSource f')
    (Ici 1) fixedKernel_meas fixedKernel_norm fixedWeight_meas fixedWeight_mass.1 hset
    (fixedSource_meas f fmeas) (fixedSource_meas f' f'meas) (A:=1/2) (B:=L) (ε:=ε/2)
    (by norm_num) hL (by positivity) hmass
    (fun u hu => (fixedSource_bound fmeas hM.le hf hu).trans (by unfold L; linarith))
    (fun u hu => fixedSource_bound f'meas (by positivity) hf' hu)
    (fun u hu => fixedSource_difference fmeas f'meas hM.le (by positivity) hε hf hf' hclose hu) j s hs
  change ‖fixedRadialCoefficient f j s-fixedRadialCoefficient f' j s‖ ≤ _ at hh
  exact hh.trans_eq (by unfold H ε; ring)

end M15.Normalized.ComplexGeometry
