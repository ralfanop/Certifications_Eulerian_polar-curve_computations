import M15_V607H_ExceptionalSource

/-! Transfer the exceptional inverse-square source to every radial
layer, with the correct (j+1)-fold homogeneous scaling. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem exceptional_independent_radial {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
      ∀ x ≥ T, ∀ d : RayData k n (1/2) 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
        ∀ j : ℕ, ∀ s ≥ 1,
          ‖(x:ℂ)^(2*(j+1))*fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j s-
            (halfBeta k n)^(j+1)*universalRadialCoefficient j s‖ ≤ H j/x := by
  obtain ⟨T,C,M,hT,hC,hM,h⟩ := exceptional_rescaled_source_approx hk hn
  let b := halfBeta k n
  let L := (M+‖b‖)/2
  have hL : 0 ≤ L := by unfold L; positivity
  let H := fun j => catalanLipschitz (1/2) L j*(C/2)
  refine ⟨T,hT,H,fun j => mul_nonneg (catalanLipschitz_nonneg (by norm_num) hL j) (by positivity),?_⟩
  intro x hx d hd j s hs
  have hx0 := zero_lt_one.trans_le (hT.trans hx)
  let p := fun v => (x:ℂ)^2*d.rescaledPotential (hk:=hk) v
  have hp : StronglyMeasurable p :=
    stronglyMeasurable_const.mul (d.rescaledPotential_meas (hk:=hk) hd)
  have hb (v : ℝ) (hv : 1 ≤ v) : ‖p v‖ ≤ M*v :=
    (h x hx d hd v hv).1.trans (le_mul_of_one_le_right hM hv)
  have hb' (v : ℝ) (hv : 1 ≤ v) : ‖(fun _ : ℝ => b) v‖ ≤ ‖b‖*v :=
    le_mul_of_one_le_right (norm_nonneg _) hv
  have he (v : ℝ) (hv : 1 ≤ v) : ‖p v-b‖ ≤ (C/x)*v :=
    (h x hx d hd v hv).2.trans_eq (by ring)
  have hp' : StronglyMeasurable (fun _ : ℝ => b) := stronglyMeasurable_const
  let μ := volume.restrict (Ioi (1:ℝ))
  have hb₁ (u : ℝ) (hu : u ∈ Ici (1:ℝ)) : ‖fixedSource p u‖ ≤ L :=
    (fixedSource_bound hp hM hb hu).trans (by unfold L; linarith [norm_nonneg b])
  have hb₂ (u : ℝ) (hu : u ∈ Ici (1:ℝ)) : ‖fixedSource (fun _ : ℝ => b) u‖ ≤ L :=
    (fixedSource_bound hp' (norm_nonneg _) hb' hu).trans (by unfold L; linarith)
  have hclose (u : ℝ) (hu : u ∈ Ici (1:ℝ)) :
      ‖fixedSource p u-fixedSource (fun _ : ℝ => b) u‖ ≤ C/(2*x) :=
    (fixedSource_difference hp hp' hM (norm_nonneg b) (div_nonneg hC hx0.le) hb hb' he hu).trans_eq (by ring)
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  have hi := radialCoefficient_lipschitz μ fixedKernel fixedWeight (fixedSource p)
    (fixedSource (fun _ => b)) (Ici 1) fixedKernel_meas fixedKernel_norm fixedWeight_meas
    fixedWeight_mass.1 hset (fixedSource_meas p hp) (fixedSource_meas _ hp')
    (A:=1/2) (B:=L) (ε:=C/(2*x))
    (by norm_num) hL (by positivity) fixedWeight_mass.2.le hb₁ hb₂ hclose j s hs
  change ‖fixedRadialCoefficient p j s-fixedRadialCoefficient (fun _ => b) j s‖ ≤ _ at hi
  have hi' : fixedRadialCoefficient p j s=(x:ℂ)^(2*(j+1))*fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j s := by
    unfold p
    rw [fixedRadialCoefficient_scale,pow_mul]
  have hi'' : fixedRadialCoefficient (fun _ => b) j s=b^(j+1)*universalRadialCoefficient j s := by
    simpa only [mul_one,universalRadialCoefficient] using fixedRadialCoefficient_scale (fun _ => 1) b j s
  rw [hi',hi''] at hi
  exact hi.trans_eq (by unfold H; ring)

theorem exceptional_independent_endpoint {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
      ∀ x ≥ T, ∀ d : RayData k n (1/2) 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
        ∀ j : ℕ,
          ‖(x:ℂ)^(2*(j+1))*d.radialProfileCoefficient x j x-
            (halfBeta k n)^(j+1)*universalRadialCoefficient j 1‖ ≤ H j/x := by
  obtain ⟨T,hT,H,hH,h⟩ := exceptional_independent_radial hk hn
  refine ⟨T,hT,H,hH,fun x hx d hd j => ?_⟩
  rw [d.rescaledRadialCoefficient_center (hk:=hk) (zero_lt_one.trans_le (hT.trans hx)) hd j]
  exact h x hx d hd j 1 le_rfl

end M15.Normalized.ComplexGeometry
