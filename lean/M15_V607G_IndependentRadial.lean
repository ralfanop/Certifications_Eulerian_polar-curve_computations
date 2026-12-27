import M15_V607G_IndependentSource
import M15_V607F_ActualRadialSeries

/-! Frequency-free radial coefficients and quantitative perturbation.
Every radial layer receives the same two-term inverse-generator source
expansion, with explicit Lipschitz constants. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

theorem radialCoefficient_homogeneous (μ : Measure ℝ) [SFinite μ] (K : ℝ → ℝ → ℂ)
    (w b : ℝ → ℂ) (a : ℂ) (j : ℕ) :
    ∀ t, radialCoefficient μ K w (fun v => a*b v) j t =
      a^(j+1)*radialCoefficient μ K w b j t := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro t
    cases j with
    | zero => simp [radialCoefficient_zero]
    | succ j =>
      rw [radialCoefficient_succ,radialCoefficient_succ]
      unfold applyKernel
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with u
      have he : (∑ ij ∈ Finset.antidiagonal j,
          radialCoefficient μ K w (fun v => a*b v) ij.1 u*
          radialCoefficient μ K w (fun v => a*b v) ij.2 u) =
          a^(j+1+1)*(∑ ij ∈ Finset.antidiagonal j,
            radialCoefficient μ K w b ij.1 u*radialCoefficient μ K w b ij.2 u) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ij hij
        have h := Finset.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega) u,ih ij.2 (by omega) u]
        rw [show j+1+1=(ij.1+1)+(ij.2+1) by omega,pow_add]
        ring
      rw [he]
      ring

end M15.VolterraCoefficients
namespace M15.Normalized.ComplexGeometry
open RayData M15.VolterraCoefficients M15.VolterraRemainder

theorem fixedSource_scale (p : ℝ → ℂ) (a : ℂ) :
    fixedSource (fun v => a*p v) = fun s => a*fixedSource p s := by
  funext s
  unfold fixedSource applyKernel
  rw [mul_left_comm a]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  ring

theorem fixedRadialCoefficient_scale (p : ℝ → ℂ) (a : ℂ) (j : ℕ) (s : ℝ) :
    fixedRadialCoefficient (fun v => a*p v) j s=a^(j+1)*fixedRadialCoefficient p j s := by
  unfold fixedRadialCoefficient
  rw [fixedSource_scale,radialCoefficient_homogeneous]

/-- Universal functions, depending on neither frequency nor geometry;
each is a fixed nonlinear Volterra integral, evaluated on s≥1. -/
def universalRadialCoefficient (j : ℕ) (s : ℝ) : ℂ :=
  fixedRadialCoefficient (fun _ => 1) j s

theorem actual_independent_radial_layers {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∃ T : ℝ, 1 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
        ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
          ∀ j : ℕ, ∀ s ≥ 1, ‖fixedRadialCoefficient (d.rescaledPotential (hk:=hk)) j s -
            (a 0+a 1*(x:ℂ)⁻¹)^(j+1)*universalRadialCoefficient j s‖ ≤ H j/x^2 := by
  obtain ⟨a,ha,T,C,M,hT,hC,hM,h⟩ := actual_fixed_source_two_terms hk hn c
  let L := (M+‖a 0‖+‖a 1‖)/2
  have hL : 0 ≤ L := by unfold L; positivity
  let H := fun j => catalanLipschitz (1/2) L j*(C/2)
  refine ⟨a,ha,T,hT,H,fun j => mul_nonneg (catalanLipschitz_nonneg (by norm_num) hL j) (by positivity),?_⟩
  intro x hx d hd j s hs
  let p := d.rescaledPotential (hk:=hk)
  let A := a 0+a 1*(x:ℂ)⁻¹
  have hx1 := hT.trans hx
  have hx0 := zero_lt_one.trans_le hx1
  let μ := volume.restrict (Ioi (1:ℝ))
  have hA : ‖A‖ ≤ ‖a 0‖+‖a 1‖ := by
    unfold A
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hx0.le]
    exact add_le_add_left (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hx1)) _
  have hp := fixedSource_meas p (d.rescaledPotential_meas (hk:=hk) hd)
  have hp' := fixedSource_meas (fun _ : ℝ => A) stronglyMeasurable_const
  have hb (u : ℝ) (hu : u ∈ Ici (1:ℝ)) : ‖fixedSource p u‖ ≤ L := by
    exact (h x hx d hd u hu).1.trans (by unfold L; linarith [norm_nonneg (a 0),norm_nonneg (a 1)])
  have hb' (u : ℝ) (hu : u ∈ Ici (1:ℝ)) : ‖fixedSource (fun _ : ℝ => A) u‖ ≤ L := by
    have he := fixedSource_bound (p:=fun _ => A) stronglyMeasurable_const (norm_nonneg A)
      (fun v hv => le_mul_of_one_le_right (norm_nonneg A) hv) (s:=u) hu
    exact he.trans (by unfold L; linarith)
  have hclose (u : ℝ) (hu : u ∈ Ici (1:ℝ)) :
      ‖fixedSource p u-fixedSource (fun _ : ℝ => A) u‖ ≤ C/(2*x^2) := by
    have he : fixedSource (fun _ : ℝ => A) u=A*fixedSource (fun _ => 1) u := by
      simpa only [mul_one] using fixedSource_const_mul (fun _ : ℝ => 1) A hu
    rw [he]
    exact (h x hx d hd u hu).2
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem (measurableSet_Ioi (a:=(1:ℝ)))).mono fun u hu => (show 1<u from hu).le
  have hmass : (∫ v, ‖fixedWeight v‖ ∂μ) ≤ 1/2 := fixedWeight_mass.2.le
  have he := radialCoefficient_lipschitz μ fixedKernel fixedWeight (fixedSource p)
    (fixedSource (fun _ => A)) (Ici 1) fixedKernel_meas fixedKernel_norm fixedWeight_meas
    fixedWeight_mass.1 hset hp hp' (A:=1/2) (B:=L) (ε:=C/(2*x^2))
    (by norm_num) hL (by positivity) hmass hb hb' hclose j s hs
  change ‖fixedRadialCoefficient p j s-fixedRadialCoefficient (fun _ => A) j s‖ ≤ _ at he
  have hh : fixedRadialCoefficient (fun _ => A) j s=A^(j+1)*universalRadialCoefficient j s := by
    simpa only [mul_one,universalRadialCoefficient] using fixedRadialCoefficient_scale (fun _ => 1) A j s
  rw [hh] at he
  exact he.trans_eq (by unfold H; ring)

theorem actual_independent_radial_endpoint {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) :
    ∃ a : ℕ → ℂ,
      (∀ᶠ u in 𝓝 (0:ℂ), HasSum (fun j => u^j*a j) (potentialGerm k n c u)) ∧
      ∃ T : ℝ, 1 ≤ T ∧ ∃ H : ℕ → ℝ, (∀ j, 0 ≤ H j) ∧
        ∀ x ≥ T, ∀ d : RayData k n c 0 (I/((scaledGenerator k hk.le n).distance x:ℂ)), d.R ≤ x →
          ∀ j : ℕ, ‖d.radialProfileCoefficient x j x -
            (a 0+a 1*(x:ℂ)⁻¹)^(j+1)*universalRadialCoefficient j 1‖ ≤ H j/x^2 := by
  obtain ⟨a,ha,T,hT,H,hH,h⟩ := actual_independent_radial_layers hk hn c
  refine ⟨a,ha,T,hT,H,hH,fun x hx d hd j => ?_⟩
  rw [d.rescaledRadialCoefficient_center (hk:=hk) (zero_lt_one.trans_le (hT.trans hx)) hd j]
  exact h x hx d hd j 1 le_rfl

end M15.Normalized.ComplexGeometry
