import M15_V607O_SheetProfiles

/-! Dominated convergence for every sector of a varying quadratic
Volterra family. Unlike a frozen-source estimate, the kernel and
weight are permitted to converge with the moving frequency. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory
namespace M15.VolterraCoefficients
open M15.VolterraRemainder

theorem radialCoefficient_family_limit
    (K : ℝ→ℝ→ℝ→ℂ) (w b : ℝ→ℝ→ℂ)
    (K₀ : ℝ→ℝ→ℂ) (w₀ b₀ : ℝ→ℂ)
    (D : ℝ→ℝ) (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hD : IntegrableOn D (Ioi (1:ℝ)))
    (hreg : ∀ᶠ x : ℝ in atTop,
      StronglyMeasurable (fun p : ℝ×ℝ => K x p.1 p.2) ∧
      (∀ s v, ‖K x s v‖≤1) ∧ StronglyMeasurable (w x) ∧
      IntegrableOn (w x) (Ioi (1:ℝ)) ∧ (∫ v in Ioi (1:ℝ), ‖w x v‖)≤A ∧
      (∀ v≥1, ‖w x v‖≤D v) ∧ StronglyMeasurable (b x) ∧ (∀ s≥1, ‖b x s‖≤B))
    (hK : ∀ s≥1, ∀ v≥1, Tendsto (fun x => K x s v) atTop (𝓝 (K₀ s v)))
    (hw : ∀ v≥1, Tendsto (fun x => w x v) atTop (𝓝 (w₀ v)))
    (hb : ∀ s≥1, Tendsto (fun x => b x s) atTop (𝓝 (b₀ s)))
    (j : ℕ) :
    ∀ s≥1, Tendsto (fun x => radialCoefficient (volume.restrict (Ioi (1:ℝ))) (K x) (w x) (b x) j s)
      atTop (𝓝 (radialCoefficient (volume.restrict (Ioi (1:ℝ))) K₀ w₀ b₀ j s)) := by
  let μ := volume.restrict (Ioi (1:ℝ))
  have hset : ∀ᵐ u ∂μ, u ∈ Ici (1:ℝ) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (show 1<u from hu).le
  let f := fun x j => radialCoefficient μ (K x) (w x) (b x) j
  let f₀ := fun j => radialCoefficient μ K₀ w₀ b₀ j
  have hcoeff : ∀ᶠ x : ℝ in atTop, ∀ j,
      StronglyMeasurable (f x j) ∧ ∀ v≥1, ‖f x j v‖≤catalanBound A B j := by
    filter_upwards [hreg] with x hx
    obtain ⟨hKm,hKn,hwm,hwi,hwmass,_,hbm,hbb⟩ := hx
    intro j
    refine ⟨(radialCoefficient_admissible μ (K x) (w x) (b x) (Ici 1)
      hKm hKn hwm hwi hset ⟨hbm,B,hB,hbb⟩ j).1,?_⟩
    exact radialCoefficient_catalan_bound μ (K x) (w x) (b x) (Ici 1)
      hKm hKn hwm hwi hset hbm hA hB hwmass hbb j
  change ∀ s≥1, Tendsto (fun x => f x j s) atTop (𝓝 (f₀ j s))
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro s hs
    cases j with
    | zero => simpa only [f,f₀,radialCoefficient_zero] using hb s hs
    | succ j =>
      simp only [f,f₀,radialCoefficient_succ]
      unfold applyKernel
      let C := ∑ ij ∈ Finset.antidiagonal j, catalanBound A B ij.1*catalanBound A B ij.2
      have hC : 0≤C := Finset.sum_nonneg fun ij _ => mul_nonneg
        (catalanBound_nonneg hA hB _) (catalanBound_nonneg hA hB _)
      apply tendsto_integral_filter_of_dominated_convergence (fun v => C*D v)
      · filter_upwards [hreg,hcoeff] with x hx hc
        have hsm : StronglyMeasurable (fun v => K x s v) :=
          (hx.1.measurable.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
        exact (hsm.mul (hx.2.2.1.mul (Finset.stronglyMeasurable_sum _ fun ij _ =>
          (hc ij.1).1.mul (hc ij.2).1))).aestronglyMeasurable
      · filter_upwards [hreg,hcoeff] with x hx hc
        filter_upwards [hset] with v hv
        have hsum : ‖∑ ij ∈ Finset.antidiagonal j,f x ij.1 v*f x ij.2 v‖≤C := by
          apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro ij hij
          rw [norm_mul]
          exact mul_le_mul ((hc ij.1).2 v hv) ((hc ij.2).2 v hv)
            (norm_nonneg _) (catalanBound_nonneg hA hB _)
        have hd := hx.2.2.2.2.2.1 v hv
        have hmul : ‖w x v‖*‖∑ ij ∈ Finset.antidiagonal j,f x ij.1 v*f x ij.2 v‖≤D v*C :=
          mul_le_mul hd hsum (norm_nonneg _) ((norm_nonneg _).trans hd)
        rw [norm_mul,norm_mul]
        exact (mul_le_mul (hx.2.1 s v) hmul (by positivity) zero_le_one).trans_eq (by ring)
      · exact hD.const_mul C
      · filter_upwards [hset] with v hv
        have hsum : Tendsto (fun x => ∑ ij ∈ Finset.antidiagonal j,f x ij.1 v*f x ij.2 v)
            atTop (𝓝 (∑ ij ∈ Finset.antidiagonal j,f₀ ij.1 v*f₀ ij.2 v)) := by
          apply tendsto_finset_sum
          intro ij hij
          have h := Finset.mem_antidiagonal.mp hij
          exact (ih ij.1 (by omega) v hv).mul (ih ij.2 (by omega) v hv)
        exact (hK s hs v hv).mul ((hw v hv).mul hsum)

end M15.VolterraCoefficients
