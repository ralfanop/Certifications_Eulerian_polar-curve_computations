import M15_V590J_RayODE

/-! Outgoing derivative normalization for the constructed distorted-end Jost wave. -/
noncomputable section
open Set Filter Topology Complex MeasureTheory
namespace M15.Normalized.ComplexGeometry.RayData
open M15.GeneralContour
variable {k : ℝ} {n : ℕ} {c : ℂ} {y : ℝ} {q : ℂ}
variable (d : RayData k n c y q)

theorem modTail_norm_le (x : ℝ) :
    ‖d.modTail x‖ ≤ ∫ t in Ioi x, ‖d.source t‖ := by
  rw [d.modTail_integral]
  have hi : IntegrableOn (fun t => Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))*d.source t) (Ioi x) := by
    apply ((d.modSource_integrable.const_mul (d.inversePhase x)).integrableOn (s:=Ioi x)).congr
    filter_upwards [] with t
    unfold modSource inversePhase sourcePhase
    rw [← mul_assoc,← Complex.exp_add]
    congr 2
    ring
  calc
    _ ≤ ∫ t in Ioi x, ‖Complex.exp (2*I*q*(d.coordinate t-d.coordinate x))*d.source t‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      apply integral_mono_ae hi.norm d.source_integrable.norm.integrableOn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (exp_projected_bound q _ (d.coordinate_order x t ht.le)) (norm_nonneg (d.source t))

theorem modTail_tendsto : Tendsto d.modTail atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) d.modTail_norm_le
  have he : (⋂ x : ℝ, Ioi x) = ∅ := by
    ext t
    simp only [mem_iInter,mem_Ioi,mem_empty_iff_false,iff_false]
    exact fun h => lt_irrefl t (h t)
  have ht := tendsto_setIntegral_of_antitone (f := fun t => ‖d.source t‖) (μ := volume)
    (s := fun x : ℝ => Ioi x) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Ioi_subset_Ioi h) ⟨0,d.source_integrable.norm.integrableOn⟩
  simpa [he] using ht

theorem momentum_normalized :
    Tendsto (fun x => Complex.exp (-(I*q*d.coordinate x))*d.spatialMomentum x) atTop (𝓝 (I*q)) := by
  have h := (tendsto_const_nhds (x:=I*q).mul d.normalizedJost_tendsto).sub d.modTail_tendsto
  rw [mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [] with x
  rw [spatialMomentum,← mul_assoc,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

end M15.Normalized.ComplexGeometry.RayData
