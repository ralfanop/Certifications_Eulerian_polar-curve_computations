import M15_Jost522_RadiusGeometry
import M15_Jost522_Astra21_Jacobi

/-! Connect the actual weighted operator construction with the independently
developed complex-analytic germ and Jacobi bridge from the new M15 archive.
The two definitions of nuclearity are proved compatible. -/
noncomputable section
set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open ContinuousLinearMap
namespace M15.Jost522.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]

theorem balanced_rank_one (u v : E) :
    ∃ U V : E, ‖U‖^2 = ‖v‖*‖u‖ ∧ ‖V‖^2 = ‖v‖*‖u‖ ∧
      ∀ x : E, ⟪V,x⟫_ℂ • U = ⟪v,x⟫_ℂ • u := by
  by_cases hu : u = 0
  · exact ⟨0,0,by simp [hu],by simp [hu],by simp [hu]⟩
  by_cases hv : v = 0
  · exact ⟨0,0,by simp [hv],by simp [hv],by simp [hv]⟩
  have ha := norm_pos_iff.mpr hu
  have hb := norm_pos_iff.mpr hv
  let c := Real.sqrt (‖v‖/‖u‖)
  have hc : 0 < c := Real.sqrt_pos.2 (div_pos hb ha)
  have hcs : c^2 = ‖v‖/‖u‖ := Real.sq_sqrt (div_nonneg hb.le ha.le)
  refine ⟨(c:ℂ) • u, ((c⁻¹:ℝ):ℂ) • v,?_,?_,?_⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le,mul_pow,hcs]
    field_simp; ring
  · rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),mul_pow,inv_pow,hcs]
    field_simp; ring
  · intro x
    rw [inner_smul_left,Complex.conj_ofReal,smul_smul]
    have h : (((c⁻¹:ℝ):ℂ) * ⟪v,x⟫_ℂ) * (c:ℂ) = ⟪v,x⟫_ℂ := by
      have hn : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      push_cast
      field_simp
    rw [h]

theorem NuclearPresentation.astra_nuclear (P : NuclearPresentation E) :
    M15.Fredholm.Nuclear P.operator := by
  let v j := (InnerProductSpace.toDual ℂ E).symm (P.ell j)
  have hn (j : ℕ) : ‖v j‖ = ‖P.ell j‖ := (InnerProductSpace.toDual ℂ E).symm.norm_map _
  choose U V hU hV he using fun j : ℕ => balanced_rank_one (P.u j) (v j)
  refine ⟨U,V,?_,?_,?_⟩
  · simpa only [hU,hn] using P.summable_mass
  · simpa only [hV,hn] using P.summable_mass
  · intro x
    have h := (ContinuousLinearMap.apply ℂ E x).hasSum P.term_summable_norm.of_norm.hasSum
    have hterm (j : ℕ) : ⟪V j,x⟫_ℂ • U j = P.term j x := by
      rw [he j,show ⟪v j,x⟫_ℂ = P.ell j x from InnerProductSpace.toDual_symm_apply]
      rfl
    simpa only [hterm,NuclearPresentation.operator,ContinuousLinearMap.apply_apply] using h

namespace PotentialData
variable (d : PotentialData) [Nontrivial (Ltwo d.measure)]

theorem G_astra_nuclear : M15.Fredholm.Nuclear d.G := by
  obtain ⟨P,hP⟩ := outgoingGreen_nuclear d.measure d.measure_firstMoment
  rw [G,← hP]
  exact P.astra_nuclear

theorem B_astra_nuclear : M15.Fredholm.Nuclear d.B := by
  obtain ⟨P,hP⟩ := d.B_nuclear
  rw [← hP]
  exact P.astra_nuclear

theorem pencil_isUnit : IsUnit (1+d.G*d.V) :=
  ⟨⟨1+d.G*d.V,d.Q,d.inv_left,d.inv_right⟩,rfl⟩

theorem B_eq_astra_radial : d.B = M15.Fredholm.radial d.G d.V d.Wop := by
  symm
  exact d.B_unique _ (M15.Fredholm.radial_equation d.G d.V d.Wop d.pencil_isUnit)

theorem complex_apex {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo d.measure))
    (a : ℂ) (ha : a ≠ 0) :
    M15.Fredholm.Statement b d.B
      (fun z => a * M15.Fredholm.det b d.B 1 z)
      (fun z => a * M15.Fredholm.det b d.B (-1) z) :=
  M15.Fredholm.from_relative b ha d.B_astra_nuclear .rfl .rfl

theorem absolute_pencil_apex {ι : Type*} (b : HilbertBasis ι ℂ (Ltwo d.measure))
    (Δ : (Ltwo d.measure →L[ℂ] Ltwo d.measure) → ℂ)
    (hp : M15.Fredholm.Jacobi b d.G d.V d.Wop 1 (Δ ∘ M15.Fredholm.line d.G d.V d.Wop 1))
    (hm : M15.Fredholm.Jacobi b d.G d.V d.Wop (-1) (Δ ∘ M15.Fredholm.line d.G d.V d.Wop (-1))) :
    M15.Fredholm.Statement b d.B (Δ ∘ M15.Fredholm.line d.G d.V d.Wop 1)
      (Δ ∘ M15.Fredholm.line d.G d.V d.Wop (-1)) := by
  rw [d.B_eq_astra_radial]
  exact M15.Fredholm.from_absolute_pencil b d.G d.V d.Wop d.G_astra_nuclear d.pencil_isUnit Δ hp hm

end PotentialData
end M15.Jost522.Fredholm
