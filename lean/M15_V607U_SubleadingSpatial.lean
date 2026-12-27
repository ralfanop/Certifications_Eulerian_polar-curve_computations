import M15_V607U_SubleadingVelocity

/-! The transverse spatial residual has one additional radial power of
decay. The critical order m=2 therefore has an actual finite part,
whereas every higher order has a unique growing normalized log array. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def transverseFactor (v : State) (m : ℕ) : ℂ :=
  (g.asymptoticData c v).2*transverseSpatialCoefficient m

def transverseResidual (v : State) (m : ℕ) (d : ℝ) : ℂ :=
  (g.innerCoefficient c v d m).2-g.spatialMoment c (m-1) d*g.transverseFactor c v m

theorem transverseResidual_deriv (v : State) {m : ℕ} (hm : 1≤m) {d : ℝ} (hd : 0<d) :
    HasDerivAt (g.transverseResidual c v m)
      ((g.velocityCoefficient c v d m).2-
        (d:ℂ)^(m+1)*g.spatialPotential c d*g.transverseFactor c v m) d := by
  have hproj : HasFDerivAt (fun z : State => z.2) sndL (g.innerCoefficient c v d m) := sndL.hasFDerivAt
  have h := (((hproj.restrictScalars ℝ).comp_hasDerivAt d (g.innerCoefficient_derivative c v m hd)).sub
    ((g.spatialMoment_deriv c (m-1) d).mul_const (g.transverseFactor c v m)))
  change HasDerivAt (g.transverseResidual c v m)
    ((g.velocityCoefficient c v d m).2-(d:ℂ)^(m-1+2)*g.spatialPotential c d*g.transverseFactor c v m) d at h
  rwa [show m-1+2=m+1 by omega] at h

theorem transverseResidual_deriv_bound (v : State) :
    ∃ C : ℝ, 0≤C ∧ ∀ (d : ℝ), 4≤d → ∀ m : ℕ,
      ‖(g.velocityCoefficient c v d m).2-
        (d:ℂ)^(m+1)*g.spatialPotential c d*g.transverseFactor c v m‖≤C/d^4*d^m := by
  obtain ⟨C,hC,h⟩ := g.transverseVelocity_coefficient_error c v
  exact ⟨C,hC,fun d hd m => by simpa [transverseFactor,mul_assoc] using h d hd m⟩

theorem transverseResidual_log_bound (v : State) {m : ℕ} (hm : 3≤m) :
    ∃ C A : ℝ, 0≤C ∧ 0≤A ∧ ∀ ell≥Real.log 4,
      ‖g.transverseResidual c v m (Real.exp ell)‖≤
        (A+C*ell)*(Real.exp ell)^(m-3) := by
  obtain ⟨C,hC,h⟩ := g.transverseResidual_deriv_bound c v
  let F := fun ell : ℝ => g.transverseResidual c v m (Real.exp ell)
  let u := Real.log 4
  let A := ‖F u‖
  refine ⟨C,A,hC,norm_nonneg _,fun ell he => ?_⟩
  have hu : 0≤u := Real.log_nonneg (by norm_num)
  let D := fun s : ℝ => Real.exp s •
    ((g.velocityCoefficient c v (Real.exp s) m).2-
      (Real.exp s:ℂ)^(m+1)*g.spatialPotential c (Real.exp s)*g.transverseFactor c v m)
  have hd (s : ℝ) : HasDerivAt F (D s) s :=
    (g.transverseResidual_deriv c v (by omega : 1≤m) (Real.exp_pos s)).scomp s (Real.hasDerivAt_exp s)
  have hb (s : ℝ) (hs : s∈Icc u ell) : ‖D s‖≤C*(Real.exp ell)^(m-3) := by
    let t := Real.exp s
    have ht : 0<t := Real.exp_pos _
    have ht4 : 4≤t := by
      have H := Real.exp_le_exp.mpr hs.1
      rwa [Real.exp_log (by norm_num : (0:ℝ)<4)] at H
    unfold D
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (h t ht4 m) ht.le).trans ?_
    have heq : t*(C/t^4*t^m)=C*t^(m-3) := by
      rw [show m=m-3+3 by omega,pow_add]
      field_simp [ht.ne'] <;> ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (Real.exp_le_exp.mpr hs.2) _) hC
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => hb s ⟨hs.1,hs.2.le⟩) ell (show ell∈Icc u ell from ⟨he,le_rfl⟩)
  change ‖F ell-F u‖≤C*(Real.exp ell)^(m-3)*(ell-u) at H
  have he1 : 1≤Real.exp ell := Real.one_le_exp_iff.mpr (hu.trans he)
  have hA : ‖F u‖≤A*(Real.exp ell)^(m-3) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ he1)
  have HH := (norm_sub_le_norm_sub_add_norm_sub (F ell) (F u) 0)
  rw [sub_zero,sub_zero] at HH
  refine HH.trans ((add_le_add H hA).trans ?_)
  calc
    _ = (A+C*(ell-u))*(Real.exp ell)^(m-3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC hu]) (by positivity)

theorem transverseResidual_flat (v : State) {m : ℕ} (hm : 3≤m) (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*
      ‖g.transverseResidual c v m (Real.exp ell)/(Real.exp ell:ℂ)^(m-2)‖) atTop (𝓝 0) := by
  obtain ⟨C,A,hC,hA,h⟩ := g.transverseResidual_log_bound c v hm
  have hlim : Tendsto (fun ell : ℝ => ell^N*((A+C*ell)*Real.exp (-ell))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul A
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N+1)).const_mul C
    have H := h1.add h2
    simp only [mul_zero,add_zero] at H
    apply H.congr'
    exact Eventually.of_forall fun ell => by dsimp only; rw [pow_succ]; ring
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    positivity
  · filter_upwards [eventually_ge_atTop (max 0 (Real.log 4))] with ell he
    have he0 : 0≤ell := (le_max_left _ _).trans he
    have he4 : Real.log 4≤ell := (le_max_right _ _).trans he
    have ht := Real.exp_pos ell
    rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg he0 N)
    refine (div_le_div_of_nonneg_right (h ell he4) (by positivity)).trans_eq ?_
    rw [show m-2=m-3+1 by omega,pow_succ,Real.exp_neg]
    field_simp [ht.ne'] <;> ring

def transverseAbsoluteArray (v : State) (m : ℕ) : ℕ→ℂ[X] :=
  fun j => Polynomial.C (g.transverseFactor c v m)*g.leadingAbsoluteSpatialArray c (m-1) j

theorem transverseAbsoluteArray_spec (v : State) {m : ℕ} (hm : 3≤m) :
    (∀ j,(g.transverseAbsoluteArray c v m j).natDegree≤j) ∧
      HasLogLayers (fun ell => (g.innerCoefficient c v (Real.exp ell) m).2/(Real.exp ell:ℂ)^(m-2))
        (g.transverseAbsoluteArray c v m) := by
  obtain ⟨hQ,h⟩ := g.leadingAbsoluteSpatialArray_spec c (show 2≤m-1 by omega)
  let a := g.transverseFactor c v m
  have hh := logLayers_const_mul h a
  refine ⟨logLayers_const_mul_degree a hQ,logLayers_flat_transfer hh (fun N => ?_)⟩
  apply (g.transverseResidual_flat c v hm N).congr'
  filter_upwards [] with ell
  congr 2
  unfold transverseResidual
  rw [show m-1-1=m-2 by omega]
  ring

theorem transverseAbsoluteArray_unique (v : State) {m : ℕ} (hm : 3≤m)
    {Q : ℕ→ℂ[X]}
    (h : HasLogLayers (fun ell => (g.innerCoefficient c v (Real.exp ell) m).2/(Real.exp ell:ℂ)^(m-2)) Q) :
    Q=g.transverseAbsoluteArray c v m :=
  logLayers_unique h (g.transverseAbsoluteArray_spec c v hm).2

end M15.Normalized.ComplexGeometry.LogGeometry
