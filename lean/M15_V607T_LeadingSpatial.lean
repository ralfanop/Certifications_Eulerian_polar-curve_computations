import M15_V607T_LeadingVelocity
import M15_V607T_SpatialMoment

/-! Identification of the leading growing spatial coefficient at every
positive even energy order. Its entire inverse/iterated-logarithm array
is inherited from the exact inward moment, up to a radially flat error. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def coefficientSpatialResidual (v : State) (m : ℕ) (d : ℝ) : State :=
  g.innerCoefficient c v d m+
    (g.spatialMoment c m d*(g.asymptoticData c v).2) • leadingSpatialCoefficient m

theorem coefficientSpatialResidual_deriv (v : State) (m : ℕ) {d : ℝ} (hd : 0<d) :
    HasDerivAt (g.coefficientSpatialResidual c v m)
      (g.velocityCoefficient c v d m-
        (-(d:ℂ)^(m+2)*g.spatialPotential c d*(g.asymptoticData c v).2) • leadingSpatialCoefficient m) d := by
  have h := (g.innerCoefficient_derivative c v m hd).add
    (((g.spatialMoment_deriv c m d).mul_const (g.asymptoticData c v).2).smul_const (leadingSpatialCoefficient m))
  convert h using 1
  rw [neg_mul,neg_mul,neg_smul,sub_neg_eq_add]

theorem coefficientSpatialResidual_log_bound (v : State) {m : ℕ} (hm : 2≤m) :
    ∃ C A : ℝ, 0≤C ∧ 0≤A ∧ ∀ ell≥Real.log 4,
      ‖g.coefficientSpatialResidual c v m (Real.exp ell)‖≤
        (A+C*ell)*(Real.exp ell)^(m-2) := by
  obtain ⟨C,hC,h⟩ := g.leadingVelocity_coefficient_error c v
  let F := fun ell : ℝ => g.coefficientSpatialResidual c v m (Real.exp ell)
  let u := Real.log 4
  let A := ‖F u‖
  refine ⟨C,A,hC,norm_nonneg _,fun ell he => ?_⟩
  have hu : 0≤u := Real.log_nonneg (by norm_num)
  let D := fun s : ℝ => Real.exp s •
    (g.velocityCoefficient c v (Real.exp s) m-
      (-(Real.exp s:ℂ)^(m+2)*g.spatialPotential c (Real.exp s)*(g.asymptoticData c v).2) • leadingSpatialCoefficient m)
  have hd (s : ℝ) : HasDerivAt F (D s) s :=
    (g.coefficientSpatialResidual_deriv c v m (Real.exp_pos s)).scomp s (Real.hasDerivAt_exp s)
  have hb (s : ℝ) (hs : s∈Icc u ell) : ‖D s‖≤C*(Real.exp ell)^(m-2) := by
    let t := Real.exp s
    have ht : 0<t := Real.exp_pos _
    have ht4 : 4≤t := by
      have H := Real.exp_le_exp.mpr hs.1
      rwa [Real.exp_log (by norm_num : (0:ℝ)<4)] at H
    unfold D
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    refine (mul_le_mul_of_nonneg_left (h t ht4 m) ht.le).trans ?_
    have heq : t*(C/t^3*t^m)=C*t^(m-2) := by
      rw [show m=m-2+2 by omega,pow_add]
      field_simp [ht.ne'] <;> ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le (Real.exp_le_exp.mpr hs.2) _) hC
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s hs => hb s ⟨hs.1,hs.2.le⟩) ell (show ell∈Icc u ell from ⟨he,le_rfl⟩)
  change ‖F ell-F u‖≤C*(Real.exp ell)^(m-2)*(ell-u) at H
  have he1 : 1≤Real.exp ell := Real.one_le_exp_iff.mpr (hu.trans he)
  have hA : ‖F u‖≤A*(Real.exp ell)^(m-2) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ he1)
  have HH := (norm_sub_le_norm_sub_add_norm_sub (F ell) (F u) 0)
  rw [sub_zero,sub_zero] at HH
  refine HH.trans ((add_le_add H hA).trans ?_)
  calc
    _ = (A+C*(ell-u))*(Real.exp ell)^(m-2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hC hu]) (by positivity)

theorem coefficientSpatialResidual_flat (v : State) {m : ℕ} (hm : 2≤m) (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*
      ‖((Real.exp ell:ℂ)^(m-1))⁻¹ • g.coefficientSpatialResidual c v m (Real.exp ell)‖) atTop (𝓝 0) := by
  obtain ⟨C,A,hC,hA,h⟩ := g.coefficientSpatialResidual_log_bound c v hm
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
    rw [norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg he0 N)
    refine (mul_le_mul_of_nonneg_left (h ell he4) (by positivity)).trans_eq ?_
    rw [show m-1=m-2+1 by omega,pow_succ,Real.exp_neg]
    field_simp [ht.ne'] <;> ring

end M15.Normalized.ComplexGeometry.LogGeometry
