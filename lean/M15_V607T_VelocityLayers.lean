import M15_V607T_LeadingVelocity
import M15_V607T_FlatLogTransfer

/-! Absolute inverse/iterated-logarithm coefficients of the leading
positive-energy spatial derivatives, at every Taylor order m>=2. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def scaledVelocityResidual (v : State) (m : ℕ) (ell : ℝ) : State :=
  ((Real.exp ell:ℂ)^(m-2))⁻¹ • g.velocityCoefficient c v (Real.exp ell) m+
    (g.centralLogPotential c ell 1*(g.asymptoticData c v).2) • leadingSpatialCoefficient m

theorem scaledVelocityResidual_eq (v : State) {m : ℕ} (hm : 2≤m) (ell : ℝ) :
    g.scaledVelocityResidual c v m ell=
      ((Real.exp ell:ℂ)^(m-2))⁻¹ • (g.velocityCoefficient c v (Real.exp ell) m-
        (-(Real.exp ell:ℂ)^(m+2)*g.spatialPotential c (Real.exp ell)*(g.asymptoticData c v).2) • leadingSpatialCoefficient m) := by
  unfold scaledVelocityResidual centralLogPotential
  rw [add_sub_cancel_right,smul_sub,sub_eq_add_neg,← mul_smul]
  congr 1
  rw [← neg_smul,neg_mul]
  congr 1
  have he : (Real.exp ell:ℂ)≠0 := by exact_mod_cast (Real.exp_pos ell).ne'
  rw [show m+2=m-2+4 by omega,pow_add]
  field_simp [he]
  <;> ring

theorem scaledVelocityResidual_flat (v : State) {m : ℕ} (hm : 2≤m) (N : ℕ) :
    Tendsto (fun ell : ℝ => ell^N*‖g.scaledVelocityResidual c v m ell‖) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := g.leadingVelocity_coefficient_error c v
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).const_mul C
  simp only [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    positivity
  · filter_upwards [eventually_ge_atTop (max 0 (Real.log 4))] with ell he
    have he0 : 0≤ell := (le_max_left _ _).trans he
    have he4 : Real.log 4≤ell := (le_max_right _ _).trans he
    let t := Real.exp ell
    have ht : 0<t := Real.exp_pos _
    have ht4 : 4≤t := by
      have H := Real.exp_le_exp.mpr he4
      rwa [Real.exp_log (by norm_num : (0:ℝ)<4)] at H
    rw [g.scaledVelocityResidual_eq c v hm,norm_smul,norm_inv,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.le]
    have H := mul_le_mul_of_nonneg_left (h t ht4 m) (show 0≤(t^(m-2))⁻¹ by positivity)
    have heq : (t^(m-2))⁻¹*(C/t^3*t^m)=C/t := by
      rw [show m=m-2+2 by omega,pow_add]
      field_simp [ht.ne'] <;> ring
    refine (mul_le_mul_of_nonneg_left (H.trans_eq heq) (pow_nonneg he0 N)).trans_eq ?_
    rw [Real.exp_neg]
    dsimp [t]
    ring

theorem scaledVelocity_first_layers (v : State) {m : ℕ} (hm : 2≤m) :
    ∃! Q : ℕ→ℂ[X], (∀ j,(Q j).natDegree≤j) ∧
      HasLogLayers (fun ell =>
        (((Real.exp ell:ℂ)^(m-2))⁻¹ • g.velocityCoefficient c v (Real.exp ell) m).1) Q := by
  obtain ⟨Q,hQ,h⟩ := g.centralLogPotential_jet c
  let a := -(g.asymptoticData c v).2*(leadingSpatialCoefficient m).1
  have hl := logLayers_const_mul (h.scalar_layers (show (1:ℝ)∈Ici 1 from mem_Ici.mpr le_rfl)) a
  let P := fun j => Polynomial.C a*Q j 1
  have hp : ∀ j,(P j).natDegree≤j := logLayers_const_mul_degree a (fun j => hQ.1 j 1)
  have hflat (N : ℕ) : Tendsto (fun ell : ℝ => ell^N*
      ‖(((Real.exp ell:ℂ)^(m-2))⁻¹ • g.velocityCoefficient c v (Real.exp ell) m).1-
        a*g.centralLogPotential c ell 1‖) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (g.scaledVelocityResidual_flat c v hm N)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
      positivity
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg he N)
      have heq : (((Real.exp ell:ℂ)^(m-2))⁻¹ • g.velocityCoefficient c v (Real.exp ell) m).1-
        a*g.centralLogPotential c ell 1=(g.scaledVelocityResidual c v m ell).1 := by
        change _= _+ (g.centralLogPotential c ell 1*(g.asymptoticData c v).2)*(leadingSpatialCoefficient m).1
        dsimp [a]
        ring
      rw [heq]
      exact norm_fst_le _
  have hP := logLayers_flat_transfer hl hflat
  exact ⟨P,⟨hp,hP⟩,fun X hX => logLayers_unique hX.2 hP⟩

end M15.Normalized.ComplexGeometry.LogGeometry
