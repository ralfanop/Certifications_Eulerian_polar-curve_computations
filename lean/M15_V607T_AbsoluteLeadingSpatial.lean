import M15_V607T_LeadingSpatial
import M15_V607T_FlatLogTransfer

/-! The absolute log layers of the leading growing spatial sector of
every actual positive-energy parity Taylor coefficient. Every fixed
complex-linear coordinate functional is allowed. -/
noncomputable section
set_option maxHeartbeats 1400000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Polynomial
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def leadingAbsoluteSpatialArray (m : ℕ) : ℕ→ℂ[X] := by
  classical
  exact if h : ∃ Q : ℕ→ℂ[X], (∀ j,(Q j).natDegree≤j) ∧
      HasLogLayers (fun ell => g.spatialMoment c m (Real.exp ell)/(Real.exp ell:ℂ)^(m-1)) Q
  then Classical.choose h else 0

theorem leadingAbsoluteSpatialArray_spec {m : ℕ} (hm : 2≤m) :
    (∀ j,(g.leadingAbsoluteSpatialArray c m j).natDegree≤j) ∧
      HasLogLayers (fun ell => g.spatialMoment c m (Real.exp ell)/(Real.exp ell:ℂ)^(m-1))
        (g.leadingAbsoluteSpatialArray c m) := by
  have h := (g.spatialMoment_absolute_layers c m hm).exists
  unfold leadingAbsoluteSpatialArray
  rw [dif_pos h]
  exact Classical.choose_spec h

def leadingAbsoluteCoefficientArray (v : State) (m : ℕ) (L : State→L[ℂ] ℂ) : ℕ→ℂ[X] :=
  fun j => Polynomial.C (-(g.asymptoticData c v).2*L (leadingSpatialCoefficient m))*
    g.leadingAbsoluteSpatialArray c m j

theorem leadingAbsoluteCoefficientArray_spec (v : State) {m : ℕ} (hm : 2≤m) (L : State→L[ℂ] ℂ) :
    (∀ j,(g.leadingAbsoluteCoefficientArray c v m L j).natDegree≤j) ∧
      HasLogLayers (fun ell => L (g.innerCoefficient c v (Real.exp ell) m)/(Real.exp ell:ℂ)^(m-1))
        (g.leadingAbsoluteCoefficientArray c v m L) := by
  obtain ⟨hQ,h⟩ := g.leadingAbsoluteSpatialArray_spec c hm
  let a := -(g.asymptoticData c v).2*L (leadingSpatialCoefficient m)
  have hh : HasLogLayers (fun ell => a*(g.spatialMoment c m (Real.exp ell)/(Real.exp ell:ℂ)^(m-1)))
      (g.leadingAbsoluteCoefficientArray c v m L) := logLayers_const_mul h a
  refine ⟨logLayers_const_mul_degree a hQ,logLayers_flat_transfer hh (fun N => ?_)⟩
  have hlim := (g.coefficientSpatialResidual_flat c v hm N).const_mul ‖L‖
  simp only [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    positivity
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with ell he
    let b := (Real.exp ell:ℂ)^(m-1)
    have heq : L (g.innerCoefficient c v (Real.exp ell) m)/b-
        a*(g.spatialMoment c m (Real.exp ell)/b)=
      L (b⁻¹ • g.coefficientSpatialResidual c v m (Real.exp ell)) := by
      rw [coefficientSpatialResidual,map_smul,map_add,map_smul]
      simp only [smul_eq_mul]
      dsimp [a]
      rw [div_eq_mul_inv,div_eq_mul_inv]
      ring
    change ell^N*‖L (g.innerCoefficient c v (Real.exp ell) m)/b-a*(g.spatialMoment c m (Real.exp ell)/b)‖≤_
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (L.le_opNorm _) (pow_nonneg he N)).trans_eq (by ring)

theorem leadingAbsoluteCoefficientArray_unique (v : State) {m : ℕ} (hm : 2≤m)
    (L : State→L[ℂ] ℂ) {Q : ℕ→ℂ[X]}
    (h : HasLogLayers (fun ell => L (g.innerCoefficient c v (Real.exp ell) m)/(Real.exp ell:ℂ)^(m-1)) Q) :
    Q=g.leadingAbsoluteCoefficientArray c v m L :=
  logLayers_unique h (g.leadingAbsoluteCoefficientArray_spec c v hm L).2

end M15.Normalized.ComplexGeometry.LogGeometry
