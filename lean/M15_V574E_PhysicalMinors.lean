import M15_V574E_Wronskian
import M15_V574D_SignedOperator

/-! The rescaled multiplier really gives the physical weighted kernel
minors, and agrees with the previously certified signed real boundary. -/
noncomputable section
set_option maxHeartbeats 1300000
open MeasureTheory Filter Topology Set Matrix BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm.ComplexWave
open Parametric (couplingWeight couplingWeight_norm couplingWeight_cont)
variable (k : UpperWave) (base : Profile)

def physicalMinor {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) : ℂ :=
  (Matrix.of fun i j => physicalGreen k (x i) (x j)*couplingWeight base σ z (x j)).det

theorem physicalMinor_eq {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) :
    physicalMinor k base σ z x = weightedMinor k (scaledWeight k base σ z) x := by
  unfold physicalMinor weightedMinor
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => freeGreen k (x i) (x j)
  let w : Fin n → ℂ := fun j => scaledWeight k base σ z (x j)
  have he : (Matrix.of fun i j => physicalGreen k (x i) (x j)*couplingWeight base σ z (x j)) =
      Matrix.of fun i j => w j*A i j := by
    ext i j
    change freeGreen k (x i) (x j)/k.q*couplingWeight base σ z (x j) = _ 
    change _ = (couplingWeight base σ z (x j)/k.q)*freeGreen k (x i) (x j)
    ring
  rw [he,Matrix.det_mul_row,mul_comm]

def physicalTerm (σ : ℝ) (z : ℂ) (n : ℕ) : ℂ :=
    (∫ x, physicalMinor k base σ z x ∂productMeasure (n+1) base.measure)/((n+1).factorial:ℂ)

theorem physicalTerm_eq (σ : ℝ) (z : ℂ) (n : ℕ) :
    physicalTerm k base σ z n = fullFredholmTerm k n base.measure (scaledWeight k base σ z) := by
  unfold physicalTerm fullFredholmTerm
  simp_rw [physicalMinor_eq]

theorem determinant_full_minors (σ : ℝ) (z : ℂ) :
    determinant k base σ z = 1 + ∑' n : ℕ, physicalTerm k base σ z n := by
  unfold determinant minorDet
  simp_rw [physicalTerm_eq]

theorem physicalTerm_norm_summable (σ : ℝ) (z : ℂ) :
    Summable (fun n => ‖physicalTerm k base σ z n‖) := by
  simp_rw [physicalTerm_eq]
  exact minor_norm_summable k base σ z

theorem wronskian_full_minors (σ : ℝ) (z : ℂ) (x : ℝ) :
    wronskian k base σ z x = 2*Complex.I*k.q*(1 + ∑' n : ℕ, physicalTerm k base σ z n) := by
  rw [wronskian_identity,determinant_full_minors]

def physicalBoundedKernel (σ : ℝ) (z : ℂ) : BoundedKernel where
  k x y := physicalGreen k x y*couplingWeight base σ z y
  measurable_k := by
    have h : Continuous (fun xy : ℝ × ℝ => physicalGreen k xy.1 xy.2) := by
      unfold physicalGreen freeGreen waveKernel
      fun_prop
    exact h.stronglyMeasurable.mul ((couplingWeight_cont base σ z).stronglyMeasurable.comp_measurable measurable_snd)
  bound := (1/(2*‖k.q‖))*(1+‖(σ:ℂ)*z‖)
  bound_nonneg := by positivity
  norm_le x y := by
    rw [norm_mul]
    exact mul_le_mul (physicalGreen_norm k x y) (couplingWeight_norm base σ z y) (norm_nonneg _) (by positivity)

def physicalOperator (σ : ℝ) (z : ℂ) : Ltwo base.measure →L[ℂ] Ltwo base.measure :=
  (physicalBoundedKernel k base σ z).op base.measure

theorem physicalOperator_ae (σ : ℝ) (z : ℂ) (f : Ltwo base.measure) :
    (fun x => physicalOperator k base σ z f x) =ᵐ[base.measure]
      fun x => ∫ y, physicalGreen k x y*couplingWeight base σ z y*f y ∂base.measure :=
  ((physicalBoundedKernel k base σ z).toL2 base.measure).operator_ae f

def realWave (q : ℝ) (hq : q ≠ 0) : UpperWave :=
  ⟨(q:ℂ),by simp, by exact_mod_cast hq⟩

theorem realWave_green (q : ℝ) (hq : q ≠ 0) (x y : ℝ) :
    physicalGreen (realWave q hq) x y = Parametric.General.signedGreen q x y := by
  rw [physicalGreen_exact]
  rfl

theorem realWave_minor (q : ℝ) (hq : q ≠ 0) {n : ℕ} (σ : ℝ) (z : ℂ) (x : TupleSpace n) :
    physicalMinor (realWave q hq) base σ z x = Parametric.General.signedPhysicalMinor base q σ z x := by
  unfold physicalMinor Parametric.General.signedPhysicalMinor
  simp_rw [realWave_green]
  rw [mul_comm,← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [mul_comm]

theorem realWave_det (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    determinant (realWave q hq) base σ z = Parametric.General.signedDet base q hq σ z := by
  rw [determinant_full_minors,Parametric.General.signedDet_full_minors]
  unfold physicalTerm Parametric.General.signedMinorTerm
  simp_rw [realWave_minor]

theorem realWave_wronskian (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) (x : ℝ) :
    wronskian (realWave q hq) base σ z x = Parametric.General.signedWronskian base q hq σ z x := by
  rw [wronskian_identity,Parametric.General.signedWronskian_identity,realWave_det]
  rfl

theorem realWave_operator (q : ℝ) (hq : q ≠ 0) (σ : ℝ) (z : ℂ) :
    physicalOperator (realWave q hq) base σ z = Parametric.General.signedPhysicalOperator base q hq σ z := by
  ext f
  filter_upwards [physicalOperator_ae (realWave q hq) base σ z f,
    Parametric.General.signedPhysicalOperator_ae base q hq σ z f] with x hx hy
  rw [hx,hy]
  simp_rw [realWave_green]

end M15.Jost522.Fredholm.ComplexWave
