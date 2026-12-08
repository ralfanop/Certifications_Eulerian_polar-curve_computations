import M16SmoothedCurrentBridge
import M16GeometricFibres
import M16HodgeDiracCoframe
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The pointwise multiplier of M16 (145) in the global orthonormal
quaternionic coframe. Use actual Euclidean fibre norms and equivalence
classes in L², not the maximum norm on a product of coordinates.
The measure is a parameter on the actual sphere; in the manuscript it
is the round Riemannian volume. The classical volume/trivialization
identifications are kept separate. -/
noncomputable section
open MeasureTheory M16S3Geometry M16S3Frame M16GeometricFibres
open M16SmoothedCurrentBridge M16KreinGraphGap
open scoped ENNReal BigOperators

namespace M16GeometricMultiplier

abbrev FormFibre := EuclideanSpace ℝ (Fin 3)
abbrev SpinFibre := EuclideanSpace ℝ (Fin 4)

def toForm (a : FormFibre) : R3 := (a 0,a 1,a 2)
def toQuat (u : SpinFibre) : Q := (u 0,u 1,u 2,u 3)
def fromQuat (q : Q) : SpinFibre :=
  WithLp.toLp 2 ![q.1,q.2.1,q.2.2.1,q.2.2.2]

theorem from_to_quat (u : SpinFibre) : fromQuat (toQuat u) = u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

theorem to_from_quat (q : Q) : toQuat (fromQuat q) = q := by
  rfl

theorem quat_norm_sq (u : SpinFibre) : qSq (toQuat u) = ‖u‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [qSq,toQuat,Fin.sum_univ_succ] <;> ring

theorem form_norm_sq (a : FormFibre) :
    qSq (imag (toForm a)) = ‖a‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [qSq,imag,toForm,Fin.sum_univ_succ] <;> ring

/-- -i times left Clifford multiplication, using the right quaternionic
complex structure in the certified spin fibre. -/
def geomGamma (a : FormFibre) (u : SpinFibre) : SpinFibre :=
  fromQuat (qMul (qMul (imag (toForm a)) (toQuat u)) (qConj qi))

theorem gamma_clifford (a : FormFibre) (u : SpinFibre) :
    toQuat (geomGamma a u) =
      -M16HodgeDiracCoframe.spinI (M16HodgeDiracCoframe.cliff (toForm a) (toQuat u)) := by
  rw [geomGamma,to_from_quat]
  apply Prod.ext
  · simp [M16HodgeDiracCoframe.spinI,M16HodgeDiracCoframe.cliff,
      M16HodgeDiracCoframe.imagQ,imag,qConj,qi,qMul] <;> ring
  · apply Prod.ext
    · simp [M16HodgeDiracCoframe.spinI,M16HodgeDiracCoframe.cliff,
        M16HodgeDiracCoframe.imagQ,imag,qConj,qi,qMul] <;> ring
    · apply Prod.ext <;> simp [M16HodgeDiracCoframe.spinI,
        M16HodgeDiracCoframe.cliff,M16HodgeDiracCoframe.imagQ,imag,qConj,qi,qMul] <;> ring

/-- Pauli coordinates in the orientation fixed by the quaternionic frame. -/
theorem gamma_pauli (a : FormFibre) (u : SpinFibre) :
    spinCoords (toQuat (geomGamma a u)) =
      pauli (-(a 2)) (-(a 1)) (a 0)
        (spinCoords (toQuat u)).1 (spinCoords (toQuat u)).2 := by
  rw [geomGamma,to_from_quat]
  apply Prod.ext <;> apply Complex.ext <;>
    simp [spinCoords,pauli,imag,toForm,toQuat,qConj,qi,qMul,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem gamma_norm (a : FormFibre) (u : SpinFibre) :
    ‖geomGamma a u‖ = ‖a‖*‖u‖ := by
  have h : ‖geomGamma a u‖^2 = ‖a‖^2*‖u‖^2 := by
    rw [← quat_norm_sq,geomGamma,to_from_quat,qSq_mul,qSq_mul,
      form_norm_sq,quat_norm_sq]
    simp [qConj,qi,qSq]
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow]
  exact h

theorem gamma_add (a b : FormFibre) (u : SpinFibre) :
    geomGamma (a+b) u = geomGamma a u + geomGamma b u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [geomGamma,fromQuat,toForm,toQuat,imag,qMul,qConj,qi,
    PiLp.toLp_apply] <;> ring

theorem gamma_smul (c : ℝ) (a : FormFibre) (u : SpinFibre) :
    geomGamma (c • a) u = c • geomGamma a u := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [geomGamma,fromQuat,toForm,toQuat,imag,qMul,qConj,qi,
    PiLp.toLp_apply,smul_eq_mul] <;> ring

theorem gamma_continuous : Continuous (fun p : FormFibre × SpinFibre =>
    geomGamma p.1 p.2) := by
  unfold geomGamma fromQuat
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp [toForm,toQuat,imag,qMul,qConj,qi] <;> fun_prop

abbrev RoundSphere := {x : Q // qSq x = 1}

abbrev FormL2 (μ : Measure RoundSphere) := Lp FormFibre 2 μ
abbrev SpinL2 (μ : Measure RoundSphere) := Lp SpinFibre 2 μ

variable (μ : Measure RoundSphere)

set_option maxHeartbeats 4000000 in
/-- Measurability of the actual Clifford product, separated from L²
coercion elaboration; in particular this applies to L² representatives. -/
theorem gamma_measurable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (a : Ω → FormFibre) (ψ : Ω → SpinFibre)
    (ha : AEStronglyMeasurable a ν) (hψ : AEStronglyMeasurable ψ ν) :
    AEStronglyMeasurable (fun x => geomGamma (a x) (ψ x)) ν := by
  exact Continuous.comp_aestronglyMeasurable₂ (g := geomGamma)
    (f := a) (f' := ψ) (m := ‹MeasurableSpace Ω›) (m₀ := ‹MeasurableSpace Ω›)
    gamma_continuous ha hψ

theorem gamma_memLp (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) (a : FormL2 μ) :
    MemLp (fun x => geomGamma (a x) (ψ x)) 2 μ := by
  have ha : AEStronglyMeasurable (⇑a : RoundSphere → FormFibre) μ := Lp.aestronglyMeasurable (E := FormFibre) (p := 2) (μ := μ) a
  have hψ : AEStronglyMeasurable (⇑ψ : RoundSphere → SpinFibre) μ := Lp.aestronglyMeasurable (E := SpinFibre) (p := 2) (μ := μ) ψ
  apply (Lp.memLp (C • a)).mono (gamma_measurable μ (⇑a) (⇑ψ) ha hψ)
  filter_upwards [hb,Lp.coeFn_smul C a] with x hx he
  rw [he,gamma_norm,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hC]
  calc
    _ ≤ ‖a x‖*C := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = _ := mul_comm _ _

def backgroundValue (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) (a : FormL2 μ) : SpinL2 μ :=
  (gamma_memLp μ ψ C hC hb a).toLp _

theorem backgroundValue_ae (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) (a : FormL2 μ) :
    backgroundValue μ ψ C hC hb a =ᵐ[μ] fun x => geomGamma (a x) (ψ x) :=
  MemLp.coeFn_toLp _

theorem backgroundValue_norm (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) (a : FormL2 μ) :
    ‖backgroundValue μ ψ C hC hb a‖ ≤ C*‖a‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [backgroundValue_ae μ ψ C hC hb a,hb] with x he hx
  rw [he,gamma_norm]
  calc
    _ ≤ ‖a x‖*C := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- Bounded real-linear Clifford multiplication on equivalence classes,
constructed from the actual background section. -/
def backgroundMap (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) : FormL2 μ →L[ℝ] SpinL2 μ :=
  (show FormL2 μ →ₗ[ℝ] SpinL2 μ from
    { toFun := backgroundValue μ ψ C hC hb
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [backgroundValue_ae μ ψ C hC hb (a+b),
          backgroundValue_ae μ ψ C hC hb a,backgroundValue_ae μ ψ C hC hb b,
          Lp.coeFn_add a b,Lp.coeFn_add (backgroundValue μ ψ C hC hb a)
            (backgroundValue μ ψ C hC hb b)] with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1,h4,h5,h2,h3,gamma_add]
      map_smul' := by
        intro c a
        apply Lp.ext
        filter_upwards [backgroundValue_ae μ ψ C hC hb (c • a),
          backgroundValue_ae μ ψ C hC hb a,Lp.coeFn_smul c a,
          Lp.coeFn_smul c (backgroundValue μ ψ C hC hb a)] with x h1 h2 h3 h4
        change backgroundValue μ ψ C hC hb (c • a) x =
          (c • backgroundValue μ ψ C hC hb a) x
        simp only [Pi.smul_apply] at h3 h4
        rw [h1,h3,h4,h2,gamma_smul] }).mkContinuous C
      (backgroundValue_norm μ ψ C hC hb)

theorem backgroundMap_ae (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) (a : FormL2 μ) :
    backgroundMap μ ψ C hC hb a =ᵐ[μ] fun x => geomGamma (a x) (ψ x) :=
  backgroundValue_ae μ ψ C hC hb a

theorem backgroundMap_bound (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) :
    ‖backgroundMap μ ψ C hC hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (backgroundValue_norm μ ψ C hC hb)

/-- The sharper estimate (147): use the L² norm of the background
and the essential supremum of the heat-smoothed one-form. -/
theorem backgroundMap_heat_bound (ψ : SpinL2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ C) (a : FormL2 μ)
    (K : ℝ) (hK : ∀ᵐ x ∂μ, ‖a x‖ ≤ K) :
    ‖backgroundMap μ ψ C hC hb a‖ ≤ K*‖ψ‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [backgroundMap_ae μ ψ C hC hb a,hK] with x he hx
  rw [he,gamma_norm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

#print axioms from_to_quat
#print axioms to_from_quat
#print axioms quat_norm_sq
#print axioms form_norm_sq
#print axioms gamma_clifford
#print axioms gamma_pauli
#print axioms gamma_norm
#print axioms gamma_add
#print axioms gamma_smul
#print axioms gamma_continuous
#print axioms gamma_measurable
#print axioms gamma_memLp
#print axioms backgroundValue_ae
#print axioms backgroundValue_norm
#print axioms backgroundMap
#print axioms backgroundMap_ae
#print axioms backgroundMap_bound
#print axioms backgroundMap_heat_bound
end M16GeometricMultiplier
