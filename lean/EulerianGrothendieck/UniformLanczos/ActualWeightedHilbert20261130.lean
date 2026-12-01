import UniformLanczos.ActualOrthogonalJacobi20261130
import UniformLanczos.ActualParityMultiplication20261130
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option maxHeartbeats 2000000

noncomputable section
open Polynomial MeasureTheory Set Finset
open scoped ENNReal InnerProductSpace
open EulerianBridge.Saddle
open UniformLanczos.ActualOrthogonalFamily20261129 UniformLanczos.Theorem59
open UniformLanczos.ActualOrthogonalJacobi20261130 UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.ActualParityMultiplication20261130
open UniformLanczos.Lemma513ActualGM UniformLanczos.Lemma513SupportUniform
namespace UniformLanczos.ActualWeightedHilbert20261130

def supportInterval : Set ℝ := Icc (-(1/2:ℝ)) (1/2)
local instance : CompactSpace supportInterval := isCompact_iff_compactSpace.mp isCompact_Icc

def weightedMeasure (M : ℕ) : Measure supportInterval :=
  (Measure.comap (Subtype.val : supportInterval → ℝ) volume).withDensity (fun x : supportInterval => ENNReal.ofReal (gM M x))

instance weightedFinite (M : ℕ) [hM : Fact (4 ≤ M)] :
    IsFiniteMeasure (weightedMeasure M) := by
  have hc : Continuous (fun x : supportInterval => gM M x) :=
    (actual_gM_continuous (by have := hM.out; omega : 3 ≤ M)).comp continuous_subtype_val
  letI : IsFiniteMeasure (Measure.comap (Subtype.val : supportInterval → ℝ) volume) := ⟨by
    rw [comap_subtype_coe_apply (show MeasurableSet supportInterval from measurableSet_Icc)]
    have he : (Subtype.val : supportInterval → ℝ) '' (Set.univ : Set supportInterval) = supportInterval := by
      rw [Set.image_univ,Subtype.range_coe]
    rw [he]
    exact isCompact_Icc.measure_lt_top⟩
  unfold weightedMeasure
  letI := IsLocallyFiniteMeasure.withDensity_ofReal (μ := Measure.comap (Subtype.val : supportInterval → ℝ) volume) hc
  infer_instance

def polyImage (M : ℕ) [Fact (4 ≤ M)] (p : ℝ[X]) : MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
  ContinuousMap.toLp 2 (weightedMeasure M) ℝ (p.toContinuousMapOn supportInterval)

def polyLinear (M : ℕ) [Fact (4 ≤ M)] :
    ℝ[X] →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
  (ContinuousMap.toLp 2 (weightedMeasure M) ℝ).toLinearMap.comp
    (Polynomial.toContinuousMapOnAlgHom supportInterval).toLinearMap

theorem polyLinear_apply (M : ℕ) [Fact (4 ≤ M)] (p : ℝ[X]) :
    polyLinear M p = polyImage M p := rfl

/-- The actual weighted inner product equals the already certified
moment functional, not merely an abstract positive functional. -/
theorem poly_inner (M : ℕ) [h : Fact (4 ≤ M)] (p q : ℝ[X]) :
    ⟪polyImage M p, polyImage M q⟫_ℝ = momentFunctional M h.out (p*q) := by
  unfold polyImage
  rw [ContinuousMap.inner_toLp]
  change (∫ x : supportInterval, q.eval (x:ℝ) * star (p.eval (x:ℝ)) ∂weightedMeasure M) = _
  simp only [star_trivial]
  unfold weightedMeasure
  have hm : Measurable (fun x : supportInterval => ENNReal.ofReal (gM M x)) :=
    ENNReal.measurable_ofReal.comp ((actual_gM_continuous
      (by have := h.out; omega : 3 ≤ M)).comp continuous_subtype_val).measurable
  have ht : ∀ᵐ (x : supportInterval) ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume),
      ENNReal.ofReal (gM M x) < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hm ht
    (fun x : supportInterval => q.eval (x:ℝ) * p.eval (x:ℝ))]
  simp only [ENNReal.toReal_ofReal (actual_gM_nonneg M _),smul_eq_mul]
  change (∫ x : supportInterval, gM M x * (q.eval (x:ℝ) * p.eval (x:ℝ)) ∂(Measure.comap (Subtype.val : supportInterval → ℝ) volume)) = _
  rw [integral_subtype_comap (show MeasurableSet supportInterval from measurableSet_Icc)
    (fun x : ℝ => gM M x * (q.eval (x:ℝ) * p.eval (x:ℝ)))]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    have hx' : (1/2:ℝ) ≤ |x| := by
      by_contra! hlt
      exact hx ⟨(abs_lt.mp hlt).1.le,(abs_lt.mp hlt).2.le⟩
    rw [actual_gM_zero_closed_outside (by have := h.out; omega : 3 ≤ M) hx',zero_mul])]
  change (∫ x : ℝ, gM M x * (q.eval (x:ℝ) * p.eval (x:ℝ))) =
    ∫ x : ℝ, (p*q).eval x*gM M x
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by simp only [Polynomial.eval_mul]; ring)

/-- Stone-Weierstrass on the actual compact support, followed by
density of continuous functions in the actual weighted L². -/
theorem polynomial_dense (M : ℕ) [Fact (4 ≤ M)] :
    DenseRange (polyLinear M) := by
  let T : C(supportInterval,ℝ) →L[ℝ] MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
    ContinuousMap.toLp 2 (weightedMeasure M) ℝ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange (p := 2) (α := supportInterval) (𝕜 := ℝ) (E := ℝ) (μ := weightedMeasure M) (by norm_num)
  have hp : Dense (polynomialFunctions supportInterval : Set C(supportInterval,ℝ)) := by
    rw [dense_iff_closure_eq,← Subalgebra.topologicalClosure_coe,
      polynomialFunctions.topologicalClosure]
    rfl
  have he : Set.range (polyLinear M) =
      T '' (polynomialFunctions supportInterval : Set C(supportInterval,ℝ)) := by
    rw [polynomialFunctions_coe]
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.toContinuousMapOn supportInterval,⟨p,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
  change Dense (Set.range (polyLinear M))
  rw [he]
  intro y
  have hy : y ∈ closure (Set.range T) := hd y
  refine closure_minimal (s := Set.range T) ?_ isClosed_closure hy
  intro y hy
  obtain ⟨x,rfl⟩ := hy
  have hh := image_closure_subset_closure_image T.continuous
    (s := (polynomialFunctions supportInterval : Set C(supportInterval,ℝ)))
  exact hh ⟨x,hp x,rfl⟩

/-- The recursively constructed monic polynomials span every polynomial. -/
theorem family_span (L : ℝ[X] →ₗ[ℝ] ℝ) :
    Submodule.span ℝ (Set.range (family L)) = ⊤ := by
  let S := Submodule.span ℝ (Set.range (family L))
  have hx : ∀ n : ℕ, (X^n : ℝ[X]) ∈ S := by
    intro n
    have hf : (X^n : ℝ[X]) = family L n +
        ∑ i : Fin n, (L (X^n*family L i.val)/L (family L i.val*family L i.val)) • family L i.val := by
      conv_rhs => lhs; rw [family]
      abel
    rw [hf]
    apply S.add_mem (Submodule.subset_span ⟨n,rfl⟩)
    apply S.sum_mem
    intro i _
    exact S.smul_mem _ (Submodule.subset_span ⟨i.val,rfl⟩)
  apply top_unique
  intro p _
  rw [gram_polynomial_sum p (show p.natDegree < p.natDegree+1 by omega)]
  apply S.sum_mem
  intro i _
  rw [← Polynomial.smul_eq_C_mul]
  exact S.smul_mem _ (hx i.val)

def basisVector (M : ℕ) [h : Fact (4 ≤ M)] (n : ℕ) : MeasureTheory.Lp ℝ 2 (weightedMeasure M) :=
  polyImage M (normalized M h.out n)

theorem actual_orthonormal (M : ℕ) [h : Fact (4 ≤ M)] :
    Orthonormal ℝ (basisVector M) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold basisVector
  rw [poly_inner]
  by_cases hij : i=j
  · subst j
    simp [normalized_norm]
  · rw [if_neg hij]
    unfold normalized P
    simp only [smul_mul_assoc,mul_smul_comm,map_smul]
    have ho : momentFunctional M h.out
        (family (momentFunctional M h.out) i * family (momentFunctional M h.out) j) = 0 := by
      rcases lt_or_gt_of_ne hij with hij|hji
      · rw [mul_comm]
        exact family_orthogonal _ (moment_square_pos M h.out) j i hij
      · exact family_orthogonal _ (moment_square_pos M h.out) i j hji
    rw [ho]
    simp

theorem actual_dense_span (M : ℕ) [h : Fact (4 ≤ M)] :
    ⊤ ≤ (Submodule.span ℝ (Set.range (basisVector M))).topologicalClosure := by
  let S := Submodule.span ℝ (Set.range (basisVector M))
  have hf (n : ℕ) : polyLinear M (family (momentFunctional M h.out) n) ∈ S := by
    have hn := normSq_pos M h.out n
    have hs := (Real.sqrt_pos.2 hn).ne'
    have he : family (momentFunctional M h.out) n =
        Real.sqrt (normSq M h.out n) • normalized M h.out n := by
      unfold normalized P
      rw [smul_smul,mul_inv_cancel₀ hs,one_smul]
    rw [he,map_smul]
    exact S.smul_mem _ (Submodule.subset_span ⟨n,rfl⟩)
  have hsub : Submodule.span ℝ (Set.range (family (momentFunctional M h.out))) ≤
      S.comap (polyLinear M) := by
    apply Submodule.span_le.2
    rintro _ ⟨n,rfl⟩
    exact hf n
  rw [family_span] at hsub
  have hr : Set.range (polyLinear M) ⊆ (S : Set (MeasureTheory.Lp ℝ 2 (weightedMeasure M))) := by
    rintro _ ⟨p,rfl⟩
    exact hsub (Submodule.mem_top)
  intro x _
  exact (closure_mono hr) (polynomial_dense M x)

/-- No completeness hypothesis on the family: its actual Hilbert basis
is constructed from the preceding density and inner product proofs. -/
def actualHilbertBasis (M : ℕ) [Fact (4 ≤ M)] :
    HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (weightedMeasure M)) :=
  HilbertBasis.mk (actual_orthonormal M) (actual_dense_span M)

theorem actual_basis_apply (M : ℕ) [Fact (4 ≤ M)] (n : ℕ) :
    actualHilbertBasis M n = basisVector M n := by
  exact congrFun (HilbertBasis.coe_mk (actual_orthonormal M) (actual_dense_span M)) n

theorem actual_unitary_basis (M : ℕ) [Fact (4 ≤ M)] (n : ℕ) :
    (actualHilbertBasis M).repr.symm (lp.single 2 n (1:ℝ)) = basisVector M n := by
  rw [HilbertBasis.repr_symm_single,actual_basis_apply]

abbrev WeightedH (M : ℕ) := MeasureTheory.Lp ℝ 2 (weightedMeasure M)

theorem coordinate_bound (x : supportInterval) : ‖(x:ℝ)‖ ≤ 1/2 := by
  rw [Real.norm_eq_abs,abs_le]
  exact x.property

theorem coordinate_memLp (M : ℕ) (v : WeightedH M) :
    MemLp (fun x : supportInterval => (x:ℝ)*v x) 2 (weightedMeasure M) := by
  apply (MeasureTheory.Lp.memLp v).of_le_mul (c := (1/2:ℝ))
    (continuous_subtype_val.aestronglyMeasurable.mul (MeasureTheory.Lp.aestronglyMeasurable v))
  filter_upwards [] with x
  change ‖(x:ℝ)*v x‖ ≤ (1/2:ℝ)*‖v x‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (coordinate_bound x) (norm_nonneg _)

def coordinateVector (M : ℕ) (v : WeightedH M) : WeightedH M :=
  (coordinate_memLp M v).toLp (fun x => (x:ℝ)*v x)

theorem coordinate_ae (M : ℕ) (v : WeightedH M) :
    coordinateVector M v =ᵐ[weightedMeasure M] (fun x => (x:ℝ)*v x) :=
  (coordinate_memLp M v).coeFn_toLp

theorem coordinate_norm (M : ℕ) (v : WeightedH M) :
    ‖coordinateVector M v‖ ≤ (1/2:ℝ)*‖v‖ := by
  apply MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coordinate_ae M v] with x hx
  rw [hx,norm_mul]
  exact mul_le_mul_of_nonneg_right (coordinate_bound x) (norm_nonneg _)

def coordinateOperator (M : ℕ) : WeightedH M →L[ℝ] WeightedH M :=
  (show WeightedH M →ₗ[ℝ] WeightedH M from
    { toFun := coordinateVector M
      map_add' := by
        intro v w
        apply MeasureTheory.Lp.ext
        filter_upwards [coordinate_ae M (v+w),coordinate_ae M v,coordinate_ae M w,
          MeasureTheory.Lp.coeFn_add v w,MeasureTheory.Lp.coeFn_add (coordinateVector M v) (coordinateVector M w)]
          with x h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        rw [h₁,h₄,h₅,h₂,h₃]
        ring
      map_smul' := by
        intro a v
        apply MeasureTheory.Lp.ext
        filter_upwards [coordinate_ae M (a • v),coordinate_ae M v,
          MeasureTheory.Lp.coeFn_smul a v,MeasureTheory.Lp.coeFn_smul a (coordinateVector M v)]
          with x h₁ h₂ h₃ h₄
        simp only [Pi.smul_apply,smul_eq_mul] at h₃ h₄
        change coordinateVector M (a • v) x = (a • coordinateVector M v) x
        rw [h₁,h₃,h₄,h₂]
        ring }).mkContinuous (1/2) (coordinate_norm M)

theorem coordinate_operator_norm (M : ℕ) : ‖coordinateOperator M‖ ≤ 1/2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (coordinate_norm M)

theorem coordinate_poly (M : ℕ) [Fact (4 ≤ M)] (p : ℝ[X]) :
    coordinateOperator M (polyImage M p) = polyImage M (X*p) := by
  change coordinateVector M (polyImage M p) = polyImage M (X*p)
  apply MeasureTheory.Lp.ext
  filter_upwards [coordinate_ae M (polyImage M p),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (weightedMeasure M) (p.toContinuousMapOn supportInterval),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (weightedMeasure M) ((X*p).toContinuousMapOn supportInterval)]
    with x h₁ h₂ h₃
  change polyImage M p x = p.eval (x:ℝ) at h₂
  change polyImage M (X*p) x = (X*p).eval (x:ℝ) at h₃
  rw [h₁,h₂,h₃,Polynomial.eval_mul,Polynomial.eval_X]

/-- Conjugation by the actual complete orthonormal basis. -/
def spectralJacobi (M : ℕ) [Fact (4 ≤ M)] :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  (actualHilbertBasis M).repr.toLinearIsometry.toContinuousLinearMap.comp
    ((coordinateOperator M).comp
      (actualHilbertBasis M).repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem actual_intertwining (M : ℕ) [Fact (4 ≤ M)] (v : WeightedH M) :
    spectralJacobi M ((actualHilbertBasis M).repr v) =
      (actualHilbertBasis M).repr (coordinateOperator M v) := by
  simp [spectralJacobi]

theorem actual_matrix_entry (M : ℕ) [h : Fact (4 ≤ M)] (i j : ℕ) :
    spectralJacobi M (lp.single 2 j (1:ℝ)) i =
      momentFunctional M h.out (normalized M h.out i*(X*normalized M h.out j)) := by
  change (actualHilbertBasis M).repr
    (coordinateOperator M ((actualHilbertBasis M).repr.symm (lp.single 2 j (1:ℝ)))) i = _
  rw [actual_unitary_basis,HilbertBasis.repr_apply_apply,actual_basis_apply]
  unfold basisVector
  rw [coordinate_poly,poly_inner]

theorem actual_matrix_diagonal (M : ℕ) [h : Fact (4 ≤ M)] (i : ℕ) :
    spectralJacobi M (lp.single 2 i (1:ℝ)) i = 0 := by
  rw [actual_matrix_entry]
  rw [show normalized M h.out i*(X*normalized M h.out i) =
    X*normalized M h.out i*normalized M h.out i by ring]
  unfold normalized P
  exact actual_scaled_diagonal_zero M h.out i _

theorem actual_matrix_adjacent (M : ℕ) [h : Fact (4 ≤ M)] (n : ℕ) :
    spectralJacobi M (lp.single 2 n (1:ℝ)) (n+1) = actualBond M ((n:ℤ)+1) := by
  rw [actual_matrix_entry]
  rw [show normalized M h.out (n+1)*(X*normalized M h.out n) =
    X*normalized M h.out n*normalized M h.out (n+1) by ring]
  exact normalized_adjacent M h.out n

theorem actual_matrix_offband (M : ℕ) [h : Fact (4 ≤ M)] (i j : ℕ) (hij : j+1 < i) :
    spectralJacobi M (lp.single 2 j (1:ℝ)) i = 0 := by
  rw [actual_matrix_entry]
  rw [show normalized M h.out i*(X*normalized M h.out j) =
    X*normalized M h.out j*normalized M h.out i by ring]
  exact normalized_offband M h.out j i hij

end UniformLanczos.ActualWeightedHilbert20261130
#print axioms UniformLanczos.ActualWeightedHilbert20261130.poly_inner
#print axioms UniformLanczos.ActualWeightedHilbert20261130.polynomial_dense
#print axioms UniformLanczos.ActualWeightedHilbert20261130.family_span
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_orthonormal
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_dense_span
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actualHilbertBasis
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_basis_apply
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_unitary_basis

#print axioms UniformLanczos.ActualWeightedHilbert20261130.coordinate_bound
#print axioms UniformLanczos.ActualWeightedHilbert20261130.coordinate_memLp
#print axioms UniformLanczos.ActualWeightedHilbert20261130.coordinate_ae
#print axioms UniformLanczos.ActualWeightedHilbert20261130.coordinate_norm
#print axioms UniformLanczos.ActualWeightedHilbert20261130.coordinate_operator_norm
#print axioms UniformLanczos.ActualWeightedHilbert20261130.coordinate_poly
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_intertwining
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_matrix_entry
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_matrix_diagonal
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_matrix_adjacent
#print axioms UniformLanczos.ActualWeightedHilbert20261130.actual_matrix_offband
