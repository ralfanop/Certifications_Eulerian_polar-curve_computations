import UniformLanczos.ActualWeightedHilbert20261130
import Mathlib.Analysis.Complex.Basic

set_option maxHeartbeats 4000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
open UniformLanczos.ActualWeightedHilbert20261130
open UniformLanczos.ActualOrthogonalJacobi20261130
open UniformLanczos.ActualOrthogonalFamily20261129
open UniformLanczos.Rate514ConcreteBridge
namespace UniformLanczos.ActualComplexWeightedHilbert20261201

abbrev ComplexH (M : ℕ) := MeasureTheory.Lp ℂ 2 (weightedMeasure M)

def realEmbed (M : ℕ) : WeightedH M →L[ℝ] ComplexH M :=
  Complex.ofRealCLM.compLpL 2 (weightedMeasure M)

def realPart (M : ℕ) : ComplexH M →L[ℝ] WeightedH M :=
  Complex.reCLM.compLpL 2 (weightedMeasure M)

def imagPart (M : ℕ) : ComplexH M →L[ℝ] WeightedH M :=
  Complex.imCLM.compLpL 2 (weightedMeasure M)

theorem realEmbed_ae (M : ℕ) (v : WeightedH M) :
    realEmbed M v =ᵐ[weightedMeasure M] (fun x => (v x:ℂ)) :=
  Complex.ofRealCLM.coeFn_compLpL v

theorem complex_decomposition (M : ℕ) (v : ComplexH M) :
    v = realEmbed M (realPart M v) + Complex.I • realEmbed M (imagPart M v) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [realEmbed_ae M (realPart M v),realEmbed_ae M (imagPart M v),
    Complex.reCLM.coeFn_compLpL v,Complex.imCLM.coeFn_compLpL v,
    MeasureTheory.Lp.coeFn_add (realEmbed M (realPart M v)) (Complex.I • realEmbed M (imagPart M v)),
    MeasureTheory.Lp.coeFn_smul Complex.I (realEmbed M (imagPart M v))]
    with x h1 h2 h3 h4 h5 h6
  change realPart M v x = (v x).re at h3
  change imagPart M v x = (v x).im at h4
  simp only [Pi.add_apply] at h5
  simp only [Pi.smul_apply,smul_eq_mul] at h6
  rw [h5,h6,h1,h2,h3,h4]
  exact (Complex.re_add_im (v x)).symm.trans (by ring)

theorem complex_inner_real (M : ℕ) (v w : WeightedH M) :
    ⟪realEmbed M v, realEmbed M w⟫_ℂ = (⟪v,w⟫_ℝ:ℂ) := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have he : (∫ x : supportInterval, ((⟪v x,w x⟫_ℝ):ℂ) ∂weightedMeasure M) =
      Complex.ofReal (∫ x : supportInterval, ⟪v x,w x⟫_ℝ ∂weightedMeasure M) :=
    integral_ofReal
  rw [← he]
  apply integral_congr_ae
  filter_upwards [realEmbed_ae M v,realEmbed_ae M w] with x h1 h2
  rw [h1,h2]
  simp [RCLike.inner_apply]

def complexBasisVector (M : ℕ) [Fact (4 ≤ M)] (n : ℕ) : ComplexH M :=
  realEmbed M (basisVector M n)

theorem complex_orthonormal (M : ℕ) [Fact (4 ≤ M)] :
    Orthonormal ℂ (complexBasisVector M) := by
  rw [orthonormal_iff_ite]
  intro i j
  unfold complexBasisVector
  rw [complex_inner_real]
  have h := (orthonormal_iff_ite.mp (actual_orthonormal M)) i j
  rw [h]
  split <;> simp_all

theorem complex_dense_span (M : ℕ) [Fact (4 ≤ M)] :
    ⊤ ≤ (Submodule.span ℂ (Set.range (complexBasisVector M))).topologicalClosure := by
  let S := (Submodule.span ℂ (Set.range (complexBasisVector M))).topologicalClosure
  have hr : ∀ v : WeightedH M, realEmbed M v ∈ S := by
    have hsub : Submodule.span ℝ (Set.range (basisVector M)) ≤
        (S.restrictScalars ℝ).comap (realEmbed M).toLinearMap := by
      apply Submodule.span_le.2
      rintro _ ⟨n,rfl⟩
      change complexBasisVector M n ∈ S
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n,rfl⟩)
    have hc : IsClosed {v : WeightedH M | realEmbed M v ∈ S} :=
      (Submodule.span ℂ (Set.range (complexBasisVector M))).isClosed_topologicalClosure.preimage (realEmbed M).continuous
    intro v
    have hv : v ∈ closure (Submodule.span ℝ (Set.range (basisVector M)) : Set (WeightedH M)) :=
      actual_dense_span M (Submodule.mem_top)
    exact closure_minimal (fun x hx => hsub hx) hc hv
  intro v _
  rw [complex_decomposition M v]
  exact S.add_mem (hr _) (S.smul_mem _ (hr _))

def complexBasis (M : ℕ) [Fact (4 ≤ M)] : HilbertBasis ℕ ℂ (ComplexH M) :=
  HilbertBasis.mk (complex_orthonormal M) (complex_dense_span M)

theorem complexBasis_apply (M : ℕ) [Fact (4 ≤ M)] (n : ℕ) :
    complexBasis M n = complexBasisVector M n :=
  congrFun (HilbertBasis.coe_mk (complex_orthonormal M) (complex_dense_span M)) n

def complexUnitary (M : ℕ) [Fact (4 ≤ M)] :
    ComplexH M ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2 := (complexBasis M).repr

theorem complex_unitary_on_real (M : ℕ) [Fact (4 ≤ M)] (v : WeightedH M) (n : ℕ) :
    complexUnitary M (realEmbed M v) n = ((actualHilbertBasis M).repr v n:ℂ) := by
  unfold complexUnitary
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,complexBasis_apply,actual_basis_apply]
  exact complex_inner_real M _ _

theorem complex_coordinate_memLp (M : ℕ) (v : ComplexH M) :
    MemLp (fun x : supportInterval => ((x:ℝ):ℂ)*v x) 2 (weightedMeasure M) := by
  apply (MeasureTheory.Lp.memLp v).of_le_mul (c := (1/2:ℝ))
    ((Complex.continuous_ofReal.comp continuous_subtype_val).aestronglyMeasurable.mul
      (MeasureTheory.Lp.aestronglyMeasurable v))
  filter_upwards [] with x
  change ‖((x:ℝ):ℂ)*v x‖ ≤ (1/2:ℝ)*‖v x‖
  rw [norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (coordinate_bound x) (norm_nonneg _)

def complexCoordinateVector (M : ℕ) (v : ComplexH M) : ComplexH M :=
  (complex_coordinate_memLp M v).toLp _

theorem complex_coordinate_ae (M : ℕ) (v : ComplexH M) :
    complexCoordinateVector M v =ᵐ[weightedMeasure M] (fun x => ((x:ℝ):ℂ)*v x) :=
  (complex_coordinate_memLp M v).coeFn_toLp

theorem complex_coordinate_norm (M : ℕ) (v : ComplexH M) :
    ‖complexCoordinateVector M v‖ ≤ (1/2:ℝ)*‖v‖ := by
  apply MeasureTheory.Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [complex_coordinate_ae M v] with x hx
  rw [hx,norm_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (coordinate_bound x) (norm_nonneg _)

def complexCoordinate (M : ℕ) : ComplexH M →L[ℂ] ComplexH M :=
  (show ComplexH M →ₗ[ℂ] ComplexH M from
    { toFun := complexCoordinateVector M
      map_add' := by
        intro v w
        apply MeasureTheory.Lp.ext
        filter_upwards [complex_coordinate_ae M (v+w),complex_coordinate_ae M v,
          complex_coordinate_ae M w,MeasureTheory.Lp.coeFn_add v w,
          MeasureTheory.Lp.coeFn_add (complexCoordinateVector M v) (complexCoordinateVector M w)]
          with x h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h4 h5
        rw [h1,h4,h5,h2,h3]
        ring
      map_smul' := by
        intro a v
        apply MeasureTheory.Lp.ext
        filter_upwards [complex_coordinate_ae M (a • v),complex_coordinate_ae M v,
          MeasureTheory.Lp.coeFn_smul a v,MeasureTheory.Lp.coeFn_smul a (complexCoordinateVector M v)]
          with x h1 h2 h3 h4
        simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
        change complexCoordinateVector M (a • v) x = (a • complexCoordinateVector M v) x
        rw [h1,h3,h4,h2]
        ring }).mkContinuous (1/2) (complex_coordinate_norm M)

theorem complex_coordinate_embed (M : ℕ) (v : WeightedH M) :
    complexCoordinate M (realEmbed M v) = realEmbed M (coordinateOperator M v) := by
  apply MeasureTheory.Lp.ext
  filter_upwards [complex_coordinate_ae M (realEmbed M v),realEmbed_ae M v,
    realEmbed_ae M (coordinateOperator M v),coordinate_ae M v] with x h1 h2 h3 h4
  change complexCoordinateVector M (realEmbed M v) x = realEmbed M (coordinateOperator M v) x
  change coordinateOperator M v x = (x:ℝ)*v x at h4
  rw [h1,h2,h3,h4,Complex.ofReal_mul]

def complexJacobi (M : ℕ) [Fact (4 ≤ M)] :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
  (complexUnitary M).toLinearIsometry.toContinuousLinearMap.comp
    ((complexCoordinate M).comp (complexUnitary M).symm.toLinearIsometry.toContinuousLinearMap)

theorem complex_intertwining (M : ℕ) [Fact (4 ≤ M)] (v : ComplexH M) :
    complexJacobi M (complexUnitary M v) = complexUnitary M (complexCoordinate M v) := by
  simp [complexJacobi]

theorem complex_matrix_real (M : ℕ) [Fact (4 ≤ M)] (i j : ℕ) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i =
      (spectralJacobi M (lp.single 2 j (1:ℝ)) i:ℂ) := by
  change (complexBasis M).repr (complexCoordinate M ((complexBasis M).repr.symm (lp.single 2 j (1:ℂ)))) i = _
  rw [HilbertBasis.repr_symm_single,complexBasis_apply]
  unfold complexBasisVector
  rw [complex_coordinate_embed]
  change complexUnitary M (realEmbed M (coordinateOperator M (basisVector M j))) i = _
  rw [complex_unitary_on_real]
  change _ = ((actualHilbertBasis M).repr (coordinateOperator M ((actualHilbertBasis M).repr.symm (lp.single 2 j (1:ℝ)))) i:ℂ)
  rw [actual_unitary_basis]

theorem complex_matrix_diagonal (M : ℕ) [Fact (4 ≤ M)] (i : ℕ) :
    complexJacobi M (lp.single 2 i (1:ℂ)) i = 0 := by
  rw [complex_matrix_real,actual_matrix_diagonal]
  simp

theorem complex_matrix_adjacent (M : ℕ) [Fact (4 ≤ M)] (n : ℕ) :
    complexJacobi M (lp.single 2 n (1:ℂ)) (n+1) = (actualBond M ((n:ℤ)+1):ℂ) := by
  rw [complex_matrix_real,actual_matrix_adjacent]

theorem complex_matrix_offband (M : ℕ) [Fact (4 ≤ M)] (i j : ℕ) (h : j+1 < i) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i = 0 := by
  rw [complex_matrix_real,actual_matrix_offband M i j h]
  simp

theorem complex_matrix_symmetric (M : ℕ) [h : Fact (4 ≤ M)] (i j : ℕ) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i = complexJacobi M (lp.single 2 i (1:ℂ)) j := by
  rw [complex_matrix_real,complex_matrix_real,actual_matrix_entry,actual_matrix_entry]
  congr 1
  congr 1
  ring


/-- Every matrix column, including both off-band orientations and the boundary. -/
theorem complex_matrix_column (M : ℕ) [Fact (4 ≤ M)] (i j : ℕ) :
    complexJacobi M (lp.single 2 j (1:ℂ)) i =
      (if i=j+1 then (actualBond M ((i:ℤ)):ℂ) else 0) +
      (if j=i+1 then (actualBond M ((j:ℤ)):ℂ) else 0) := by
  by_cases h1 : i=j+1
  · subst i
    rw [complex_matrix_adjacent]
    push_cast
    simp [show j ≠ j+1+1 by omega]
  by_cases h2 : j=i+1
  · subst j
    rw [complex_matrix_symmetric,complex_matrix_adjacent]
    push_cast
    simp [show ¬ (i = i+1+1) from by omega]
  rw [if_neg h1,if_neg h2,add_zero]
  rcases lt_trichotomy i j with h|h|h
  · rw [complex_matrix_symmetric]
    exact complex_matrix_offband M j i (by omega)
  · subst j
    exact complex_matrix_diagonal M i
  · exact complex_matrix_offband M i j (by omega)

/-- Literal half-line Jacobi recurrence on all of complex ℓ², not merely
on basis vectors. The zero boundary coefficient follows from actualBond. -/
theorem complex_jacobi_apply (M : ℕ) [Fact (4 ≤ M)]
    (x : lp (fun _ : ℕ => ℂ) 2) (i : ℕ) :
    complexJacobi M x i =
      (actualBond M (i:ℤ):ℂ)*x (i-1) +
        (actualBond M ((i:ℤ)+1):ℂ)*x (i+1) := by
  have hx := lp.hasSum_single (by norm_num : (2:ENNReal) ≠ ⊤) x
  have hT := hx.mapL (complexJacobi M)
  let ev : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun y => y i
        map_add' := by intro a b; rfl
        map_smul' := by intro c y; rfl } 1
      (by intro y; simpa using lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) y i)
  have he := hT.mapL ev
  have hsingle (j : ℕ) :
      complexJacobi M (lp.single 2 j (x j)) i =
        x j * ((if i=j+1 then (actualBond M (i:ℤ):ℂ) else 0) +
          (if j=i+1 then (actualBond M (j:ℤ):ℂ) else 0)) := by
    have hvec : (lp.single 2 j (x j) : lp (fun _ : ℕ => ℂ) 2) =
        (x j : ℂ) • (lp.single 2 j (1:ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
      ext k
      by_cases h : j=k <;> simp [lp.single_apply,h,eq_comm]
    rw [hvec,map_smul]
    change x j * complexJacobi M (lp.single 2 j (1:ℂ)) i = _
    rw [complex_matrix_column]
  have hsum : HasSum (fun j : ℕ => x j * ((if i=j+1 then (actualBond M (i:ℤ):ℂ) else 0) +
          (if j=i+1 then (actualBond M (j:ℤ):ℂ) else 0))) (complexJacobi M x i) := by
    convert he using 1
    funext j
    exact (hsingle j).symm
  rw [← hsum.tsum_eq]
  by_cases hi : i=0
  · subst i
    rw [tsum_eq_single 1]
    · simp [actualBond, mul_comm]
    · intro j hj
      simp [show ¬ (0 = j+1) by omega, show j ≠ 0+1 by omega]
  · have hi' : 0 < i := Nat.pos_of_ne_zero hi
    have heq : ∀ j : ℕ, (if i=j+1 then (actualBond M (i:ℤ):ℂ) else 0) =
        (if j=i-1 then (actualBond M (i:ℤ):ℂ) else 0) := by
      intro j
      by_cases h : i=j+1
      · simp [h]
      · rw [if_neg h,if_neg (by omega : j ≠ i-1)]
    simp_rw [heq,mul_add,mul_ite,mul_zero]
    rw [tsum_add]
    · rw [tsum_eq_single (i-1), tsum_eq_single (i+1)]
      · push_cast
        simp [mul_comm]
      · intro j hj
        simp [hj]
      · intro j hj
        simp [hj]
    · exact summable_of_ne_finset_zero (s:={i-1}) (by intro j hj; simp_all)
    · exact summable_of_ne_finset_zero (s:={i+1}) (by intro j hj; simp_all)

/-- Literal recurrence in the spectral coordinates of the actual weighted measure. -/
theorem complex_unitary_literal (M : ℕ) [Fact (4 ≤ M)] (v : ComplexH M) (i : ℕ) :
    complexUnitary M (complexCoordinate M v) i =
      (actualBond M (i:ℤ):ℂ)*complexUnitary M v (i-1) +
        (actualBond M ((i:ℤ)+1):ℂ)*complexUnitary M v (i+1) := by
  rw [← complex_intertwining,complex_jacobi_apply]


/-- The integral representation is in the actual weighted complex Hilbert space. -/
theorem complex_unitary_integral (M : ℕ) [Fact (4 ≤ M)] (v : ComplexH M) (i : ℕ) :
    complexUnitary M v i =
      ∫ x : supportInterval, ⟪(complexBasis M i) x, v x⟫_ℂ ∂weightedMeasure M := by
  unfold complexUnitary
  rw [HilbertBasis.repr_apply_apply, MeasureTheory.L2.inner_def]

theorem complex_jacobi_integral (M : ℕ) [Fact (4 ≤ M)]
    (v : ComplexH M) (i : ℕ) :
    complexJacobi M (complexUnitary M v) i =
      ∫ x : supportInterval, ⟪(complexBasis M i) x, ((x:ℝ):ℂ)*v x⟫_ℂ ∂weightedMeasure M := by
  rw [complex_intertwining, complex_unitary_integral]
  apply integral_congr_ae
  filter_upwards [complex_coordinate_ae M v] with x hx
  change complexCoordinate M v x = _ at hx
  rw [hx]

end UniformLanczos.ActualComplexWeightedHilbert20261201
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.realEmbed_ae
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_decomposition
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_inner_real
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_orthonormal
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_dense_span
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complexBasis
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complexBasis_apply
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complexUnitary
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_unitary_on_real
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_coordinate_memLp
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_coordinate_ae
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_coordinate_norm
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_coordinate_embed
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_intertwining
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_matrix_real
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_matrix_diagonal
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_matrix_adjacent
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_matrix_offband

#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_matrix_symmetric

#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_matrix_column
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_jacobi_apply
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_unitary_literal

#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_unitary_integral
#print axioms UniformLanczos.ActualComplexWeightedHilbert20261201.complex_jacobi_integral
