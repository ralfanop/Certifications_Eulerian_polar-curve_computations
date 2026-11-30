import SpecialImaginaryPoint.EulerianQuaternionBetaMoments
import Mathlib

/-! M14 Theorem 5.6: actual axial Hopf coordinate under the normalized
quaternion sphere measure. Derive its moments from two independent left
rotations, not from assumed angular coordinates or a prescribed density. -/
noncomputable section
namespace Manuscript14.HopfAxial
open M14.EulerianSpin Set Metric MeasureTheory Filter
open scoped Quaternion ENNReal Topology
local instance : MeasurableSpace ℍ := borel ℍ
local instance : BorelSpace ℍ := ⟨rfl⟩
local instance : FiniteDimensional ℝ ℍ :=
  FiniteDimensional.of_injective Quaternion.linearIsometryEquivTuple.toLinearMap
    Quaternion.linearIsometryEquivTuple.injective
local instance : IsFiniteMeasure quaternionHaar :=
  ⟨by rw [quaternionHaar_mass]; norm_num⟩
local instance : CompactSpace (UnitSphere ℍ) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0:ℍ) 1)

abbrev Q := UnitSphere ℍ
def T (q : Q) : ℝ := q.val.re^2+q.val.imI^2
def J (q : Q) : ℝ := q.val.re*q.val.imJ-q.val.imI*q.val.imK
def K (q : Q) : ℝ := q.val.re*q.val.imK+q.val.imI*q.val.imJ

theorem T_range (q : Q) : T q ∈ Icc (0:ℝ) 1 := by
  unfold T
  refine ⟨by positivity, ?_⟩
  nlinarith [quaternion_unit_coordinates q, sq_nonneg q.val.imJ, sq_nonneg q.val.imK]

theorem cross_square (q : Q) : J q^2+K q^2=T q*(1-T q) := by
  unfold J K T
  linear_combination (q.val.re^2+q.val.imI^2)*(quaternion_unit_coordinates q)

theorem T_cont : Continuous T := by
  unfold T
  exact ((Quaternion.continuous_re.comp continuous_subtype_val).pow 2).add
    ((Quaternion.continuous_imI.comp continuous_subtype_val).pow 2)
theorem J_cont : Continuous J := by
  unfold J
  exact ((Quaternion.continuous_re.comp continuous_subtype_val).mul
    (Quaternion.continuous_imJ.comp continuous_subtype_val)).sub
    ((Quaternion.continuous_imI.comp continuous_subtype_val).mul
    (Quaternion.continuous_imK.comp continuous_subtype_val))
theorem K_cont : Continuous K := by
  unfold K
  exact ((Quaternion.continuous_re.comp continuous_subtype_val).mul
    (Quaternion.continuous_imK.comp continuous_subtype_val)).add
    ((Quaternion.continuous_imI.comp continuous_subtype_val).mul
    (Quaternion.continuous_imJ.comp continuous_subtype_val))

def cross (b : Bool) : Q → ℝ := if b then K else J
def rot (b : Bool) (t : ℝ) (q : Q) : Q :=
  quaternionLeft (axisUnit (if b then 2 else 1) t) q

theorem cross_cont (b : Bool) : Continuous (cross b) := by
  cases b <;> simp [cross,J_cont,K_cont]

theorem rot_invariant (b : Bool) (t : ℝ) :
    quaternionHaar.map (rot b t)=quaternionHaar := quaternionHaar_left _

theorem rot_T (b : Bool) (t : ℝ) (q : Q) :
    T (rot b t q)=Real.cos t^2*T q+Real.sin t^2*(1-T q)-
      2*Real.cos t*Real.sin t*cross b q := by
  cases b <;>
    simp [rot,T,cross,J,K,axisUnit,axisQuaternion,quaternionLeft_value,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    linear_combination (Real.sin t)^2*(quaternion_unit_coordinates q)

theorem rot_cross (b : Bool) (t : ℝ) (q : Q) :
    cross b (rot b t q)=(Real.cos t^2-Real.sin t^2)*cross b q+
      Real.sin t*Real.cos t*(2*T q-1) := by
  cases b <;>
    simp [rot,T,cross,J,K,axisUnit,axisQuaternion,quaternionLeft_value,
      Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;>
    linear_combination -(Real.sin t*Real.cos t)*(quaternion_unit_coordinates q)

theorem rot_T_hasDerivAt (b : Bool) (t : ℝ) (q : Q) :
    HasDerivAt (fun u => T (rot b u q)) (-2*cross b (rot b t q)) t := by
  have he : (fun u => T (rot b u q)) =
    fun u => Real.cos u^2*T q+Real.sin u^2*(1-T q)-
      2*Real.cos u*Real.sin u*cross b q := funext fun u => rot_T b u q
  rw [he,rot_cross]
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have h := (((hc.pow 2).mul_const (T q)).add
    ((hs.pow 2).mul_const (1-T q))).sub
    (((hc.const_mul 2).mul hs).mul_const (cross b q))
  convert h using 1
  norm_num
  <;> ring

theorem rot_cross_hasDerivAt (b : Bool) (t : ℝ) (q : Q) :
    HasDerivAt (fun u => cross b (rot b u q)) (2*T (rot b t q)-1) t := by
  have he : (fun u => cross b (rot b u q)) =
      fun u => (Real.cos u^2-Real.sin u^2)*cross b q+
        Real.sin u*Real.cos u*(2*T q-1) := funext fun u => rot_cross b u q
  rw [he,rot_T]
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  have h := (((hc.pow 2).sub (hs.pow 2)).mul_const (cross b q)).add
    ((hs.mul hc).mul_const (2*T q-1))
  convert h using 1
  norm_num
  <;> linear_combination (Real.sin_sq_add_cos_sq t)

theorem cross_abs_le (b : Bool) (q : Q) : |cross b q| ≤ 1 := by
  have h := cross_square q
  have hT := T_range q
  have hc : (cross b q)^2 ≤ 1 := by
    cases b <;> change _ ≤ (1:ℝ) <;>
      simp only [cross, Bool.false_eq_true, ite_false, ite_true] <;>
      nlinarith [hT.2,sq_nonneg (T q),sq_nonneg (J q),sq_nonneg (K q)]
  rw [← sq_abs] at hc
  by_contra! hh
  nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < |cross b q|+1 by positivity)]

def test (b : Bool) (n : ℕ) (t : ℝ) (q : Q) :=
  T (rot b t q)^(n+1)*cross b (rot b t q)
def dtest (b : Bool) (n : ℕ) (t : ℝ) (q : Q) :=
  T (rot b t q)^(n+1)*(2*T (rot b t q)-1)-
    2*((n:ℝ)+1)*T (rot b t q)^n*cross b (rot b t q)^2

theorem test_hasDerivAt (b : Bool) (n : ℕ) (t : ℝ) (q : Q) :
    HasDerivAt (fun u => test b n u q) (dtest b n t q) t := by
  have h := ((rot_T_hasDerivAt b t q).pow (n+1)).mul (rot_cross_hasDerivAt b t q)
  convert h using 1 <;> try rfl
  unfold dtest
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.mul_apply,Pi.pow_apply]
  ring

theorem dtest_bound (b : Bool) (n : ℕ) (t : ℝ) (q : Q) :
    ‖dtest b n t q‖ ≤ 1+2*((n:ℝ)+1) := by
  let p := rot b t q
  have ht := T_range p
  have hc := cross_abs_le b p
  have hp (k : ℕ) : |T p|^k ≤ 1 :=
    pow_le_one₀ (abs_nonneg _) (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have h2 : |2*T p-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have hcross : |cross b p|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hc
  change |T p^(n+1)*(2*T p-1)-2*((n:ℝ)+1)*T p^n*cross b p^2| ≤ _
  calc
    _ ≤ |T p^(n+1)*(2*T p-1)|+|2*((n:ℝ)+1)*T p^n*cross b p^2| := abs_sub _ _
    _ ≤ 1+2*((n:ℝ)+1) := by
      rw [abs_mul,abs_pow,abs_mul,abs_mul,abs_pow,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 2*((n:ℝ)+1))]
      calc
        _ ≤ 1*1+(2*((n:ℝ)+1))*1*1 := by
          gcongr <;> apply hp
        _ = _ := by ring

theorem rot_cont (b : Bool) (t : ℝ) : Continuous (rot b t) :=
  sphereLift_continuous _

theorem test_integral_constant (b : Bool) (n : ℕ) (t : ℝ) :
    (∫ q, test b n t q ∂quaternionHaar)=
      ∫ q, T q^(n+1)*cross b q ∂quaternionHaar := by
  let f : Q → ℝ := fun q => T q^(n+1)*cross b q
  have hf : Continuous f := (T_cont.pow _).mul (cross_cont b)
  have h := integral_map (rot_cont b t).measurable.aemeasurable
    (hf.measurable.aestronglyMeasurable : AEStronglyMeasurable f (quaternionHaar.map (rot b t)))
  rw [rot_invariant] at h
  exact h.symm

theorem dtest_integral_zero (b : Bool) (n : ℕ) :
    (∫ q, dtest b n 0 q ∂quaternionHaar)=0 := by
  have hc (t : ℝ) : Continuous (test b n t) :=
    ((T_cont.comp (rot_cont b t)).pow _).mul ((cross_cont b).comp (rot_cont b t))
  have hd (t : ℝ) : Continuous (dtest b n t) := by
    unfold dtest
    have hT := T_cont.comp (rot_cont b t)
    have hC := (cross_cont b).comp (rot_cont b t)
    exact ((hT.pow _).mul ((hT.const_mul 2).sub continuous_const)).sub
      (((hT.pow _).const_mul _).mul (hC.pow _))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := quaternionHaar) (F := test b n) (F' := dtest b n)
    (x₀ := (0:ℝ)) (s := Set.univ) (bound := fun _ => 1+2*((n:ℝ)+1))
    univ_mem
    (Filter.Eventually.of_forall fun t => (hc t).measurable.aestronglyMeasurable)
    ((hc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hd 0).measurable.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun q t _ => dtest_bound b n t q)
    (integrable_const _)
    (Filter.Eventually.of_forall fun q t _ => test_hasDerivAt b n t q)
  have he : (fun t => ∫ q, test b n t q ∂quaternionHaar) =
      fun _ : ℝ => ∫ q, T q^(n+1)*cross b q ∂quaternionHaar :=
    funext (test_integral_constant b n)
  have hh := h.2
  rw [he] at hh
  exact hh.unique (hasDerivAt_const 0 _)

def moment (n : ℕ) := ∫ q, T q^n ∂quaternionHaar

theorem moment_recurrence (n : ℕ) :
    ((n:ℝ)+3)*moment (n+2)=((n:ℝ)+2)*moment (n+1) := by
  have h0 := dtest_integral_zero false n
  have h1 := dtest_integral_zero true n
  have hrot (b : Bool) (q : Q) : rot b 0 q=q := by
    apply Subtype.ext
    cases b <;> simp [rot,axisUnit,axisQuaternion,quaternionLeft_value] <;>
      change (1:ℍ)*q.val=q.val <;> exact one_mul _
  have hp (q : Q) : dtest false n 0 q+dtest true n 0 q =
      4*T q^(n+2)-2*T q^(n+1)-
        2*((n:ℝ)+1)*(T q^(n+1)-T q^(n+2)) := by
    simp only [dtest,hrot,cross,Bool.false_eq_true,if_false,if_true,pow_succ]
    linear_combination -2*((n:ℝ)+1)*T q^n*(cross_square q)
  have hi (b : Bool) : Integrable (dtest b n 0) quaternionHaar := by
    have hc : Continuous (dtest b n 0) := by
      unfold dtest
      have hT := T_cont.comp (rot_cont b 0)
      have hC := (cross_cont b).comp (rot_cont b 0)
      exact ((hT.pow _).mul ((hT.const_mul 2).sub continuous_const)).sub
        (((hT.pow _).const_mul _).mul (hC.pow _))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : (∫ q, dtest false n 0 q+dtest true n 0 q ∂quaternionHaar)=0 := by
    rw [integral_add (hi false) (hi true),h0,h1,add_zero]
  have hE : (fun q => dtest false n 0 q+dtest true n 0 q) =
      fun q => 4*T q^(n+2)-2*T q^(n+1)-
        2*((n:ℝ)+1)*(T q^(n+1)-T q^(n+2)) := funext hp
  rw [hE] at hI
  have hm (k : ℕ) : Integrable (fun q => T q^k) quaternionHaar :=
    (T_cont.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEq : (fun q : Q => 4*T q^(n+2)-2*T q^(n+1)-
        2*((n:ℝ)+1)*(T q^(n+1)-T q^(n+2))) =
      fun q => (2*((n:ℝ)+3))*T q^(n+2)-(2*((n:ℝ)+2))*T q^(n+1) := by
    funext q
    ring
  rw [hEq,integral_sub ((hm (n+2)).const_mul (2*((n:ℝ)+3)))
    ((hm (n+1)).const_mul (2*((n:ℝ)+2))),integral_const_mul,integral_const_mul] at hI
  unfold moment
  linarith

theorem moment_zero : moment 0=1 := by
  simp [moment,Measure.real,quaternionHaar_mass]

theorem moment_one : moment 1=1/2 := by
  have h := integral_map (rot_cont false (Real.pi/2)).measurable.aemeasurable
    (T_cont.measurable.aestronglyMeasurable : AEStronglyMeasurable T
      (quaternionHaar.map (rot false (Real.pi/2))))
  rw [rot_invariant] at h
  have he : T ∘ rot false (Real.pi/2) = fun q => 1-T q := by
    funext q
    simp [Function.comp_apply,rot_T,Real.sin_pi_div_two,Real.cos_pi_div_two]
  change (∫ q, T q ∂quaternionHaar) =
    ∫ q, (T ∘ rot false (Real.pi/2)) q ∂quaternionHaar at h
  rw [he,integral_sub (integrable_const _)
    (T_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h
  simp [Measure.real,quaternionHaar_mass] at h
  unfold moment
  simp
  linarith

theorem moment_exact (n : ℕ) : moment n=1/((n:ℝ)+1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simpa using moment_zero
    · norm_num
      exact moment_one
    · have h := moment_recurrence n
      rw [ih (n+1) (by omega)] at h
      push_cast at h ⊢
      have hn : (n:ℝ)+2 ≠ 0 := by positivity
      have hn' : (n:ℝ)+3 ≠ 0 := by positivity
      have hden : (n:ℝ)+1+1+1=(n:ℝ)+3 := by ring
      have hden2 : (n:ℝ)+1+1=(n:ℝ)+2 := by ring
      rw [hden2] at h
      rw [hden]
      change moment (n+2)=1/((n:ℝ)+3)
      apply (eq_div_iff hn').2
      have hcancel : ((n:ℝ)+2)*(1/((n:ℝ)+2))=1 := by field_simp [hn]
      rw [hcancel] at h
      linarith

#print axioms moment_zero
#print axioms moment_one
#print axioms moment_exact
#print axioms T_range
#print axioms cross_square
#print axioms T_cont
#print axioms J_cont
#print axioms K_cont
#print axioms cross_cont
#print axioms rot_invariant
#print axioms rot_T
#print axioms rot_cross
#print axioms rot_T_hasDerivAt
#print axioms rot_cross_hasDerivAt
#print axioms cross_abs_le
#print axioms test_hasDerivAt
#print axioms dtest_bound
#print axioms rot_cont
#print axioms test_integral_constant
#print axioms dtest_integral_zero
#print axioms moment_recurrence
end Manuscript14.HopfAxial
