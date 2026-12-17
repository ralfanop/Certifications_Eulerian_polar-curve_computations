import SpecialImaginaryPoint.EulerianJacobiPadeIdentification
import SpecialImaginaryPoint.EulerianPrintedAsymptoticLimits

/-! Actual normalized complex Green column in the finite Jacobi matrix
of M14. The real shifted inverse and the unnormalized recurrence are
already certified. This module identifies the complex matrix inverse,
the endpoint source, and the exact normalized entry. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.ComplexGreenNormalization
open M14.EulerianSpin Matrix
open scoped BigOperators

abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Vec (N : ℕ) := Fin N → ℂ
def complexify (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) : Mat N :=
  A.map (algebraMap ℝ ℂ)

private theorem complexify_mul (N : ℕ) (A B : Matrix (Fin N) (Fin N) ℝ) :
    complexify N (A*B)=complexify N A*complexify N B := by
  ext i j
  simp [complexify,Matrix.mul_apply,map_sum,map_mul]

private theorem complexify_one (N : ℕ) : complexify N 1=1 := by
  ext i j
  by_cases h : i=j <;> simp [complexify,Matrix.one_apply,h]

def J (N : ℕ) : Mat N := complexify N (finiteJacobi N)
def L (N : ℕ) (t : ℝ) : Mat N := 1+((t:ℂ)*Complex.I) • J N
def Lminus (N : ℕ) (t : ℝ) : Mat N := 1-((t:ℂ)*Complex.I) • J N
def S (N : ℕ) (t : ℝ) : Mat N := complexify N (jacobiShift N (t^2))
def R (N : ℕ) (t : ℝ) : Mat N := complexify N (jacobiSpectralResolvent N (t^2))

theorem S_eq (N : ℕ) (t : ℝ) : S N t=1+(t:ℂ)^2 • (J N*J N) := by
  unfold S jacobiShift J
  rw [← complexify_mul]
  ext i j
  simp only [complexify,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    map_add,map_mul,map_pow,smul_eq_mul]
  change ((1 : Matrix (Fin N) (Fin N) ℝ) i j : ℂ) +
    (t:ℂ)^2 * ((finiteJacobi N*finiteJacobi N) i j : ℂ) =
    (1 : Mat N) i j + (t:ℂ)^2 * ((finiteJacobi N*finiteJacobi N) i j : ℂ)
  have he := congrFun (congrFun (complexify_one N) i) j
  exact congrArg (fun z : ℂ => z+(t:ℂ)^2*((finiteJacobi N*finiteJacobi N) i j:ℂ)) he


theorem L_factor (N : ℕ) (t : ℝ) : L N t*Lminus N t=S N t := by
  rw [S_eq]
  unfold L Lminus
  simp only [Matrix.add_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  have hc : ((t:ℂ)*Complex.I)*((t:ℂ)*Complex.I)=-(t:ℂ)^2 := by
    linear_combination (t:ℂ)^2*Complex.I_sq
  rw [smul_add,smul_smul,hc,neg_smul]
  abel

theorem L_factor_reverse (N : ℕ) (t : ℝ) : Lminus N t*L N t=S N t := by
  rw [S_eq]
  unfold L Lminus
  simp only [Matrix.sub_mul,Matrix.mul_add,one_mul,mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  have hc : ((t:ℂ)*Complex.I)*((t:ℂ)*Complex.I)=-(t:ℂ)^2 := by
    linear_combination (t:ℂ)^2*Complex.I_sq
  rw [smul_sub,smul_smul,hc,neg_smul]
  abel

theorem S_R (N : ℕ) (t : ℝ) : S N t*R N t=1 := by
  unfold S R
  rw [← complexify_mul,jacobiShift_mul_spectralResolvent N (t^2) (sq_nonneg t),complexify_one]

theorem R_S (N : ℕ) (t : ℝ) : R N t*S N t=1 := by
  unfold S R
  rw [← complexify_mul,jacobiSpectralResolvent_mul_shift N (t^2) (sq_nonneg t),complexify_one]

def C (N : ℕ) (t : ℝ) : Mat N := Lminus N t*R N t

theorem L_C (N : ℕ) (t : ℝ) : L N t*C N t=1 := by
  unfold C
  rw [← Matrix.mul_assoc,L_factor,S_R]

theorem leftCandidate_L (N : ℕ) (t : ℝ) : (R N t*Lminus N t)*L N t=1 := by
  rw [Matrix.mul_assoc,L_factor_reverse,R_S]

theorem C_eq_leftCandidate (N : ℕ) (t : ℝ) : C N t=R N t*Lminus N t := by
  calc
    C N t = 1*C N t := by rw [one_mul]
    _ = ((R N t*Lminus N t)*L N t)*C N t := by rw [leftCandidate_L]
    _ = R N t*Lminus N t := by rw [Matrix.mul_assoc,L_C,mul_one]

theorem C_L (N : ℕ) (t : ℝ) : C N t*L N t=1 := by
  rw [C_eq_leftCandidate,leftCandidate_L]

theorem C_inverse (N : ℕ) (t : ℝ) : C N t=(L N t)⁻¹ :=
  (Matrix.inv_eq_right_inv (L_C N t)).symm

theorem L_nonsingular (N : ℕ) (t : ℝ) : IsUnit (L N t).det := by
  have h := congrArg Matrix.det (L_C N t)
  rw [Matrix.det_mul,Matrix.det_one] at h
  exact isUnit_iff_exists_inv.mpr ⟨(C N t).det,h⟩

def solve (N : ℕ) (t : ℝ) (f : Vec N) : Vec N := C N t *ᵥ f

theorem solve_equation (N : ℕ) (t : ℝ) (f : Vec N) :
    L N t *ᵥ solve N t f=f := by
  unfold solve
  rw [Matrix.mulVec_mulVec,L_C,Matrix.one_mulVec]

theorem solve_unique (N : ℕ) (t : ℝ) (f v : Vec N)
    (hv : L N t *ᵥ v=f) : v=solve N t f := by
  unfold solve
  rw [← hv,Matrix.mulVec_mulVec,C_L,Matrix.one_mulVec]

theorem solve_exists_unique (N : ℕ) (t : ℝ) (f : Vec N) :
    ∃! v : Vec N,L N t *ᵥ v=f :=
  ⟨solve N t f,solve_equation N t f,fun v hv=>solve_unique N t f v hv⟩

def denom (N : ℕ) (t : ℝ) : ℝ := contEval (t^2/4) N

theorem denom_pos (N : ℕ) (t : ℝ) : 0<denom N t :=
  (contEval_positive_pair _ (by positivity) N).1

def delta (N : ℕ) : Vec N := fun i=>if i.val=0 then 1 else 0
def normalizedColumn (N : ℕ) (t : ℝ) : Vec N :=
  fun i=>greenColumn t N i.val/(denom N t:ℂ)

theorem source_exact (N : ℕ) (t : ℝ) (i : Fin N) :
    (greenSource t N i:ℂ)=(denom N t:ℂ)*delta N i := by
  by_cases h : i.val=0 <;> simp [greenSource,denom,delta,h]

theorem column_action (N : ℕ) (t : ℝ) (i : Fin N) :
    (J N *ᵥ (fun j : Fin N=>greenColumn t N j.val)) i =
      (1/2:ℂ)*((if i.val=0 then 0 else greenColumn t N (i.val-1))+
        greenColumn t N (i.val+1)) := by
  apply Complex.ext
  · simp only [J, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
    change (∑ j : Fin N, (complexify N (finiteJacobi N) i j*greenColumn t N j.val).re)=_
    simp only [complexify,Matrix.map_apply,show (algebraMap ℝ ℂ) = Complex.ofReal from rfl,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    have h := greenReal_action t N i
    change (∑ j : Fin N,finiteJacobi N i j*(greenColumn t N j.val).re)=_ at h
    rw [h]
    by_cases hi : i.val=0 <;> simp [hi,Complex.mul_re,Complex.add_re] <;> ring
  · simp only [J, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
    change (∑ j : Fin N, (complexify N (finiteJacobi N) i j*greenColumn t N j.val).im)=_
    simp only [complexify,Matrix.map_apply,show (algebraMap ℝ ℂ) = Complex.ofReal from rfl,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero]
    have h := greenImag_action t N i
    change (∑ j : Fin N,finiteJacobi N i j*(greenColumn t N j.val).im)=_ at h
    rw [h]
    by_cases hi : i.val=0 <;> simp [hi,Complex.mul_im,Complex.add_im] <;> ring

theorem unnormalized_equation (N : ℕ) (t : ℝ) :
    L N t *ᵥ (fun j : Fin N=>greenColumn t N j.val)=(denom N t:ℂ) • delta N := by
  funext i
  unfold L
  rw [Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [column_action]
  have h := greenColumn_equation t N i
  rw [source_exact] at h
  unfold greenZ at h
  linear_combination h

theorem normalized_equation (N : ℕ) (t : ℝ) :
    L N t *ᵥ normalizedColumn N t=delta N := by
  have hc : normalizedColumn N t=(denom N t:ℂ)⁻¹ •
      (fun j : Fin N=>greenColumn t N j.val) := by
    funext i
    simp [normalizedColumn,div_eq_mul_inv,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hc,Matrix.mulVec_smul,unnormalized_equation,smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (denom_pos N t).ne'),one_smul]

theorem normalized_solution (N : ℕ) (t : ℝ) :
    normalizedColumn N t=solve N t (delta N) :=
  solve_unique N t _ _ (normalized_equation N t)

theorem normalized_inverse_entry (N : ℕ) (t : ℝ) (hN : 0<N) (i : Fin N) :
    normalizedColumn N t i=((L N t)⁻¹) i ⟨0,hN⟩ := by
  rw [normalized_solution,solve,C_inverse]
  change (∑ j : Fin N,((L N t)⁻¹) i j*delta N j)=_
  rw [Finset.sum_eq_single (⟨0,hN⟩ : Fin N)]
  · simp [delta]
  · intro j _ hj
    have hz : j.val≠0 := fun hz=>hj (Fin.ext hz)
    simp [delta,hz]
  · simp

theorem normalized_explicit (N : ℕ) (t : ℝ) (i : Fin N) :
    normalizedColumn N t i=greenZ t^i.val*(contEval (t^2/4) (N-1-i.val):ℂ)/(denom N t:ℂ) := by
  unfold normalizedColumn
  rw [greenColumn_inside t N i.val i.isLt]

theorem normalized_first (N : ℕ) (t : ℝ) (hN : 0<N) :
    normalizedColumn N t ⟨0,hN⟩=(contEval (t^2/4) (N-1):ℂ)/(denom N t:ℂ) := by
  unfold normalizedColumn
  rw [greenColumn_zero t N hN]

theorem normalized_last (N : ℕ) (t : ℝ) (hN : 0<N) :
    normalizedColumn N t ⟨N-1,by omega⟩=greenZ t^(N-1)/(denom N t:ℂ) := by
  rw [normalized_explicit]
  simp [contEval_zero]

theorem first_real (N : ℕ) (t : ℝ) (hN : 0<N) :
    (normalizedColumn N t ⟨0,hN⟩).re=jacobiSpectralScalar N (t^2) := by
  rw [normalized_first,← Complex.ofReal_div,Complex.ofReal_re,green_resolvent_continuant t N hN]
  rfl

theorem first_imag_zero (N : ℕ) (t : ℝ) (hN : 0<N) :
    (normalizedColumn N t ⟨0,hN⟩).im=0 := by
  rw [normalized_first,← Complex.ofReal_div,Complex.ofReal_im]

theorem first_inverse_scalar (N : ℕ) (t : ℝ) (hN : 0<N) :
    ((L N t)⁻¹) ⟨0,hN⟩ ⟨0,hN⟩=(jacobiSpectralScalar N (t^2):ℂ) := by
  rw [← normalized_inverse_entry N t hN]
  apply Complex.ext
  · exact first_real N t hN
  · exact first_imag_zero N t hN

theorem first_inverse_pade (n : ℕ) (t : ℝ) :
    ((L (n+1) t)⁻¹) ⟨0,by omega⟩ ⟨0,by omega⟩ =
      (padeIter (haarPadeParameter (t^2)) n:ℂ) := by
  rw [first_inverse_scalar,jacobi_pade_all_nonneg _ (sq_nonneg t)]

theorem Lminus_neg (N : ℕ) (t : ℝ) : Lminus N t=L N (-t) := by
  unfold Lminus L
  push_cast
  rw [neg_mul,neg_smul,sub_eq_add_neg]

theorem R_even (N : ℕ) (t : ℝ) : R N (-t)=R N t := by simp [R]

theorem C_sum (N : ℕ) (t : ℝ) : C N t+C N (-t)=2 • R N t := by
  unfold C
  rw [R_even]
  unfold Lminus
  push_cast
  rw [neg_mul,neg_smul]
  rw [← Matrix.add_mul]
  have he : (1:Mat N)-((t:ℂ)*Complex.I) • J N+(1-(-(((t:ℂ)*Complex.I) • J N)))=2 • (1:Mat N) := by abel
  rw [he,← Nat.cast_smul_eq_nsmul ℂ,Matrix.smul_mul,one_mul]
  norm_num [two_smul, two_mul]

theorem C_difference (N : ℕ) (t : ℝ) :
    C N t-C N (-t)=(-2*(t:ℂ)*Complex.I) • (J N*R N t) := by
  unfold C
  rw [R_even]
  unfold Lminus
  push_cast
  rw [neg_mul,neg_smul,← Matrix.sub_mul]
  have he : (1:Mat N)-((t:ℂ)*Complex.I) • J N-(1-(-(((t:ℂ)*Complex.I) • J N)))=
      (-2*(t:ℂ)*Complex.I) • J N := by
    rw [show (-2*(t:ℂ)*Complex.I)= -((t:ℂ)*Complex.I)-((t:ℂ)*Complex.I) by ring,sub_smul,neg_smul]
    abel
  rw [he,Matrix.smul_mul]

end Manuscript14.ComplexGreenNormalization

#print axioms Manuscript14.ComplexGreenNormalization.complexify
#print axioms Manuscript14.ComplexGreenNormalization.J
#print axioms Manuscript14.ComplexGreenNormalization.L
#print axioms Manuscript14.ComplexGreenNormalization.Lminus
#print axioms Manuscript14.ComplexGreenNormalization.S
#print axioms Manuscript14.ComplexGreenNormalization.R
#print axioms Manuscript14.ComplexGreenNormalization.S_eq
#print axioms Manuscript14.ComplexGreenNormalization.L_factor
#print axioms Manuscript14.ComplexGreenNormalization.L_factor_reverse
#print axioms Manuscript14.ComplexGreenNormalization.S_R
#print axioms Manuscript14.ComplexGreenNormalization.R_S
#print axioms Manuscript14.ComplexGreenNormalization.C
#print axioms Manuscript14.ComplexGreenNormalization.L_C
#print axioms Manuscript14.ComplexGreenNormalization.leftCandidate_L
#print axioms Manuscript14.ComplexGreenNormalization.C_eq_leftCandidate
#print axioms Manuscript14.ComplexGreenNormalization.C_L
#print axioms Manuscript14.ComplexGreenNormalization.C_inverse
#print axioms Manuscript14.ComplexGreenNormalization.L_nonsingular
#print axioms Manuscript14.ComplexGreenNormalization.solve
#print axioms Manuscript14.ComplexGreenNormalization.solve_equation
#print axioms Manuscript14.ComplexGreenNormalization.solve_unique
#print axioms Manuscript14.ComplexGreenNormalization.solve_exists_unique
#print axioms Manuscript14.ComplexGreenNormalization.denom
#print axioms Manuscript14.ComplexGreenNormalization.denom_pos
#print axioms Manuscript14.ComplexGreenNormalization.delta
#print axioms Manuscript14.ComplexGreenNormalization.normalizedColumn
#print axioms Manuscript14.ComplexGreenNormalization.source_exact
#print axioms Manuscript14.ComplexGreenNormalization.column_action
#print axioms Manuscript14.ComplexGreenNormalization.unnormalized_equation
#print axioms Manuscript14.ComplexGreenNormalization.normalized_equation
#print axioms Manuscript14.ComplexGreenNormalization.normalized_solution
#print axioms Manuscript14.ComplexGreenNormalization.normalized_inverse_entry
#print axioms Manuscript14.ComplexGreenNormalization.normalized_explicit
#print axioms Manuscript14.ComplexGreenNormalization.normalized_first
#print axioms Manuscript14.ComplexGreenNormalization.normalized_last
#print axioms Manuscript14.ComplexGreenNormalization.first_real
#print axioms Manuscript14.ComplexGreenNormalization.first_imag_zero
#print axioms Manuscript14.ComplexGreenNormalization.first_inverse_scalar
#print axioms Manuscript14.ComplexGreenNormalization.first_inverse_pade
#print axioms Manuscript14.ComplexGreenNormalization.Lminus_neg
#print axioms Manuscript14.ComplexGreenNormalization.R_even
#print axioms Manuscript14.ComplexGreenNormalization.C_sum
#print axioms Manuscript14.ComplexGreenNormalization.C_difference
