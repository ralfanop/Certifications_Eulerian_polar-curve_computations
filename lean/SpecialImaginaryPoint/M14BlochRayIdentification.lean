import SpecialImaginaryPoint.Section89Certificate
import SpecialImaginaryPoint.BlochMeasureCertificate

/-! M14 eq:bloch-def to eq:bloch-measure. Identify the actual printed
Bloch map with the projective quotient of nonzero spinors, including
the exceptional south pole, and transport time reversal to that quotient.
The affine measure calculation is imported, not repeated. -/
noncomputable section
set_option maxHeartbeats 5000000
namespace Manuscript14.BlochRayIdentification
open Manuscript14Section89 Manuscript14BlochMeasure Matrix
abbrev Spinor := Fin 2 → ℂ
abbrev NonzeroSpinor := {v : Spinor // v≠0}
def rayRel (u v : NonzeroSpinor) : Prop := ∃ c : ℂ,c≠0 ∧ v.val=c • u.val

theorem ray_refl (u : NonzeroSpinor) : rayRel u u := ⟨1,one_ne_zero,(one_smul ℂ u.val).symm⟩

theorem ray_symm (u v : NonzeroSpinor) (h : rayRel u v) : rayRel v u := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
  rw [he,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem ray_trans (u v w : NonzeroSpinor) (h : rayRel u v) (h' : rayRel v w) : rayRel u w := by
  obtain ⟨c,hc,he⟩ := h
  obtain ⟨d,hd,he'⟩ := h'
  exact ⟨d*c,mul_ne_zero hd hc,by rw [he',he,smul_smul]⟩

def raySetoid : Setoid NonzeroSpinor where
  r := rayRel
  iseqv := ⟨ray_refl,fun h=>ray_symm _ _ h,fun h h'=>ray_trans _ _ _ h h'⟩

abbrev Rays := Quotient raySetoid
abbrev Sphere := {v : Fin 3 → ℝ // v 0^2+v 1^2+v 2^2=1}

theorem nrm_pos (u : NonzeroSpinor) : 0<nrm u.val := by
  unfold nrm
  by_contra! h
  have h0 : Complex.normSq (u.val 0)=0 := by linarith [Complex.normSq_nonneg (u.val 0),Complex.normSq_nonneg (u.val 1)]
  have h1 : Complex.normSq (u.val 1)=0 := by linarith [Complex.normSq_nonneg (u.val 0),Complex.normSq_nonneg (u.val 1)]
  apply u.property
  funext i
  fin_cases i
  · exact Complex.normSq_eq_zero.mp h0
  · exact Complex.normSq_eq_zero.mp h1

theorem nrm_smul (c : ℂ) (v : Spinor) : nrm (c • v)=Complex.normSq c*nrm v := by
  simp [nrm,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,mul_add]

theorem num_smul (c : ℂ) (v : Spinor) : blochNum (c • v)=Complex.normSq c • blochNum v := by
  funext i
  fin_cases i <;>
    simp [blochNum,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;> ring

theorem bloch_smul (c : ℂ) (hc : c≠0) (v : NonzeroSpinor) : bloch (c • v.val)=bloch v.val := by
  have hn : Complex.normSq c≠0 := fun h=>hc (Complex.normSq_eq_zero.mp h)
  funext i
  simp only [bloch,nrm_smul,num_smul,Pi.smul_apply,smul_eq_mul]
  field_simp [hn,(nrm_pos v).ne']

theorem bloch_ray_const (u v : NonzeroSpinor) (h : rayRel u v) : bloch u.val=bloch v.val := by
  obtain ⟨c,hc,he⟩ := h
  rw [he,bloch_smul c hc u]

def northChart (z : ℂ) : NonzeroSpinor :=
  ⟨![1,z],by intro h; have he := congrFun h (0:Fin 2); simpa using he⟩

def south : NonzeroSpinor :=
  ⟨![0,1],by intro h; have he := congrFun h (1:Fin 2); simpa using he⟩

def northCoord (u : Spinor) : ℂ := u 1/u 0

theorem chart_coord (z : ℂ) : northCoord (northChart z).val=z := by simp [northCoord,northChart]

theorem chart_ray (u : NonzeroSpinor) (h : u.val 0≠0) :
    rayRel (northChart (northCoord u.val)) u := by
  refine ⟨u.val 0,h,?_⟩
  funext i
  fin_cases i <;> simp [northChart,northCoord,Pi.smul_apply,smul_eq_mul] <;> field_simp [h]

theorem south_ray (u : NonzeroSpinor) (h : u.val 0=0) : rayRel south u := by
  have h1 : u.val 1≠0 := by
    intro he
    apply u.property
    funext i
    fin_cases i <;> assumption
  refine ⟨u.val 1,h1,?_⟩
  funext i
  fin_cases i <;> simp [south,Pi.smul_apply,smul_eq_mul,h]

theorem chart_bloch (z : ℂ) :
    bloch (northChart z).val=![ω1 z,ω2 z,ω3 z] := by
  funext i
  fin_cases i <;>
    simp [bloch,blochNum,nrm,northChart,ω1,ω2,ω3,← Complex.sq_norm]

theorem south_bloch : bloch south.val=![0,0,-1] := by
  funext i
  fin_cases i <;> norm_num [bloch,blochNum,nrm,south]

theorem chart_bloch_injective : Function.Injective (fun z : ℂ=>bloch (northChart z).val) := by
  intro z w h
  change bloch (northChart z).val=bloch (northChart w).val at h
  rw [chart_bloch,chart_bloch] at h
  have h0 := congrFun h (0:Fin 3)
  have h1 := congrFun h (1:Fin 3)
  have h2 := congrFun h (2:Fin 3)
  change ω1 z=ω1 w at h0
  change ω2 z=ω2 w at h1
  change ω3 z=ω3 w at h2
  rw [← chartInv_bloch z,← chartInv_bloch w,h0,h1,h2]

theorem chart_ne_south (z : ℂ) : bloch (northChart z).val≠bloch south.val := by
  intro h
  rw [chart_bloch,south_bloch] at h
  have h2 := congrFun h (2:Fin 3)
  change ω3 z= -1 at h2
  linarith [ω3_gt z]

theorem bloch_fiber (u v : NonzeroSpinor) : bloch u.val=bloch v.val ↔ rayRel u v := by
  constructor
  · intro h
    by_cases hu : u.val 0=0
    · have hr := south_ray u hu
      have hb := bloch_ray_const south u hr
      by_cases hv : v.val 0=0
      · exact ray_trans u south v (ray_symm south u hr) (south_ray v hv)
      · have hvr := chart_ray v hv
        have he := bloch_ray_const _ _ hvr
        exact False.elim (chart_ne_south _ (he.trans (h.symm.trans hb.symm)))
    · have hur := chart_ray u hu
      have he := bloch_ray_const _ _ hur
      by_cases hv : v.val 0=0
      · have hb := bloch_ray_const south v (south_ray v hv)
        exact False.elim (chart_ne_south _ (he.trans (h.trans hb.symm)))
      · have hvr := chart_ray v hv
        have he' := bloch_ray_const _ _ hvr
        have hc := chart_bloch_injective (he.trans (h.trans he'.symm))
        rw [← hc] at hvr
        exact ray_trans u _ v (ray_symm _ _ hur) hvr
  · exact bloch_ray_const u v

def onSphere (u : NonzeroSpinor) : Sphere :=
  ⟨bloch u.val,bloch_unit u.val (nrm_pos u).ne'⟩

def quotientBloch : Rays → Sphere :=
  Quotient.lift onSphere (fun u v h=>Subtype.ext (bloch_ray_const u v h))

theorem quotientBloch_mk (u : NonzeroSpinor) :
    quotientBloch (Quotient.mk raySetoid u)=onSphere u := rfl

theorem quotientBloch_injective : Function.Injective quotientBloch := by
  intro u v h
  induction u using Quotient.inductionOn with
  | _ u =>
    induction v using Quotient.inductionOn with
    | _ v =>
      apply Quotient.sound
      exact (bloch_fiber u v).1 (congrArg Subtype.val h)

theorem sphere_surjective : Function.Surjective onSphere := by
  intro v
  by_cases h : v.val 2= -1
  · have hv := v.property
    rw [h] at hv
    have hx : v.val 0=0 := by nlinarith [sq_nonneg (v.val 1)]
    have hy : v.val 1=0 := by nlinarith [sq_nonneg (v.val 0)]
    refine ⟨south,Subtype.ext ?_⟩
    change bloch south.val=v.val
    rw [south_bloch]
    funext i
    fin_cases i <;> simp [hx,hy,h]
  · let t := (v.val 0,v.val 1,v.val 2)
    have he := bloch_chartInv t v.property h
    refine ⟨northChart (chartInv t),Subtype.ext ?_⟩
    change bloch (northChart (chartInv t)).val=v.val
    rw [chart_bloch]
    funext i
    fin_cases i
    · exact he.1
    · exact he.2.1
    · exact he.2.2

theorem quotientBloch_surjective : Function.Surjective quotientBloch := by
  intro v
  obtain ⟨u,hu⟩ := sphere_surjective v
  exact ⟨Quotient.mk raySetoid u,hu⟩

def blochEquiv : Rays ≃ Sphere :=
  Equiv.ofBijective quotientBloch ⟨quotientBloch_injective,quotientBloch_surjective⟩

theorem theta_nonzero (v : NonzeroSpinor) : Θ v.val≠0 := by
  intro h
  have he := Θ_Θ v.val
  rw [h] at he
  have hz : Θ (0:Spinor)=0 := by funext i; fin_cases i <;> simp [Θ]
  rw [hz] at he
  exact v.property (neg_eq_zero.mp he.symm)

def thetaSpinor (v : NonzeroSpinor) : NonzeroSpinor := ⟨Θ v.val,theta_nonzero v⟩

theorem theta_ray (u v : NonzeroSpinor) (h : rayRel u v) : rayRel (thetaSpinor u) (thetaSpinor v) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨star c,by simpa using hc,?_⟩
  change Θ v.val=star c • Θ u.val
  rw [he]
  funext i
  fin_cases i <;> simp [Θ,Pi.smul_apply,smul_eq_mul,Complex.star_def] <;> ring

def thetaRay : Rays → Rays :=
  Quotient.lift (fun v=>Quotient.mk raySetoid (thetaSpinor v))
    (fun u v h=>Quotient.sound (theta_ray u v h))

theorem thetaRay_involutive : Function.Involutive thetaRay := by
  intro u
  induction u using Quotient.inductionOn with
  | _ v =>
    apply Quotient.sound
    refine ⟨-1,by norm_num,?_⟩
    change v.val=(-1:ℂ) • Θ (Θ v.val)
    rw [Θ_Θ,neg_smul,one_smul,neg_neg]

def antipode (v : Sphere) : Sphere := ⟨-v.val,by simpa [Pi.neg_apply] using v.property⟩

theorem theta_antipode (u : Rays) : quotientBloch (thetaRay u)=antipode (quotientBloch u) := by
  induction u using Quotient.inductionOn with
  | _ v =>
    apply Subtype.ext
    exact bloch_Θ v.val

theorem thetaRay_no_fixed (u : Rays) : thetaRay u≠u := by
  intro h
  have he := theta_antipode u
  rw [h] at he
  have h0 := congrFun (congrArg Subtype.val he) (0:Fin 3)
  have h1 := congrFun (congrArg Subtype.val he) (1:Fin 3)
  have h2 := congrFun (congrArg Subtype.val he) (2:Fin 3)
  change (quotientBloch u).val 0= -(quotientBloch u).val 0 at h0
  change (quotientBloch u).val 1= -(quotientBloch u).val 1 at h1
  change (quotientBloch u).val 2= -(quotientBloch u).val 2 at h2
  have hv := (quotientBloch u).property
  have hz0 : (quotientBloch u).val 0=0 := by linarith
  have hz1 : (quotientBloch u).val 1=0 := by linarith
  have hz2 : (quotientBloch u).val 2=0 := by linarith
  rw [hz0,hz1,hz2] at hv
  norm_num at hv

end Manuscript14.BlochRayIdentification

#print axioms Manuscript14.BlochRayIdentification.rayRel
#print axioms Manuscript14.BlochRayIdentification.ray_refl
#print axioms Manuscript14.BlochRayIdentification.ray_symm
#print axioms Manuscript14.BlochRayIdentification.ray_trans
#print axioms Manuscript14.BlochRayIdentification.raySetoid
#print axioms Manuscript14.BlochRayIdentification.Sphere
#print axioms Manuscript14.BlochRayIdentification.nrm_pos
#print axioms Manuscript14.BlochRayIdentification.nrm_smul
#print axioms Manuscript14.BlochRayIdentification.num_smul
#print axioms Manuscript14.BlochRayIdentification.bloch_smul
#print axioms Manuscript14.BlochRayIdentification.bloch_ray_const
#print axioms Manuscript14.BlochRayIdentification.northChart
#print axioms Manuscript14.BlochRayIdentification.south
#print axioms Manuscript14.BlochRayIdentification.northCoord
#print axioms Manuscript14.BlochRayIdentification.chart_coord
#print axioms Manuscript14.BlochRayIdentification.chart_ray
#print axioms Manuscript14.BlochRayIdentification.south_ray
#print axioms Manuscript14.BlochRayIdentification.chart_bloch
#print axioms Manuscript14.BlochRayIdentification.south_bloch
#print axioms Manuscript14.BlochRayIdentification.chart_bloch_injective
#print axioms Manuscript14.BlochRayIdentification.chart_ne_south
#print axioms Manuscript14.BlochRayIdentification.bloch_fiber
#print axioms Manuscript14.BlochRayIdentification.onSphere
#print axioms Manuscript14.BlochRayIdentification.quotientBloch
#print axioms Manuscript14.BlochRayIdentification.quotientBloch_mk
#print axioms Manuscript14.BlochRayIdentification.quotientBloch_injective
#print axioms Manuscript14.BlochRayIdentification.sphere_surjective
#print axioms Manuscript14.BlochRayIdentification.quotientBloch_surjective
#print axioms Manuscript14.BlochRayIdentification.blochEquiv
#print axioms Manuscript14.BlochRayIdentification.theta_nonzero
#print axioms Manuscript14.BlochRayIdentification.thetaSpinor
#print axioms Manuscript14.BlochRayIdentification.theta_ray
#print axioms Manuscript14.BlochRayIdentification.thetaRay
#print axioms Manuscript14.BlochRayIdentification.thetaRay_involutive
#print axioms Manuscript14.BlochRayIdentification.antipode
#print axioms Manuscript14.BlochRayIdentification.theta_antipode
#print axioms Manuscript14.BlochRayIdentification.thetaRay_no_fixed
