import SpecialImaginaryPoint.M14SobolevCoreIdentification
import SpecialImaginaryPoint.M14DifferentialModes

/-! Definition 6.1 and the DD/DN spectral formulas: literal L²
representatives of the previously certified classical modes, with
both weak derivative graph conditions and the second-order eigenvalue
identity. This is a domain-inclusion result, not completeness of the
spectral family or the full W²,² identification. -/
noncomputable section
set_option maxHeartbeats 4000000
namespace Manuscript14.WeakDifferentialModes
open Manuscript14.WeakSobolev Manuscript14.SobolevCoreIdentification
open Manuscript14.DifferentialModes Manuscript14.RelativeZeta
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

def cmode (k : ℝ) (x : ℝ) : ℂ := (mode k x:ℂ)
def cvelocity (k : ℝ) (x : ℝ) : ℂ := (k*Real.cos (k*x):ℝ)
def cacceleration (k : ℝ) (x : ℝ) : ℂ := -(k^2:ℝ)*cmode k x

theorem cmode_smooth (k : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (cmode k) := by
  unfold cmode mode
  exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

theorem cmode_hasDerivAt (k x : ℝ) :
    HasDerivAt (cmode k) (cvelocity k x) x :=
  (mode_derivative k x).ofReal_comp

theorem cvelocity_hasDerivAt (k x : ℝ) :
    HasDerivAt (cvelocity k) (cacceleration k x) x := by
  have hk : HasDerivAt (fun t : ℝ=>k*t) k x := by
    simpa using (hasDerivAt_id x).const_mul k
  have he := (((Real.hasDerivAt_cos (k*x)).comp x hk).const_mul k).ofReal_comp
  convert he using 1
  · funext y
    rfl
  · unfold cacceleration cmode mode
    push_cast
    ring

theorem cmode_deriv (k : ℝ) : deriv (cmode k)=cvelocity k :=
  funext fun x=>(cmode_hasDerivAt k x).deriv

theorem cmode_second (k : ℝ) : deriv (deriv (cmode k))=cacceleration k := by
  rw [cmode_deriv]
  exact funext fun x=>(cvelocity_hasDerivAt k x).deriv

def modeValue (L k : ℝ) : H L := repr L (cmode k) (cmode_smooth k 1).continuous
def modeVelocity (L k : ℝ) : H L := repr L (cvelocity k) (by unfold cvelocity; fun_prop)
def modeAcceleration (L k : ℝ) : H L := repr L (cacceleration k) (by unfold cacceleration; exact continuous_const.mul (cmode_smooth k 1).continuous)

theorem modeValue_ae (L k : ℝ) : (modeValue L k : ℝ → ℂ)=ᵐ[intervalMeasure L] cmode k :=
  repr_ae _ _ _

theorem modeVelocity_ae (L k : ℝ) : (modeVelocity L k : ℝ → ℂ)=ᵐ[intervalMeasure L] cvelocity k :=
  repr_ae _ _ _

theorem modeAcceleration_ae (L k : ℝ) : (modeAcceleration L k : ℝ → ℂ)=ᵐ[intervalMeasure L] cacceleration k :=
  repr_ae _ _ _

theorem modeAcceleration_eq (L k : ℝ) :
    modeAcceleration L k=(-(k^2:ℝ):ℂ) • modeValue L k := by
  apply Lp.ext
  filter_upwards [modeAcceleration_ae L k,modeValue_ae L k,Lp.coeFn_smul (-(k^2:ℝ):ℂ) (modeValue L k)] with x ha hv hs
  rw [ha,hs]
  simp [cacceleration,Pi.smul_apply,hv,smul_eq_mul]

def modeJet (L k : ℝ) : H L × H L × H L :=
  (modeValue L k,modeVelocity L k,modeAcceleration L k)

theorem modeJet_smoothJet (L k : ℝ) : modeJet L k=smoothJet L (cmode k) (cmode_smooth k 2) := by
  unfold modeJet smoothJet modeValue modeVelocity modeAcceleration
  congr 1
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [repr_ae L (cvelocity k) _,repr_ae L (deriv (cmode k)) _] with x h1 h2
    rw [h1,h2,cmode_deriv]
  · apply Lp.ext
    filter_upwards [repr_ae L (cacceleration k) _,repr_ae L (deriv (deriv (cmode k))) _] with x h1 h2
    rw [h1,h2,cmode_second]

def scaledDD (L : ℝ) (n : ℕ) : ℝ := dFreq n/L
def scaledDN (L : ℝ) (n : ℕ) : ℝ := dnFreq n/L

theorem dd_scaled_boundary (L : ℝ) (hL : L≠0) (n : ℕ) :
    cmode (scaledDD L n) 0=0 ∧ cmode (scaledDD L n) L=0 := by
  constructor
  · simp [cmode,mode]
  · unfold cmode mode scaledDD
    rw [div_mul_cancel₀ _ hL]
    have he := (dMode_boundary n).2
    simpa [mode] using congrArg (fun x : ℝ=>(x:ℂ)) he

theorem dn_scaled_boundary (L : ℝ) (hL : L≠0) (n : ℕ) :
    cmode (scaledDN L n) 0=0 ∧ deriv (cmode (scaledDN L n)) L=0 := by
  constructor
  · simp [cmode,mode]
  · rw [cmode_deriv]
    unfold cvelocity scaledDN
    rw [div_mul_cancel₀ _ hL]
    have he := (dnMode_boundary n).2
    rw [(mode_derivative _ _).deriv,mul_one] at he
    have hn : dnFreq n≠0 := by
      unfold dnFreq
      positivity
    have hz := (mul_eq_zero.mp he).resolve_left hn
    simp [hz]

theorem dd_mode_graph (L : ℝ) (hL : 0<L) (n : ℕ) :
    modeJet L (scaledDD L n) ∈ dirichletGraph L := by
  rw [modeJet_smoothJet,smooth_dirichlet_iff L hL]
  exact dd_scaled_boundary L hL.ne' n

theorem dn_mode_graph (n : ℕ) :
    modeJet 1 (dnFreq n) ∈ mixedGraph := by
  rw [modeJet_smoothJet,smooth_mixed_iff]
  simpa [scaledDN] using dn_scaled_boundary 1 (by norm_num) n

theorem dd_scaled_eigenvalue (L : ℝ) (n : ℕ) :
    (scaledDD L n)^2=dirichletLambda n/L^2 := by
  unfold scaledDD
  rw [div_pow,dFreq_square]

theorem dn_scaled_eigenvalue (L : ℝ) (n : ℕ) :
    (scaledDN L n)^2=mixedLambda n/L^2 := by
  unfold scaledDN
  rw [div_pow,dnFreq_square]

theorem dd_graph_eigen (L : ℝ) (hL : 0<L) (n : ℕ) :
    (modeValue L (scaledDD L n),modeVelocity L (scaledDD L n),
      (-(dirichletLambda n/L^2):ℂ) • modeValue L (scaledDD L n)) ∈ dirichletGraph L := by
  have he := dd_mode_graph L hL n
  unfold modeJet at he
  rw [modeAcceleration_eq,dd_scaled_eigenvalue] at he
  push_cast at he
  exact he

theorem dn_graph_eigen (n : ℕ) :
    (modeValue 1 (dnFreq n),modeVelocity 1 (dnFreq n),
      (-(mixedLambda n):ℂ) • modeValue 1 (dnFreq n)) ∈ mixedGraph := by
  have he := dn_mode_graph n
  unfold modeJet at he
  rw [modeAcceleration_eq,dnFreq_square] at he
  exact he

def differentialGraph (L : ℝ) (e₁ e₂ : EndpointTest) : Set (H L × H L) :=
  {p | ∃ v,(p.1,v,-p.2) ∈ secondGraph L e₁ e₂}

theorem dd_actual_eigen (L : ℝ) (hL : 0<L) (n : ℕ) :
    (modeValue L (scaledDD L n),
      ((dirichletLambda n/L^2:ℝ):ℂ) • modeValue L (scaledDD L n)) ∈ differentialGraph L .all .bothZero := by
  refine ⟨modeVelocity L (scaledDD L n),?_⟩
  simpa only [dirichletGraph,neg_smul,Complex.ofReal_neg,Complex.ofReal_div,Complex.ofReal_pow] using dd_graph_eigen L hL n

theorem dn_actual_eigen (n : ℕ) :
    (modeValue 1 (dnFreq n),((mixedLambda n:ℝ):ℂ) • modeValue 1 (dnFreq n)) ∈
      differentialGraph 1 .rightZero .leftZero := by
  refine ⟨modeVelocity 1 (dnFreq n),?_⟩
  simpa only [mixedGraph,neg_smul,Complex.ofReal_neg] using dn_graph_eigen n

theorem differentialGraph_add (L : ℝ) (e₁ e₂ : EndpointTest) (p q : H L × H L)
    (hp : p ∈ differentialGraph L e₁ e₂) (hq : q ∈ differentialGraph L e₁ e₂) :
    p+q ∈ differentialGraph L e₁ e₂ := by
  obtain ⟨v,hv⟩ := hp
  obtain ⟨w,hw⟩ := hq
  refine ⟨v+w,?_⟩
  rw [← second_submodule_exact] at hv hw ⊢
  have h := (secondSubmodule L e₁ e₂).add_mem hv hw
  change _ ∈ secondSubmodule L e₁ e₂
  simpa only [Prod.add_def,neg_add_rev,add_comm] using h

theorem differentialGraph_smul (L : ℝ) (e₁ e₂ : EndpointTest) (c : ℂ) (p : H L × H L)
    (hp : p ∈ differentialGraph L e₁ e₂) :
    c • p ∈ differentialGraph L e₁ e₂ := by
  obtain ⟨v,hv⟩ := hp
  refine ⟨c • v,?_⟩
  rw [← second_submodule_exact] at hv ⊢
  have h := (secondSubmodule L e₁ e₂).smul_mem c hv
  change _ ∈ secondSubmodule L e₁ e₂
  simpa only [Prod.smul_def,smul_neg] using h

end Manuscript14.WeakDifferentialModes

#print axioms Manuscript14.WeakDifferentialModes.cmode
#print axioms Manuscript14.WeakDifferentialModes.cvelocity
#print axioms Manuscript14.WeakDifferentialModes.cacceleration
#print axioms Manuscript14.WeakDifferentialModes.cmode_smooth
#print axioms Manuscript14.WeakDifferentialModes.cmode_hasDerivAt
#print axioms Manuscript14.WeakDifferentialModes.cvelocity_hasDerivAt
#print axioms Manuscript14.WeakDifferentialModes.cmode_deriv
#print axioms Manuscript14.WeakDifferentialModes.cmode_second
#print axioms Manuscript14.WeakDifferentialModes.modeValue
#print axioms Manuscript14.WeakDifferentialModes.modeVelocity
#print axioms Manuscript14.WeakDifferentialModes.modeAcceleration
#print axioms Manuscript14.WeakDifferentialModes.modeValue_ae
#print axioms Manuscript14.WeakDifferentialModes.modeVelocity_ae
#print axioms Manuscript14.WeakDifferentialModes.modeAcceleration_ae
#print axioms Manuscript14.WeakDifferentialModes.modeAcceleration_eq
#print axioms Manuscript14.WeakDifferentialModes.modeJet
#print axioms Manuscript14.WeakDifferentialModes.modeJet_smoothJet
#print axioms Manuscript14.WeakDifferentialModes.scaledDD
#print axioms Manuscript14.WeakDifferentialModes.scaledDN
#print axioms Manuscript14.WeakDifferentialModes.dd_scaled_boundary
#print axioms Manuscript14.WeakDifferentialModes.dn_scaled_boundary
#print axioms Manuscript14.WeakDifferentialModes.dd_mode_graph
#print axioms Manuscript14.WeakDifferentialModes.dn_mode_graph
#print axioms Manuscript14.WeakDifferentialModes.dd_scaled_eigenvalue
#print axioms Manuscript14.WeakDifferentialModes.dn_scaled_eigenvalue
#print axioms Manuscript14.WeakDifferentialModes.dd_graph_eigen
#print axioms Manuscript14.WeakDifferentialModes.dn_graph_eigen
#print axioms Manuscript14.WeakDifferentialModes.differentialGraph
#print axioms Manuscript14.WeakDifferentialModes.dd_actual_eigen
#print axioms Manuscript14.WeakDifferentialModes.dn_actual_eigen
#print axioms Manuscript14.WeakDifferentialModes.differentialGraph_add
#print axioms Manuscript14.WeakDifferentialModes.differentialGraph_smul
