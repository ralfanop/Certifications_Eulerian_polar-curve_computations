import M15_Jost540_WeakMaximal
import M15_Jost540_ComplexL2
import M15_Jost540_ComplexShiftedInverse

/-! The genuine complex L² Schrödinger operator, with the maximal weak H²
domain and pointwise real bounded potential. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

def WeakDerivativeC (f df : HC) : Prop :=
  ∀ b : CoreTest, ⟪ofRealL b.pair.1,df⟫_ℂ + ⟪ofRealL b.pair.2,f⟫_ℂ = 0

theorem weakDerivativeC_iff (f df : HC) :
    WeakDerivativeC f df ↔
      WeakDerivative (reL f) (reL df) ∧ WeakDerivative (imL f) (imL df) := by
  constructor
  · intro h
    constructor
    · intro b
      have h' := congrArg Complex.re (h b)
      simpa [Complex.add_re,inner_re_split,reL_ofReal,imL_ofReal] using h'
    · intro b
      have h' := congrArg Complex.im (h b)
      simpa [Complex.add_im,inner_im_split,reL_ofReal,imL_ofReal] using h'
  · rintro ⟨hr,hi⟩ b
    apply Complex.ext
    · simpa [Complex.add_re,inner_re_split,reL_ofReal,imL_ofReal] using hr b
    · simpa [Complex.add_im,inner_im_split,reL_ofReal,imL_ofReal] using hi b

theorem weakDerivativeC_unique {f df dg : HC} (h : WeakDerivativeC f df)
    (h' : WeakDerivativeC f dg) : df = dg := by
  obtain ⟨hr,hi⟩ := (weakDerivativeC_iff f df).mp h
  obtain ⟨hr',hi'⟩ := (weakDerivativeC_iff f dg).mp h'
  exact complexL2_ext (weakDerivative_unique hr hr') (weakDerivative_unique hi hi')

theorem weakDerivativeC_add {f g df dg : HC} (h : WeakDerivativeC f df)
    (h' : WeakDerivativeC g dg) : WeakDerivativeC (f+g) (df+dg) := by
  intro b
  simp only [inner_add_right]
  linear_combination h b + h' b

theorem weakDerivativeC_smul (c : ℂ) {f df : HC} (h : WeakDerivativeC f df) :
    WeakDerivativeC (c • f) (c • df) := by
  intro b
  simp only [inner_smul_right]
  linear_combination c * h b

theorem weakDerivativeC_assemble {a b da db : H} (ha : WeakDerivative a da)
    (hb : WeakDerivative b db) : WeakDerivativeC (assemble a b) (assemble da db) := by
  rw [weakDerivativeC_iff,reL_assemble,reL_assemble,imL_assemble,imL_assemble]
  exact ⟨ha,hb⟩

def SobolevH2C : Set HC :=
  {f | ∃ df ddf : HC, WeakDerivativeC f df ∧ WeakDerivativeC df ddf}

theorem sobolevH2C_iff_components (f : HC) :
    f ∈ SobolevH2C ↔ reL f ∈ secondDerivativeDomain ∧ imL f ∈ secondDerivativeDomain := by
  rw [weak_second_domain_iff,weak_second_domain_iff]
  constructor
  · rintro ⟨df,ddf,h1,h2⟩
    obtain ⟨h1r,h1i⟩ := (weakDerivativeC_iff f df).mp h1
    obtain ⟨h2r,h2i⟩ := (weakDerivativeC_iff df ddf).mp h2
    exact ⟨⟨reL df,reL ddf,h1r,h2r⟩,⟨imL df,imL ddf,h1i,h2i⟩⟩
  · rintro ⟨⟨dr,ddr,hr,hrr⟩,⟨di,ddi,hi,hii⟩⟩
    refine ⟨assemble dr di,assemble ddr ddi,?_,weakDerivativeC_assemble hrr hii⟩
    rw [← assemble_re_im f]
    exact weakDerivativeC_assemble hr hi

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

def multiplierC : HC →L[ℂ] HC := extendComplex (multiplier V C hV hC)

theorem multiplierC_ae (f : HC) : multiplierC V C hV hC f =ᵐ[volume]
    fun x => (V x : ℂ)*f x := by
  rw [multiplierC,extendComplex_apply]
  filter_upwards [assemble_ae (multiplier V C hV hC (reL f)) (multiplier V C hV hC (imL f)),
    multiplier_ae V C hV hC (reL f),multiplier_ae V C hV hC (imL f),
    reL_ae f,imL_ae f] with x h1 h2 h3 h4 h5
  rw [h1,h2,h3,h4,h5]
  push_cast
  calc
    _ = (V x : ℂ) * ((f x).re + (f x).im * Complex.I) := by ring
    _ = _ := by rw [Complex.re_add_im]

theorem multiplierC_bound (f : HC) : ‖multiplierC V C hV hC f‖ ≤ C*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [multiplierC_ae V C hV hC f] with x hx
  rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem multiplierC_symm (f g : HC) :
    ⟪f,multiplierC V C hV hC g⟫_ℂ = ⟪multiplierC V C hV hC f,g⟫_ℂ :=
  extendComplex_symm _ (multiplier_symm V C hV hC) f g

def resolventC : HC →L[ℂ] HC := extendComplex (resolvent V C hV hC)

theorem resolventC_injective : Function.Injective (resolventC V C hV hC) :=
  extendComplex_injective _ (resolvent_injective V C hV hC)

theorem resolventC_dense : DenseRange (resolventC V C hV hC) :=
  extendComplex_dense _ (resolvent_dense V C hV hC)

theorem resolventC_symm (f g : HC) :
    ⟪f,resolventC V C hV hC g⟫_ℂ = ⟪resolventC V C hV hC f,g⟫_ℂ :=
  extendComplex_symm _ (resolvent_symm V C hV hC) f g

def schrodingerC : HC →ₗ.[ℂ] HC :=
  M15.ComplexShiftedInverse.operator (resolventC V C hV hC)
    (resolventC_injective V C hV hC) (C+1)

theorem schrodingerC_selfadjoint : IsSelfAdjoint (schrodingerC V C hV hC) :=
  M15.ComplexShiftedInverse.operator_selfadjoint _ _ _ (resolventC_symm V C hV hC)
    (resolventC_dense V C hV hC)

theorem schrodingerC_dense : Dense ((schrodingerC V C hV hC).domain : Set HC) :=
  resolventC_dense V C hV hC

theorem schrodingerC_closed : IsClosed ((schrodingerC V C hV hC).graph : Set (HC × HC)) :=
  M15.ComplexShiftedInverse.operator_graph_closed _ _ _

def resolventDomainC (f : HC) : (schrodingerC V C hV hC).domain :=
  M15.ComplexShiftedInverse.onRange _ _ _ f

theorem resolventDomainC_val (f : HC) : (resolventDomainC V C hV hC f : HC) =
    resolventC V C hV hC f := rfl

theorem schrodingerC_resolvent (f : HC) :
    schrodingerC V C hV hC (resolventDomainC V C hV hC f) =
      f-((C+1:ℝ):ℂ) • resolventC V C hV hC f :=
  M15.ComplexShiftedInverse.operator_onRange _ _ _ f

theorem schrodingerC_shift_surjective (f : HC) :
    ∃ z : (schrodingerC V C hV hC).domain,
      schrodingerC V C hV hC z+((C+1:ℝ):ℂ) • (z:HC) = f :=
  ⟨resolventDomainC V C hV hC f,
    M15.ComplexShiftedInverse.operator_shift_onRange _ _ _ f⟩

theorem schrodingerC_shift_left_inverse (z : (schrodingerC V C hV hC).domain) :
    resolventC V C hV hC (schrodingerC V C hV hC z+((C+1:ℝ):ℂ) • (z:HC)) = (z:HC) :=
  M15.ComplexShiftedInverse.operator_shift_inverse _ _ _ z

theorem schrodingerC_domain_components (f : HC) :
    f ∈ (schrodingerC V C hV hC).domain ↔
      reL f ∈ (schrodinger V C hV hC).domain ∧
      imL f ∈ (schrodinger V C hV hC).domain := by
  constructor
  · rintro ⟨g,hg⟩
    constructor
    · refine ⟨reL g,?_⟩
      have he := congrArg reL hg
      change reL (extendComplex (resolvent V C hV hC) g) = reL f at he
      rw [reL_extendComplex] at he
      exact he
    · refine ⟨imL g,?_⟩
      have he := congrArg imL hg
      change imL (extendComplex (resolvent V C hV hC) g) = imL f at he
      rw [imL_extendComplex] at he
      exact he
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    refine ⟨assemble a b,?_⟩
    apply complexL2_ext
    · simpa [resolventC,reL_extendComplex,reL_assemble] using ha
    · simpa [resolventC,imL_extendComplex,imL_assemble] using hb

theorem schrodingerC_domain_H2 : ((schrodingerC V C hV hC).domain : Set HC) =
    SobolevH2C := by
  ext f
  rw [SetLike.mem_coe,schrodingerC_domain_components,sobolevH2C_iff_components]
  change (reL f ∈ ((schrodinger V C hV hC).domain : Set H) ∧
    imL f ∈ ((schrodinger V C hV hC).domain : Set H)) ↔ _
  rw [schrodinger_domain_eq]

def reDomain (u : (schrodingerC V C hV hC).domain) : (schrodinger V C hV hC).domain :=
  ⟨reL u.val,((schrodingerC_domain_components V C hV hC u.val).mp u.property).1⟩

def imDomain (u : (schrodingerC V C hV hC).domain) : (schrodinger V C hV hC).domain :=
  ⟨imL u.val,((schrodingerC_domain_components V C hV hC u.val).mp u.property).2⟩

theorem reDomain_val (u : (schrodingerC V C hV hC).domain) :
    (reDomain V C hV hC u : H) = reL u.val := rfl

theorem imDomain_val (u : (schrodingerC V C hV hC).domain) :
    (imDomain V C hV hC u : H) = imL u.val := rfl

theorem schrodingerC_re_action (u : (schrodingerC V C hV hC).domain) :
    reL (schrodingerC V C hV hC u) = schrodinger V C hV hC (reDomain V C hV hC u) := by
  obtain ⟨f,hf⟩ := u.property
  have hu : resolventDomainC V C hV hC f = u := Subtype.ext hf
  have hr : reDomain V C hV hC (resolventDomainC V C hV hC f) =
      resolventDomain V C hV hC (reL f) := by
    apply Subtype.ext
    simp [reDomain_val,resolventDomainC_val,resolventC,reL_extendComplex,resolventDomain_val]
  rw [← hu,hr,schrodingerC_resolvent,schrodinger_resolvent]
  simp [reL_csmul,resolventC,reL_extendComplex]

theorem schrodingerC_im_action (u : (schrodingerC V C hV hC).domain) :
    imL (schrodingerC V C hV hC u) = schrodinger V C hV hC (imDomain V C hV hC u) := by
  obtain ⟨f,hf⟩ := u.property
  have hu : resolventDomainC V C hV hC f = u := Subtype.ext hf
  have hr : imDomain V C hV hC (resolventDomainC V C hV hC f) =
      resolventDomain V C hV hC (imL f) := by
    apply Subtype.ext
    simp [imDomain_val,resolventDomainC_val,resolventC,imL_extendComplex,resolventDomain_val]
  rw [← hu,hr,schrodingerC_resolvent,schrodinger_resolvent]
  simp [imL_csmul,resolventC,imL_extendComplex]

theorem schrodingerC_weak_action (u : (schrodingerC V C hV hC).domain) (df ddf : HC)
    (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    schrodingerC V C hV hC u = -ddf+multiplierC V C hV hC u.val := by
  obtain ⟨hr,hi⟩ := (weakDerivativeC_iff u.val df).mp h1
  obtain ⟨hrr,hii⟩ := (weakDerivativeC_iff df ddf).mp h2
  apply complexL2_ext
  · rw [schrodingerC_re_action,map_add,map_neg,multiplierC,reL_extendComplex]
    exact schrodinger_action_of_derivatives V C hV hC _ _ _ (weak_mem_closedGraph hr) hrr
  · rw [schrodingerC_im_action,map_add,map_neg,multiplierC,imL_extendComplex]
    exact schrodinger_action_of_derivatives V C hV hC _ _ _ (weak_mem_closedGraph hi) hii

theorem schrodingerC_expectation (u : (schrodingerC V C hV hC).domain) :
    (⟪schrodingerC V C hV hC u,u.val⟫_ℂ).re =
      ⟪schrodinger V C hV hC (reDomain V C hV hC u),reL u.val⟫_ℝ+
      ⟪schrodinger V C hV hC (imDomain V C hV hC u),imL u.val⟫_ℝ := by
  rw [inner_re_split,schrodingerC_re_action,schrodingerC_im_action]

theorem schrodingerC_lower_bound (u : (schrodingerC V C hV hC).domain) :
    -C*‖u.val‖^2 ≤ (⟪schrodingerC V C hV hC u,u.val⟫_ℂ).re := by
  rw [complex_norm_sq,schrodingerC_expectation]
  have hr := schrodinger_lower_bound V C hV hC (reDomain V C hV hC u)
  have hi := schrodinger_lower_bound V C hV hC (imDomain V C hV hC u)
  rw [reDomain_val] at hr
  rw [imDomain_val] at hi
  linarith

theorem schrodingerC_nonnegative_iff_real :
    (∀ u : (schrodingerC V C hV hC).domain,
      0 ≤ (⟪schrodingerC V C hV hC u,u.val⟫_ℂ).re) ↔
    (∀ u : (schrodinger V C hV hC).domain, 0 ≤ ⟪schrodinger V C hV hC u,(u:H)⟫_ℝ) := by
  constructor
  · intro h u
    have hm : ofRealL u.val ∈ (schrodingerC V C hV hC).domain := by
      rw [schrodingerC_domain_components,reL_ofReal,imL_ofReal]
      exact ⟨u.property,Submodule.zero_mem _⟩
    let z : (schrodingerC V C hV hC).domain := ⟨ofRealL u.val,hm⟩
    have he := h z
    rw [schrodingerC_expectation] at he
    have hr : reDomain V C hV hC z = u := by
      apply Subtype.ext
      exact reL_ofReal _
    have hi : imL z.val = 0 := imL_ofReal _
    rw [hr,hi,inner_zero_right,add_zero] at he
    simpa [z,reL_ofReal] using he
  · intro h u
    rw [schrodingerC_expectation]
    exact add_nonneg (h (reDomain V C hV hC u)) (h (imDomain V C hV hC u))

end M15.ClosedForm
