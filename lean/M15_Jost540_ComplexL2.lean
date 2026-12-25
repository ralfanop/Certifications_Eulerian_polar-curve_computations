import M15_Jost540_EulerianOperators

/-! Real and imaginary components of the actual complex L² quotient.
The complexification of a bounded real-linear operator is constructed on
this quotient, with its complex linearity and Hermitian symmetry proved. -/

noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

abbrev HC := Lp ℂ 2 (volume : Measure ℝ)

def reL : HC →L[ℝ] H := Complex.reCLM.compLpL 2 volume
def imL : HC →L[ℝ] H := Complex.imCLM.compLpL 2 volume
def ofRealL : H →L[ℝ] HC := Complex.ofRealCLM.compLpL 2 volume

theorem reL_ae (f : HC) : reL f =ᵐ[volume] fun x => (f x).re :=
  Complex.reCLM.coeFn_compLpL f
theorem imL_ae (f : HC) : imL f =ᵐ[volume] fun x => (f x).im :=
  Complex.imCLM.coeFn_compLpL f
theorem ofRealL_ae (f : H) : ofRealL f =ᵐ[volume] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

def assemble (a b : H) : HC := ofRealL a + Complex.I • ofRealL b

theorem assemble_ae (a b : H) :
    assemble a b =ᵐ[volume] fun x => (a x : ℂ) + Complex.I * (b x : ℂ) := by
  filter_upwards [Lp.coeFn_add (ofRealL a) (Complex.I • ofRealL b),
    Lp.coeFn_smul Complex.I (ofRealL b),ofRealL_ae a,ofRealL_ae b] with x h1 h2 h3 h4
  unfold assemble
  rw [h1]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [h2,h3,h4]

theorem reL_assemble (a b : H) : reL (assemble a b) = a := by
  apply Lp.ext
  filter_upwards [reL_ae (assemble a b),assemble_ae a b] with x h1 h2
  rw [h1,h2]
  simp [Complex.add_re,Complex.mul_re]

theorem imL_assemble (a b : H) : imL (assemble a b) = b := by
  apply Lp.ext
  filter_upwards [imL_ae (assemble a b),assemble_ae a b] with x h1 h2
  rw [h1,h2]
  simp [Complex.add_im,Complex.mul_im]

theorem assemble_re_im (f : HC) : assemble (reL f) (imL f) = f := by
  apply Lp.ext
  filter_upwards [assemble_ae (reL f) (imL f),reL_ae f,imL_ae f] with x h1 h2 h3
  rw [h1,h2,h3,mul_comm Complex.I]
  exact Complex.re_add_im _

theorem complexL2_ext {f g : HC} (hre : reL f = reL g) (him : imL f = imL g) :
    f = g := by
  rw [← assemble_re_im f,← assemble_re_im g,hre,him]

theorem assemble_zero : assemble 0 0 = 0 := by
  simp [assemble]

theorem reL_csmul (c : ℂ) (f : HC) :
    reL (c • f) = c.re • reL f-c.im • imL f := by
  apply Lp.ext
  filter_upwards [reL_ae (c • f),Lp.coeFn_smul c f,reL_ae f,imL_ae f,
    Lp.coeFn_sub (c.re • reL f) (c.im • imL f),
    Lp.coeFn_smul c.re (reL f),Lp.coeFn_smul c.im (imL f)] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [h1,h2,h5,h6,h7,h3,h4,Complex.mul_re]

theorem imL_csmul (c : ℂ) (f : HC) :
    imL (c • f) = c.re • imL f+c.im • reL f := by
  apply Lp.ext
  filter_upwards [imL_ae (c • f),Lp.coeFn_smul c f,reL_ae f,imL_ae f,
    Lp.coeFn_add (c.re • imL f) (c.im • reL f),
    Lp.coeFn_smul c.re (imL f),Lp.coeFn_smul c.im (reL f)] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  rw [h1,h2,h5,h6,h7,h3,h4,Complex.mul_im]

theorem reL_ofReal (f : H) : reL (ofRealL f) = f := by
  simpa [assemble] using reL_assemble f 0
theorem imL_ofReal (f : H) : imL (ofRealL f) = 0 := by
  simpa [assemble] using imL_assemble f 0

theorem inner_re_split (f g : HC) :
    (⟪f,g⟫_ℂ).re = ⟪reL f,reL g⟫_ℝ+⟪imL f,imL g⟫_ℝ := by
  rw [L2.inner_def]
  have hh := integral_re (L2.integrable_inner (𝕜 := ℂ) f g)
  change (∫ x, (⟪f x,g x⟫_ℂ).re) = (∫ x, ⟪f x,g x⟫_ℂ).re at hh
  rw [← hh,L2.inner_def,L2.inner_def,← integral_add (L2.integrable_inner (reL f) (reL g))
    (L2.integrable_inner (imL f) (imL g))]
  apply integral_congr_ae
  filter_upwards [reL_ae f,reL_ae g,imL_ae f,imL_ae g] with x h1 h2 h3 h4
  simp only [RCLike.inner_apply',RCLike.conj_to_real,h1,h2,h3,h4]
  change (star (f x)*g x).re = _
  simp [Complex.mul_re]

theorem inner_im_split (f g : HC) :
    (⟪f,g⟫_ℂ).im = ⟪reL f,imL g⟫_ℝ-⟪imL f,reL g⟫_ℝ := by
  rw [L2.inner_def]
  have hh := integral_im (L2.integrable_inner (𝕜 := ℂ) f g)
  change (∫ x, (⟪f x,g x⟫_ℂ).im) = (∫ x, ⟪f x,g x⟫_ℂ).im at hh
  rw [← hh,L2.inner_def,L2.inner_def,← integral_sub (L2.integrable_inner (reL f) (imL g))
    (L2.integrable_inner (imL f) (reL g))]
  apply integral_congr_ae
  filter_upwards [reL_ae f,reL_ae g,imL_ae f,imL_ae g] with x h1 h2 h3 h4
  simp only [RCLike.inner_apply',RCLike.conj_to_real,h1,h2,h3,h4]
  change (star (f x)*g x).im = _
  simp [Complex.mul_im]
  ring

theorem complex_norm_sq (f : HC) :
    ‖f‖^2 = ‖reL f‖^2+‖imL f‖^2 := by
  have h : (⟪f,f⟫_ℂ).re = ‖f‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [← h,inner_re_split,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

def extendReal (T : H →L[ℝ] H) : HC →L[ℝ] HC :=
  (ofRealL.comp (T.comp reL)) +
    (Complex.I • (ofRealL.comp (T.comp imL)))

theorem extendReal_apply (T : H →L[ℝ] H) (f : HC) :
    extendReal T f = assemble (T (reL f)) (T (imL f)) := rfl

theorem reL_extendReal (T : H →L[ℝ] H) (f : HC) :
    reL (extendReal T f) = T (reL f) := by
  rw [extendReal_apply,reL_assemble]

theorem imL_extendReal (T : H →L[ℝ] H) (f : HC) :
    imL (extendReal T f) = T (imL f) := by
  rw [extendReal_apply,imL_assemble]

theorem extendReal_csmul (T : H →L[ℝ] H) (c : ℂ) (f : HC) :
    extendReal T (c • f) = c • extendReal T f := by
  apply complexL2_ext
  · simp [reL_extendReal,reL_csmul,imL_extendReal]
  · simp [imL_extendReal,imL_csmul,reL_extendReal]

def extendComplex (T : H →L[ℝ] H) : HC →L[ℂ] HC :=
  { toLinearMap :=
      { toFun := extendReal T
        map_add' := map_add _
        map_smul' := extendReal_csmul T }
    cont := (extendReal T).continuous }

theorem extendComplex_apply (T : H →L[ℝ] H) (f : HC) :
    extendComplex T f = assemble (T (reL f)) (T (imL f)) := rfl

theorem reL_extendComplex (T : H →L[ℝ] H) (f : HC) :
    reL (extendComplex T f) = T (reL f) := reL_extendReal T f

theorem imL_extendComplex (T : H →L[ℝ] H) (f : HC) :
    imL (extendComplex T f) = T (imL f) := imL_extendReal T f

theorem extendComplex_injective (T : H →L[ℝ] H) (ht : Function.Injective T) :
    Function.Injective (extendComplex T) := by
  intro f g h
  apply complexL2_ext
  · apply ht
    simpa only [reL_extendComplex] using congrArg reL h
  · apply ht
    simpa only [imL_extendComplex] using congrArg imL h

theorem extendComplex_symm (T : H →L[ℝ] H)
    (ht : ∀ x y, ⟪x,T y⟫_ℝ = ⟪T x,y⟫_ℝ) (f g : HC) :
    ⟪f,extendComplex T g⟫_ℂ = ⟪extendComplex T f,g⟫_ℂ := by
  apply Complex.ext
  · simp only [inner_re_split,reL_extendComplex,imL_extendComplex,ht]
  · simp only [inner_im_split,reL_extendComplex,imL_extendComplex,ht]

theorem extendComplex_dense (T : H →L[ℝ] H) (hd : DenseRange T) :
    DenseRange (extendComplex T) := by
  let R := LinearMap.range (extendComplex T).toLinearMap
  have hR : Rᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    have htest (a b : H) : ⟪extendComplex T (assemble a b),f⟫_ℂ = 0 :=
      (R.mem_orthogonal f).mp hf _ ⟨assemble a b,rfl⟩
    have hre : ∀ a : H, ⟪T a,reL f⟫_ℝ = 0 := by
      intro a
      have h := congrArg Complex.re (htest a 0)
      simpa [inner_re_split,reL_extendComplex,imL_extendComplex,reL_assemble,imL_assemble] using h
    have him : ∀ b : H, ⟪T b,imL f⟫_ℝ = 0 := by
      intro b
      have h := congrArg Complex.re (htest 0 b)
      simpa [inner_re_split,reL_extendComplex,imL_extendComplex,reL_assemble,imL_assemble] using h
    have hrange (g : H) (hg : ∀ a : H, ⟪T a,g⟫_ℝ = 0) : g = 0 := by
      have hc : IsClosed {x : H | ⟪x,g⟫_ℝ = 0} :=
        isClosed_eq (continuous_inner.comp (continuous_id.prodMk continuous_const)) continuous_const
      have hsub : range T ⊆ {x : H | ⟪x,g⟫_ℝ = 0} := by
        rintro _ ⟨a,rfl⟩
        exact hg a
      have hmem : g ∈ closure (range T) := hd.closure_eq ▸ mem_univ _
      have hh := closure_minimal hsub hc hmem
      change ⟪g,g⟫_ℝ = 0 at hh
      rwa [inner_self_eq_zero] at hh
    apply complexL2_ext
    · simpa using hrange (reL f) hre
    · simpa using hrange (imL f) him
  change Dense (R : Set HC)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,← Submodule.orthogonal_orthogonal_eq_closure,
    hR,Submodule.bot_orthogonal_eq_top]

end M15.ClosedForm
