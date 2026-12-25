import M15_Jost540_ComplexEulerian

/-! Quantitative graph-norm control on the true distributional H² domain.
In particular, the second derivative and the Hamiltonian control each other
with explicit constants, with no differentiability of the bounded potential assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
namespace M15.ClosedForm

theorem weakC_derivatives_unique {f df ddf ef eef : HC}
    (hfd : WeakDerivativeC f df) (hdd : WeakDerivativeC df ddf)
    (hfe : WeakDerivativeC f ef) (hee : WeakDerivativeC ef eef) :
    df = ef ∧ ddf = eef := by
  have he := weakDerivativeC_unique hfd hfe
  exact ⟨he,weakDerivativeC_unique hdd (he.symm ▸ hee)⟩

theorem weakC_interpolation {f df ddf : HC} (hfd : WeakDerivativeC f df)
    (hdd : WeakDerivativeC df ddf) : ‖df‖^2 ≤ ‖f‖*‖ddf‖ := by
  have he := congrArg Complex.re (weakDerivativeC_green hfd hdd)
  rw [Complex.add_re,Complex.zero_re] at he
  have hn : (⟪df,df⟫_ℂ).re = ‖df‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) df
  rw [hn] at he
  have h := Complex.abs_re_le_norm (⟪f,ddf⟫_ℂ)
  have h' := norm_inner_le_norm (𝕜 := ℂ) f ddf
  linarith [(abs_le.mp (h.trans h')).1]

theorem weakC_interpolation_sq {f df ddf : HC} (hfd : WeakDerivativeC f df)
    (hdd : WeakDerivativeC df ddf) : 2*‖df‖^2 ≤ ‖f‖^2+‖ddf‖^2 := by
  nlinarith [weakC_interpolation hfd hdd,sq_nonneg (‖f‖-‖ddf‖)]

variable (V : ℝ → ℝ) (C : ℝ) (hV : Continuous V) (hC : ∀ x, |V x| ≤ C)

theorem schrodingerC_norm_le (u : (schrodingerC V C hV hC).domain) (df ddf : HC)
    (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    ‖schrodingerC V C hV hC u‖ ≤ ‖ddf‖+C*‖u.val‖ := by
  rw [schrodingerC_weak_action V C hV hC u df ddf h1 h2]
  calc
    _ ≤ ‖-ddf‖+‖multiplierC V C hV hC u.val‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_neg]; exact add_le_add_left (multiplierC_bound V C hV hC _) _

theorem schrodingerC_dd_norm_le (u : (schrodingerC V C hV hC).domain) (df ddf : HC)
    (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    ‖ddf‖ ≤ ‖schrodingerC V C hV hC u‖+C*‖u.val‖ := by
  have he : ddf = -schrodingerC V C hV hC u+multiplierC V C hV hC u.val := by
    rw [schrodingerC_weak_action V C hV hC u df ddf h1 h2]
    abel
  calc
    ‖ddf‖ = ‖-schrodingerC V C hV hC u+multiplierC V C hV hC u.val‖ := congrArg norm he
    _ ≤ ‖-schrodingerC V C hV hC u‖+‖multiplierC V C hV hC u.val‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_neg]; exact add_le_add_left (multiplierC_bound V C hV hC _) _

theorem schrodingerC_d_norm_sq_le (u : (schrodingerC V C hV hC).domain) (df ddf : HC)
    (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    ‖df‖^2 ≤ ‖u.val‖*(‖schrodingerC V C hV hC u‖+C*‖u.val‖) :=
  (weakC_interpolation h1 h2).trans
    (mul_le_mul_of_nonneg_left (schrodingerC_dd_norm_le V C hV hC u df ddf h1 h2) (norm_nonneg _))

theorem schrodingerC_graph_norm_upper (u : (schrodingerC V C hV hC).domain) (df ddf : HC)
    (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    ‖u.val‖+‖schrodingerC V C hV hC u‖ ≤ (C+1)*‖u.val‖+‖ddf‖ := by
  linarith [schrodingerC_norm_le V C hV hC u df ddf h1 h2]

theorem schrodingerC_graph_norm_lower (u : (schrodingerC V C hV hC).domain) (df ddf : HC)
    (h1 : WeakDerivativeC u.val df) (h2 : WeakDerivativeC df ddf) :
    ‖u.val‖+‖ddf‖ ≤ (C+1)*‖u.val‖+‖schrodingerC V C hV hC u‖ := by
  linarith [schrodingerC_dd_norm_le V C hV hC u df ddf h1 h2]

theorem schrodingerC_shift_norm_lower (u : (schrodingerC V C hV hC).domain) :
    ‖u.val‖ ≤ ‖schrodingerC V C hV hC u+((C+1:ℝ):ℂ) • u.val‖ := by
  have h := resolventC_contract V C hV hC
    (schrodingerC V C hV hC u+((C+1:ℝ):ℂ) • u.val)
  rwa [schrodingerC_shift_left_inverse] at h

theorem schrodingerC_shift_unique (f : HC) (u : (schrodingerC V C hV hC).domain)
    (hu : schrodingerC V C hV hC u+((C+1:ℝ):ℂ) • u.val = f) :
    u = resolventDomainC V C hV hC f := by
  apply Subtype.ext
  rw [resolventDomainC_val,← hu,schrodingerC_shift_left_inverse]

theorem schrodingerC_shift_exists_unique (f : HC) :
    ∃! u : (schrodingerC V C hV hC).domain,
      schrodingerC V C hV hC u+((C+1:ℝ):ℂ) • u.val = f := by
  obtain ⟨u,hu⟩ := schrodingerC_shift_surjective V C hV hC f
  exact ⟨u,hu,fun z hz => (schrodingerC_shift_unique V C hV hC f z hz).trans
    (schrodingerC_shift_unique V C hV hC f u hu).symm⟩

end M15.ClosedForm
