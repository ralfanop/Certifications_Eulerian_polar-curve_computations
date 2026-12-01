import Mathlib
import Manuscript16.RobinDirichletRealisation20261125

/-!
# M16 v16.5 §14.2, Proposition 14.2: essential self-adjointness of `−d²/dz² + c` on the Dirichlet and Robin cores

`Manuscript16.RobinDirichletRealisation20261125` (PR #611) builds the self-adjoint operators
`H_D = t + K_D⁻¹` and `H_R = t + K_R⁻¹` on `L² = L²((0,∞); ℂ)` from the Green operators of the printed
kernels and shows that they **extend** `−d²/dz² + c` on the Dirichlet core
`{φ ∈ C²_c(ℝ) : φ(0) = 0}` and on the Robin core `{φ ∈ C²_c(ℝ) : φ'(0) = −β φ(0)}` (`HD_core`,
`HR_core`).  It lists as not claimed that the two cores are cores, i.e. that `−d²/dz² + c` is
essentially self-adjoint on them.  This file proves it.

* Part A (abstract, `realisation_hasCore`): if `K` is bounded, self-adjoint and injective, `V` is a
  dense submodule and `K(V) ≤ D ≤ ran K`, then `D` is a core of `t + K⁻¹`: the closure of the
  restriction of `t + K⁻¹` to `D` is `t + K⁻¹` (Mathlib `LinearPMap.HasCore`).  Maximality
  (`eq_realisation_of_hasCore`): every self-adjoint operator containing that restriction is
  `t + K⁻¹`.
* Part B (cut-offs): for a classical solution `u` of `−u'' + a² u = ψ` on `ℝ` with `ψ` continuous
  with compact support and `u = A e^{−az}`, `ψ = 0` on `[R, ∞)`, the functions
  `φ_n(z) = σ(z + 2) σ(n − z) u(z)` (`σ = Real.smoothTransition`) are `C²` with compact support,
  agree with `u` on `(−1, n − 1)`, and satisfy, for `n ≥ R + 2` and `z > 0`,
  `−φ_n''(z) + a² φ_n(z) − ψ(z) = −A e^{−az} (σ''(n − z) + 2a σ'(n − z))`, hence
  `‖(−d² + a²) φ_n − ψ‖_{L²(0,∞)} ≤ |A| M e^{−a(n−1)/2} ‖e^{−az/2}‖ → 0`.
* Part C (density): with `u = u_D[ψ]`, `u_R[ψ]` (the classical solutions of #603, defined on all of
  `ℝ`), `φ_n` lies in the Dirichlet, resp. Robin, core; hence every real continuous compactly
  supported `ψ` is an `L²(0,∞)`-limit of `(−d²/dz² + a²) φ_n` with `φ_n` in the core, and the complex
  span of `{(−d²/dz² + a²) φ : φ in the core}` is **dense** in `L²(0,∞)` (`dense_spanD`,
  `dense_spanR`; Mathlib density of `C_c` in `L²`).
* Part D (cores): the complex spans `coreD`, `coreR β` of the two cores lie in the domains of `H_D`,
  `H_R` and are cores of them (`HD_hasCore`, `HR_hasCore`); the closures of `H_D|coreD`,
  `H_R|coreR β` are `H_D`, `H_R`, hence self-adjoint (essential self-adjointness); and `H_D`
  (resp. `H_R`) is the **only** self-adjoint operator on `L²(0,∞)` whose domain contains every
  test function of the core and which acts there as `−φ'' + c φ` (`HD_unique`, `HR_unique`).
* Manuscript form `prop14_2_essential_selfadjoint` (`c = ‖κ‖²`, `β > 0`, `t < c − β²`,
  `a = √(c − t)`).

By #632 (`prop14_2_level_independence`, not re-proved here) `H_D` and `H_R` do not depend on the
auxiliary level `t`; the statements hold at every admissible level.

Not claimed: identification of `dom H_D`, `dom H_R` with `{u ∈ H²(0,∞) : u(0) = 0}` and
`{u ∈ H²(0,∞) : u'(0) = −β u(0)}` (no Sobolev space or trace theorem on the half-line is used);
`C^∞_c` cores; the essential spectrum `[c, ∞)`; Schatten-ideal membership; any Maxwell or geometric
identification; correspondence with the printed Proposition 14.2 of `16.tex` (source not in the
repository).
-/

namespace Manuscript16.RobinDirichletEssentialSelfAdjoint

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ENNReal ComplexInnerProductSpace
open Manuscript16.RobinDirichletRankOne Manuscript16.RobinDirichletL2Bounded
  Manuscript16.RobinDirichletPositive Manuscript16.RobinDirichletInjective
  Manuscript16.RobinDirichletWeakResolvent Manuscript16.RobinDirichletRealisation

noncomputable section

/-! ### Part A: an abstract core criterion for `t + K⁻¹` -/

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {K : E →L[ℂ] E} {t : ℝ}

theorem graphMap_apply (K : E →L[ℂ] E) (t : ℝ) (v : E) :
    graphMap K t v = (K v, v + (t : ℂ) • K v) := rfl

theorem continuous_graphMap (K : E →L[ℂ] E) (t : ℝ) : Continuous (graphMap K t) := by
  have h : (graphMap K t : E → E × E) = fun v => (K v, v + (t : ℂ) • K v) := rfl
  rw [h]
  exact K.continuous.prodMk (continuous_id.add (K.continuous.const_smul _))

/-- A closed operator is its own closure. -/
theorem closure_eq_self_of_isClosed {T : E →ₗ.[ℂ] E} (hT : T.IsClosed) : T.closure = T := by
  apply LinearPMap.eq_of_eq_graph
  rw [← hT.isClosable.graph_closure_eq_closure_graph]
  exact IsClosed.submodule_topologicalClosure_eq hT

/-- **Core criterion.** If `K` is bounded, self-adjoint and injective, `t` is real, `V` is a dense
submodule and `K(V) ≤ D ≤ ran K`, then `D` is a core of `t + K⁻¹`. -/
theorem realisation_hasCore [CompleteSpace E] (hK : IsSelfAdjoint K) (hinj : Function.Injective K)
    {V D : Submodule ℂ E} (hV : Dense (V : Set E)) (hVD : V.map (K : E →ₗ[ℂ] E) ≤ D)
    (hD : D ≤ (realisation K t).domain) : (realisation K t).HasCore D := by
  refine ⟨hD, ?_⟩
  have hfc : (realisation K t).IsClosed := (realisation_isSelfAdjoint hK hinj).isClosed
  have hgc : ((realisation K t).domRestrict D).IsClosable :=
    hfc.isClosable.leIsClosable LinearPMap.domRestrict_le
  apply LinearPMap.eq_of_eq_graph
  rw [← hgc.graph_closure_eq_closure_graph]
  apply le_antisymm
  · exact Submodule.topologicalClosure_minimal _
      (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hfc
  · rw [realisation_graph hinj]
    rintro x ⟨v, rfl⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine map_mem_closure (continuous_graphMap K t) (hV v) ?_
    intro w hw
    have hKw : K w ∈ D := hVD ⟨w, hw, rfl⟩
    have hKdom : K w ∈ (realisation K t).domain := K_mem_domain hinj w
    have hmem : K w ∈ ((realisation K t).domRestrict D).domain := by
      rw [LinearPMap.domRestrict_domain]
      exact Submodule.mem_inf.mpr ⟨hKw, hKdom⟩
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    refine ⟨⟨K w, hmem⟩, rfl, ?_⟩
    exact (LinearPMap.domRestrict_le.2 (x := ⟨K w, hmem⟩) (y := ⟨K w, hKdom⟩) rfl).trans
      (realisation_apply_K hinj w)

/-- **Maximality.** A self-adjoint operator containing the restriction of `t + K⁻¹` to a core is
`t + K⁻¹` itself. -/
theorem eq_realisation_of_hasCore [CompleteSpace E] (hinj : Function.Injective K) {D : Submodule ℂ E}
    (hcore : (realisation K t).HasCore D) {T : E →ₗ.[ℂ] E} (hT : IsSelfAdjoint T)
    (hle : (realisation K t).domRestrict D ≤ T) : T = realisation K t := by
  have hTc : T.IsClosed := hT.isClosed
  have hfT : realisation K t ≤ T := by
    have h := hTc.isClosable.closure_mono hle
    rwa [hcore.closure_eq, closure_eq_self_of_isClosed hTc] at h
  have hTT : T.adjoint = T := hT
  have hsym : ∀ (x y : E) (hx : x ∈ T.domain) (hy : y ∈ T.domain),
      ⟪T ⟨x, hx⟩, y⟫ = ⟪x, T ⟨y, hy⟩⟫ := by
    have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
    rw [hTT] at h
    exact fun x y hx hy => h ⟨x, hx⟩ ⟨y, hy⟩
  have hTK : ∀ e : E, T ⟨K e, hfT.1 (K_mem_domain hinj e)⟩ = e + (t : ℂ) • K e := by
    intro e
    rw [← realisation_apply_K (t := t) hinj e]
    exact (hfT.2 rfl).symm
  refine (LinearPMap.eq_of_le_of_domain_eq hfT (le_antisymm hfT.1 ?_)).symm
  intro x hx
  obtain ⟨y, hy⟩ : ∃ y : E, y = T ⟨x, hx⟩ - (t : ℂ) • x := ⟨_, rfl⟩
  have hw : K y ∈ T.domain := hfT.1 (K_mem_domain hinj y)
  have hd : x - K y ∈ T.domain := sub_mem hx hw
  have hTd : T ⟨x - K y, hd⟩ = (t : ℂ) • (x - K y) := by
    have hsub : (⟨x - K y, hd⟩ : T.domain) = ⟨x, hx⟩ - ⟨K y, hw⟩ := rfl
    rw [hsub, T.map_sub, hTK y, hy, smul_sub]
    abel
  have horth : ∀ e : E, ⟪x - K y, e⟫ = 0 := by
    intro e
    have hKe : K e ∈ T.domain := hfT.1 (K_mem_domain hinj e)
    have he : e = T ⟨K e, hKe⟩ - (t : ℂ) • K e := by
      rw [hTK e, add_sub_cancel_right]
    rw [he, inner_sub_right, inner_smul_right, ← hsym (x - K y) (K e) hd hKe, hTd,
      inner_smul_left, Complex.conj_ofReal, sub_self]
  have hx0 : x = K y := sub_eq_zero.mp (inner_self_eq_zero.mp (horth _))
  rw [hx0]
  exact K_mem_domain hinj y

/-- If `f` agrees with `T` on a generating set `s` of a submodule contained in `dom f`, then the
restriction of `f` to `span s` is contained in `T`. -/
theorem domRestrict_le_of_generators {f T : E →ₗ.[ℂ] E} {s : Set E}
    (h : ∀ x ∈ s, ∃ (hf : x ∈ f.domain) (hT : x ∈ T.domain), f ⟨x, hf⟩ = T ⟨x, hT⟩) :
    f.domRestrict (Submodule.span ℂ s) ≤ T := by
  apply LinearPMap.le_of_eqLocus_ge
  have hS : Submodule.span ℂ s ≤ (f.domRestrict (Submodule.span ℂ s)).eqLocus T := by
    rw [Submodule.span_le]
    intro x hx
    obtain ⟨hf, hT, he⟩ := h x hx
    have hmem : x ∈ (f.domRestrict (Submodule.span ℂ s)).domain := by
      rw [LinearPMap.domRestrict_domain]
      exact Submodule.mem_inf.mpr ⟨Submodule.subset_span hx, hf⟩
    exact ⟨hmem, hT, (LinearPMap.domRestrict_le.2 (x := ⟨x, hmem⟩) (y := ⟨x, hf⟩) rfl).trans he⟩
  exact le_trans inf_le_left hS

end Abstract

variable {a β : ℝ}

/-! ### Part B: smooth cut-offs of decaying classical solutions -/

/-- `σ' ` for `σ = Real.smoothTransition`. -/
def st1 : ℝ → ℝ := deriv Real.smoothTransition

/-- `σ''`. -/
def st2 : ℝ → ℝ := deriv st1

theorem st_contDiff2 : ContDiff ℝ 2 Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := 2)

theorem st1_contDiff : ContDiff ℝ 1 st1 := st_contDiff2.deriv' (n := 1)

theorem hasDerivAt_st (x : ℝ) : HasDerivAt Real.smoothTransition (st1 x) x :=
  (st_contDiff2.differentiable (by norm_num) x).hasDerivAt

theorem hasDerivAt_st1 (x : ℝ) : HasDerivAt st1 (st2 x) x :=
  (st1_contDiff.differentiable one_ne_zero x).hasDerivAt

theorem continuous_st1 : Continuous st1 := st1_contDiff.continuous

theorem continuous_st2 : Continuous st2 := st1_contDiff.continuous_deriv le_rfl

theorem st_eventually_const {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    ∃ c : ℝ, Real.smoothTransition =ᶠ[𝓝 x] fun _ => c := by
  rcases hx with hx | hx
  · refine ⟨0, ?_⟩
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  · refine ⟨1, ?_⟩
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)

theorem st1_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : st1 x = 0 := by
  obtain ⟨c, hc⟩ := st_eventually_const hx
  rw [st1, hc.deriv_eq, deriv_const]

theorem st2_eq_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) : st2 x = 0 := by
  have hev : st1 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    rcases hx with hx | hx
    · filter_upwards [Iio_mem_nhds hx] with y hy
      exact st1_eq_zero (Or.inl hy)
    · filter_upwards [Ioi_mem_nhds hx] with y hy
      exact st1_eq_zero (Or.inr hy)
  rw [st2, hev.deriv_eq, deriv_const]

/-- `g_a(y) = σ''(y) + 2a σ'(y)`. -/
def gfun (a y : ℝ) : ℝ := st2 y + 2 * a * st1 y

theorem gfun_eq_zero {y : ℝ} (hy : y < 0 ∨ 1 < y) : gfun a y = 0 := by
  rw [gfun, st1_eq_zero hy, st2_eq_zero hy]
  ring

theorem continuous_gfun (a : ℝ) : Continuous (gfun a) :=
  continuous_st2.add (continuous_const.mul continuous_st1)

theorem gfun_bounded (a : ℝ) : ∃ M, 0 ≤ M ∧ ∀ y, |gfun a y| ≤ M := by
  have hcs : HasCompactSupport (gfun a) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun y hy => ?_
    simp only [mem_Icc, not_and_or, not_le] at hy
    exact gfun_eq_zero hy
  obtain ⟨C, hC⟩ := (continuous_gfun a).bounded_above_of_compact_support hcs
  exact ⟨max C 0, le_max_right _ _, fun y => by
    simpa [Real.norm_eq_abs] using (hC y).trans (le_max_left C 0)⟩

/-- The cut-off `φ_n(z) = σ(z + 2) σ(n − z) u(z)`. -/
def cutoff (n : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.smoothTransition (z + 2) * (Real.smoothTransition (n - z) * u z)

/-- A classical solution `u` (with derivative `u'`) of `−u'' + a² u = ψ` on `ℝ`, where `ψ` is
continuous with compact support, and `u = A e^{−az}`, `ψ = 0` on `[R, ∞)`, `R ≥ 0`. -/
structure DecaySol (a : ℝ) (ψ u u' : ℝ → ℝ) (R A : ℝ) : Prop where
  hu : ∀ z, HasDerivAt u (u' z) z
  hu' : ∀ z, HasDerivAt u' (a ^ 2 * u z - ψ z) z
  hψ : Continuous ψ
  hψs : HasCompactSupport ψ
  hR : 0 ≤ R
  htail : ∀ z, R ≤ z → u z = A * Real.exp (-a * z)
  hψtail : ∀ z, R ≤ z → ψ z = 0

namespace DecaySol

variable {ψ u u' : ℝ → ℝ} {R A : ℝ}

theorem deriv_eq (h : DecaySol a ψ u u' R A) : deriv u = u' :=
  funext fun z => (h.hu z).deriv

theorem contDiff (h : DecaySol a ψ u u' R A) : ContDiff ℝ 2 u := by
  have hdiff : Differentiable ℝ u := fun z => (h.hu z).differentiableAt
  have hdiff' : Differentiable ℝ u' := fun z => (h.hu' z).differentiableAt
  have hd' : deriv u' = fun z => a ^ 2 * u z - ψ z := funext fun z => (h.hu' z).deriv
  have h1 : ContDiff ℝ 1 u' := contDiff_one_iff_deriv.mpr
    ⟨hdiff', by rw [hd']; exact (continuous_const.mul hdiff.continuous).sub h.hψ⟩
  have h2 : ContDiff ℝ (1 + 1) u :=
    contDiff_succ_iff_deriv.mpr ⟨hdiff, by simp, by rw [h.deriv_eq]; exact h1⟩
  exact h2

theorem memLp (h : DecaySol a ψ u u' R A) : MemLp (fun z => (ψ z : ℂ)) 2 μ :=
  memLp_of_continuous_hasCompactSupport h.hψ h.hψs

theorem isTest (h : DecaySol a ψ u u' R A) (n : ℝ) : IsTest (cutoff n u) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ 2 (fun z : ℝ => Real.smoothTransition (z + 2)) :=
      st_contDiff2.comp (contDiff_id.add contDiff_const)
    have h2 : ContDiff ℝ 2 (fun z : ℝ => Real.smoothTransition (n - z)) :=
      st_contDiff2.comp (contDiff_const.sub contDiff_id)
    exact h1.mul (h2.mul h.contDiff)
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := n)) fun z hz => ?_
    simp only [mem_Icc, not_and_or, not_le] at hz
    rcases hz with hz | hz
    · simp [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith : z + 2 ≤ 0)]
    · simp [cutoff, Real.smoothTransition.zero_of_nonpos (by linarith : n - z ≤ 0)]

/-- `φ_n = u` on `(−1, n − 1)`. -/
theorem eventuallyEq_mid (n : ℝ) {z : ℝ} (h1 : -1 < z) (h2 : z < n - 1) :
    cutoff n u =ᶠ[𝓝 z] u := by
  filter_upwards [Ioo_mem_nhds h1 h2] with x hx
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith [hx.1] : 1 ≤ x + 2),
    Real.smoothTransition.one_of_one_le (by linarith [hx.2] : 1 ≤ n - x), one_mul, one_mul]

/-- `φ_n(x) = A σ(n − x) e^{−ax}` on `(R, ∞)`. -/
theorem eventuallyEq_tail (h : DecaySol a ψ u u' R A) (n : ℝ) {z : ℝ} (hz : R < z) :
    cutoff n u =ᶠ[𝓝 z] fun x => A * (Real.smoothTransition (n - x) * Real.exp (-a * x)) := by
  filter_upwards [Ioi_mem_nhds hz] with x hx
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith [h.hR, show R < x from hx] :
    1 ≤ x + 2), one_mul, h.htail x (le_of_lt hx)]
  ring

end DecaySol

/-- `(−d²/dx² + a²)(A σ(n − x) e^{−ax}) = −A e^{−ax} g_a(n − x)`. -/
theorem Hloc_tailFun (a A n z : ℝ) :
    Hloc a (fun x => A * (Real.smoothTransition (n - x) * Real.exp (-a * x))) z =
      -(A * Real.exp (-a * z) * gfun a (n - z)) := by
  have hs : ∀ x, HasDerivAt (fun x => Real.smoothTransition (n - x)) (-st1 (n - x)) x :=
    fun x => (hasDerivAt_st (n - x)).comp_const_sub n x
  have hs1 : ∀ x, HasDerivAt (fun x => st1 (n - x)) (-st2 (n - x)) x :=
    fun x => (hasDerivAt_st1 (n - x)).comp_const_sub n x
  set F : ℝ → ℝ := fun x => A * (Real.smoothTransition (n - x) * Real.exp (-a * x)) with hFdef
  set F1 : ℝ → ℝ := fun x => A * (-st1 (n - x) * Real.exp (-a * x) -
    a * Real.smoothTransition (n - x) * Real.exp (-a * x)) with hF1def
  have hF : ∀ x, HasDerivAt F (F1 x) x := by
    intro x
    have h := ((hs x).mul (hasDerivAt_expneg a x)).const_mul A
    convert h using 1
    rw [hF1def]
    ring
  have hF1 : ∀ x, HasDerivAt F1 (A * (st2 (n - x) * Real.exp (-a * x) +
      2 * a * st1 (n - x) * Real.exp (-a * x) +
      a ^ 2 * Real.smoothTransition (n - x) * Real.exp (-a * x))) x := by
    intro x
    have h := ((((hs1 x).neg).mul (hasDerivAt_expneg a x)).sub
      (((hs x).const_mul a).mul (hasDerivAt_expneg a x))).const_mul A
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hdF : deriv F = F1 := funext fun x => (hF x).deriv
  rw [Hloc, hdF, (hF1 z).deriv, hFdef, gfun]
  ring

namespace DecaySol

variable {ψ u u' : ℝ → ℝ} {R A : ℝ}

/-- For `n ≥ R + 2` and `z > 0`: `−φ_n''(z) + a² φ_n(z) − ψ(z) = −A e^{−az} g_a(n − z)`. -/
theorem Hloc_cutoff_sub (h : DecaySol a ψ u u' R A) {n z : ℝ} (hn : R + 2 ≤ n) (hz : 0 < z) :
    Hloc a (cutoff n u) z - ψ z = -(A * Real.exp (-a * z) * gfun a (n - z)) := by
  rcases le_or_gt z R with hzR | hzR
  · have hev := eventuallyEq_mid (u := u) n (z := z) (by linarith) (by linarith)
    have h2 : deriv (deriv (cutoff n u)) z = deriv (deriv u) z := hev.deriv.deriv_eq
    have h0 : cutoff n u z = u z := hev.eq_of_nhds
    have hg : gfun a (n - z) = 0 := gfun_eq_zero (Or.inr (by linarith))
    rw [Hloc, h2, h0, h.deriv_eq, (h.hu' z).deriv, hg]
    ring
  · have hev := h.eventuallyEq_tail n hzR
    have h2 : Hloc a (cutoff n u) z =
        Hloc a (fun x => A * (Real.smoothTransition (n - x) * Real.exp (-a * x))) z := by
      rw [Hloc, Hloc, hev.deriv.deriv_eq, hev.eq_of_nhds]
    rw [h2, Hloc_tailFun, h.hψtail z (le_of_lt hzR), sub_zero]

/-- Pointwise bound of the defect on `(0, ∞)`. -/
theorem abs_Hloc_cutoff_sub_le (ha : 0 < a) (h : DecaySol a ψ u u' R A) {M : ℝ}
    (hM : ∀ y, |gfun a y| ≤ M) {n z : ℝ} (hn : R + 2 ≤ n) (hz : 0 < z) :
    |Hloc a (cutoff n u) z - ψ z| ≤
      |A| * M * Real.exp (-a * (n - 1) / 2) * Real.exp (-(a / 2) * z) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  rw [h.Hloc_cutoff_sub hn hz, abs_neg, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  by_cases hg : gfun a (n - z) = 0
  · rw [hg, abs_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hM0) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  · have hz1 : n - 1 ≤ z := by
      by_contra hlt
      exact hg (gfun_eq_zero (Or.inr (by linarith [not_le.mp hlt])))
    have he : Real.exp (-a * z) ≤ Real.exp (-a * (n - 1) / 2) * Real.exp (-(a / 2) * z) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hz1)]
    calc |A| * Real.exp (-a * z) * |gfun a (n - z)|
        ≤ |A| * (Real.exp (-a * (n - 1) / 2) * Real.exp (-(a / 2) * z)) * M := by
          gcongr
          exact hM _
      _ = |A| * M * Real.exp (-a * (n - 1) / 2) * Real.exp (-(a / 2) * z) := by ring

/-- `‖(−d² + a²) φ_n − ψ‖_{L²(0,∞)} ≤ |A| M e^{−a(n−1)/2} ‖e^{−az/2}‖` for `n ≥ R + 2`. -/
theorem norm_sub_le (ha : 0 < a) (h : DecaySol a ψ u u' R A) {M : ℝ}
    (hM : ∀ y, |gfun a y| ≤ M) {n : ℝ} (hn : R + 2 ≤ n) :
    ‖((h.isTest n).memLp_Hloc a).toLp _ - h.memLp.toLp _‖ ≤
      |A| * M * Real.exp (-a * (n - 1) / 2) * ‖expVec (half_pos ha)‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (((h.isTest n).memLp_Hloc a).toLp _) (h.memLp.toLp _),
    ((h.isTest n).memLp_Hloc a).coeFn_toLp, h.memLp.coeFn_toLp, expVec_ae (half_pos ha),
    ae_restrict_mem measurableSet_Ioi] with z h1 h2 h3 h4 hz
  rw [h1, Pi.sub_apply, h2, h3, h4, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact h.abs_Hloc_cutoff_sub_le ha hM hn hz

theorem tendsto_exp_shift (ha : 0 < a) :
    Tendsto (fun k : ℕ => Real.exp (-a * ((k : ℝ) - 1) / 2)) atTop (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have h1 : Tendsto (fun k : ℕ => ((k : ℝ) - 1)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h2 := h1.atTop_mul_const_of_neg (show -a / 2 < 0 by linarith)
  refine h2.congr fun k => ?_
  ring

/-- `(−d² + a²) φ_n → ψ` in `L²(0,∞)` as `n → ∞` along the integers. -/
theorem tendsto (ha : 0 < a) (h : DecaySol a ψ u u' R A) :
    Tendsto (fun k : ℕ => ((h.isTest (k : ℝ)).memLp_Hloc a).toLp _) atTop
      (𝓝 (h.memLp.toLp _)) := by
  obtain ⟨M, -, hM⟩ := gfun_bounded a
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => |A| * M * Real.exp (-a * ((k : ℝ) - 1) / 2) *
      ‖expVec (half_pos ha)‖) atTop (𝓝 0) := by
    simpa using ((tendsto_exp_shift ha).const_mul (|A| * M)).mul_const ‖expVec (half_pos ha)‖
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (⌈R⌉₊ + 2)] with k hk
  apply h.norm_sub_le ha hM
  have hR : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hk' : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hk'
  linarith

theorem mem_closure (ha : 0 < a) (h : DecaySol a ψ u u' R A) {s : Set L2}
    (hs : ∀ᶠ k : ℕ in atTop, ((h.isTest (k : ℝ)).memLp_Hloc a).toLp _ ∈ s) :
    h.memLp.toLp _ ∈ closure s :=
  mem_closure_of_tendsto (h.tendsto ha) hs

end DecaySol

/-! ### Part C: the Dirichlet and Robin solutions of compactly supported data; density -/

theorem exists_tail_zero {ψ : ℝ → ℝ} (hs : HasCompactSupport ψ) :
    ∃ R, 0 ≤ R ∧ ∀ z, R ≤ z → ψ z = 0 := by
  obtain ⟨r, hr⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨max r 0 + 1, by positivity, fun z hz => ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hz'
  have h1 := hr hz'
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
  have h2 : z ≤ r := (le_abs_self z).trans h1
  linarith [le_max_left r 0]

theorem I2_eq_zero {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hψR : ∀ z, R ≤ z → ψ z = 0) {z : ℝ} (hz : R ≤ z) : I2 a ψ z = 0 := by
  have hint : IntegrableOn (fun w => Real.exp (-a * w) * ψ w) (Ioi 0) :=
    integrableOn_exp_mul a hψ hs
  have hz0 : 0 ≤ z := hR.trans hz
  have htail : ∫ w in Ioi z, Real.exp (-a * w) * ψ w = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro w hw
    rw [hψR w (hz.trans (le_of_lt hw)), mul_zero]
  rw [I2, tailC, ← Ioc_union_Ioi_eq_Ioi hz0, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hz0)),
    htail, intervalIntegral.integral_of_le hz0]
  ring

theorem I1_eq {ψ : ℝ → ℝ} (hψ : Continuous ψ) {R : ℝ} (hψR : ∀ z, R ≤ z → ψ z = 0) {z : ℝ}
    (hz : R ≤ z) : I1 a ψ z = I1 a ψ R := by
  have hc : Continuous fun w => Real.sinh (a * w) * ψ w :=
    (Real.continuous_sinh.comp (continuous_const.mul continuous_id)).mul hψ
  have h0 : ∫ w in R..z, Real.sinh (a * w) * ψ w = 0 := by
    rw [intervalIntegral.integral_of_le hz]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro w hw
    rw [hψR w (le_of_lt hw.1), mul_zero]
  rw [I1, I1, ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 R)
    (hc.intervalIntegrable R z), h0, add_zero]

theorem solD_tail {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hψR : ∀ z, R ≤ z → ψ z = 0) {z : ℝ} (hz : R ≤ z) :
    solD a ψ z = I1 a ψ R / a * Real.exp (-a * z) := by
  rw [solD, I1_eq hψ hψR hz, I2_eq_zero hψ hs hR hψR hz, mul_zero, add_zero]
  ring

theorem solR_tail {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ) {R : ℝ}
    (hR : 0 ≤ R) (hψR : ∀ z, R ≤ z → ψ z = 0) {z : ℝ} (hz : R ≤ z) :
    solR a β ψ z = (I1 a ψ R / a + tailC a ψ / (a - β)) * Real.exp (-a * z) := by
  rw [solR, solD_tail hψ hs hR hψR hz]
  ring

theorem decaySol_D (ha : 0 < a) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    {R : ℝ} (hR : 0 ≤ R) (hψR : ∀ z, R ≤ z → ψ z = 0) :
    DecaySol a ψ (solD a ψ) (solD' a ψ) R (I1 a ψ R / a) :=
  ⟨fun z => hasDerivAt_solD ha hψ z, fun z => hasDerivAt_solD' ha hψ z, hψ, hs, hR,
    fun _ hz => solD_tail hψ hs hR hψR hz, hψR⟩

theorem decaySol_R (ha : 0 < a) {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hs : HasCompactSupport ψ)
    {R : ℝ} (hR : 0 ≤ R) (hψR : ∀ z, R ≤ z → ψ z = 0) :
    DecaySol a ψ (solR a β ψ) (solR' a β ψ) R (I1 a ψ R / a + tailC a ψ / (a - β)) :=
  ⟨fun z => hasDerivAt_solR ha hψ z, fun z => hasDerivAt_solR' ha hψ z, hψ, hs, hR,
    fun _ hz => solR_tail hψ hs hR hψR hz, hψR⟩

/-- `{(−d²/dz² + a²) φ : φ ∈ C²_c(ℝ), φ(0) = 0}` in `L²(0,∞)`. -/
def rangeD (a : ℝ) : Set L2 :=
  {g | ∃ φ : ℝ → ℝ, ∃ hφ : IsTest φ, φ 0 = 0 ∧ (hφ.memLp_Hloc a).toLp _ = g}

/-- `{(−d²/dz² + a²) φ : φ ∈ C²_c(ℝ), φ'(0) = −β φ(0)}` in `L²(0,∞)`. -/
def rangeR (a β : ℝ) : Set L2 :=
  {g | ∃ φ : ℝ → ℝ, ∃ hφ : IsTest φ, deriv φ 0 = -β * φ 0 ∧ (hφ.memLp_Hloc a).toLp _ = g}

/-- Every real continuous compactly supported `ψ` lies in the closure of `rangeD a`. -/
theorem mem_closure_rangeD (ha : 0 < a) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) :
    (memLp_of_continuous_hasCompactSupport hψ hs).toLp _ ∈ closure (rangeD a) := by
  obtain ⟨R, hR, hψR⟩ := exists_tail_zero hs
  have h := decaySol_D ha hψ hs hR hψR
  refine h.mem_closure ha (Eventually.of_forall fun k => ⟨_, h.isTest (k : ℝ), ?_, rfl⟩)
  simp [cutoff, solD_zero]

/-- Every real continuous compactly supported `ψ` lies in the closure of `rangeR a β` (`β < a`). -/
theorem mem_closure_rangeR (ha : 0 < a) (hab : β < a) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hs : HasCompactSupport ψ) :
    (memLp_of_continuous_hasCompactSupport hψ hs).toLp _ ∈ closure (rangeR a β) := by
  obtain ⟨R, hR, hψR⟩ := exists_tail_zero hs
  have h := decaySol_R (β := β) ha hψ hs hR hψR
  refine h.mem_closure ha ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  refine ⟨_, h.isTest (k : ℝ), ?_, rfl⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hev := DecaySol.eventuallyEq_mid (u := solR a β ψ) (k : ℝ) (z := 0) (by norm_num)
    (by linarith)
  rw [hev.deriv_eq, hev.eq_of_nhds, h.deriv_eq]
  exact solR_robin hab ψ

/-- A submodule of `L²(0,∞)` whose closure contains every real continuous compactly supported
function is dense (Mathlib: `C_c` is dense in `L²`). -/
theorem dense_of_mem_closure {V : Submodule ℂ L2}
    (hV : ∀ (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hs : HasCompactSupport ψ),
      (memLp_of_continuous_hasCompactSupport hψ hs).toLp _ ∈ closure (V : Set L2)) :
    Dense (V : Set L2) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.eq_top_iff']
  intro F
  have hcl : IsClosed (V.topologicalClosure : Set L2) := V.isClosed_topologicalClosure
  rw [← SetLike.mem_coe, ← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨g, hgs, hgn, hgc, hgm⟩ :=
    (Lp.memLp F).exists_hasCompactSupport_eLpNorm_sub_le (by simp : (2 : ℝ≥0∞) ≠ ∞) hε2
  have hrec : Continuous fun z => (g z).re := Complex.continuous_re.comp hgc
  have himc : Continuous fun z => (g z).im := Complex.continuous_im.comp hgc
  have hres : HasCompactSupport fun z => (g z).re := hgs.comp_left Complex.zero_re
  have hims : HasCompactSupport fun z => (g z).im := hgs.comp_left Complex.zero_im
  have hre := hV _ hrec hres
  have him := hV _ himc hims
  rw [← Submodule.topologicalClosure_coe, SetLike.mem_coe] at hre him
  refine ⟨hgm.toLp g, ?_, ?_⟩
  · have hsum : hgm.toLp g = (memLp_of_continuous_hasCompactSupport hrec hres).toLp _ +
        Complex.I • (memLp_of_continuous_hasCompactSupport himc hims).toLp _ := by
      apply Lp.ext
      filter_upwards [hgm.coeFn_toLp,
        Lp.coeFn_add ((memLp_of_continuous_hasCompactSupport hrec hres).toLp _)
          (Complex.I • (memLp_of_continuous_hasCompactSupport himc hims).toLp _),
        Lp.coeFn_smul Complex.I ((memLp_of_continuous_hasCompactSupport himc hims).toLp _),
        (memLp_of_continuous_hasCompactSupport hrec hres).coeFn_toLp,
        (memLp_of_continuous_hasCompactSupport himc hims).coeFn_toLp] with z h1 h2 h3 h4 h5
      rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul, mul_comm]
      exact (Complex.re_add_im (g z)).symm
    rw [SetLike.mem_coe, hsum]
    exact add_mem hre (Submodule.smul_mem _ _ him)
  · rw [Lp.dist_def]
    have he : eLpNorm (⇑F - ⇑(hgm.toLp g)) 2 μ = eLpNorm (⇑F - g) 2 μ := by
      apply eLpNorm_congr_ae
      filter_upwards [hgm.coeFn_toLp] with z hz
      simp [hz]
    rw [he]
    calc (eLpNorm (⇑F - g) 2 μ).toReal ≤ (ENNReal.ofReal (ε / 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hgn
      _ = ε / 2 := ENNReal.toReal_ofReal (by linarith)
      _ < ε := by linarith

/-- The complex span of `rangeD a`. -/
def spanD (a : ℝ) : Submodule ℂ L2 := Submodule.span ℂ (rangeD a)

/-- The complex span of `rangeR a β`. -/
def spanR (a β : ℝ) : Submodule ℂ L2 := Submodule.span ℂ (rangeR a β)

/-- **Density, Dirichlet.** `span_ℂ {(−d²/dz² + a²) φ : φ ∈ C²_c(ℝ), φ(0) = 0}` is dense in
`L²(0,∞)`. -/
theorem dense_spanD (ha : 0 < a) : Dense (spanD a : Set L2) :=
  dense_of_mem_closure fun _ hψ hs => closure_mono Submodule.subset_span (mem_closure_rangeD ha hψ hs)

/-- **Density, Robin.** `span_ℂ {(−d²/dz² + a²) φ : φ ∈ C²_c(ℝ), φ'(0) = −β φ(0)}` is dense in
`L²(0,∞)` (`β < a`). -/
theorem dense_spanR (ha : 0 < a) (hab : β < a) : Dense (spanR a β : Set L2) :=
  dense_of_mem_closure fun _ hψ hs =>
    closure_mono Submodule.subset_span (mem_closure_rangeR ha hab hψ hs)

/-! ### Part D: the two cores -/

/-- The Dirichlet core: complex span of `{φ ∈ C²_c(ℝ) : φ(0) = 0}` in `L²(0,∞)`. -/
def coreD : Submodule ℂ L2 :=
  Submodule.span ℂ {g | ∃ φ : ℝ → ℝ, ∃ hφ : IsTest φ, φ 0 = 0 ∧ hφ.memLp.toLp _ = g}

/-- The Robin core: complex span of `{φ ∈ C²_c(ℝ) : φ'(0) = −β φ(0)}` in `L²(0,∞)`. -/
def coreR (β : ℝ) : Submodule ℂ L2 :=
  Submodule.span ℂ {g | ∃ φ : ℝ → ℝ, ∃ hφ : IsTest φ, deriv φ 0 = -β * φ 0 ∧ hφ.memLp.toLp _ = g}

theorem map_spanD_le (ha : 0 < a) : (spanD a).map (KDop ha : L2 →ₗ[ℂ] L2) ≤ coreD := by
  rw [spanD, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨g, ⟨φ, hφ, hφ0, rfl⟩, rfl⟩
  exact ⟨φ, hφ, hφ0, (KDop_Hloc ha hφ hφ0).symm⟩

theorem map_spanR_le (ha : 0 < a) (hab : β < a) :
    (spanR a β).map (KRop ha β : L2 →ₗ[ℂ] L2) ≤ coreR β := by
  rw [spanR, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨g, ⟨φ, hφ, hφR, rfl⟩, rfl⟩
  exact ⟨φ, hφ, hφR, (KRop_Hloc ha hab hφ hφR).symm⟩

theorem coreD_le_domain (ha : 0 < a) (t : ℝ) : coreD ≤ (HD ha t).domain := by
  rw [coreD, Submodule.span_le]
  rintro _ ⟨φ, hφ, hφ0, rfl⟩
  rw [SetLike.mem_coe, ← KDop_Hloc ha hφ hφ0]
  exact K_mem_domain (KDop_injective ha) _

theorem coreR_le_domain (ha : 0 < a) (hab : β < a) (t : ℝ) : coreR β ≤ (HR ha β t).domain := by
  rw [coreR, Submodule.span_le]
  rintro _ ⟨φ, hφ, hφR, rfl⟩
  rw [SetLike.mem_coe, ← KRop_Hloc ha hab hφ hφR]
  exact K_mem_domain (KRop_injective ha hab) _

/-- **The Dirichlet core is a core of `H_D`.** -/
theorem HD_hasCore (ha : 0 < a) (t : ℝ) : (HD ha t).HasCore coreD :=
  realisation_hasCore (KDop_isSelfAdjoint ha) (KDop_injective ha) (dense_spanD ha)
    (map_spanD_le ha) (coreD_le_domain ha t)

/-- **The Robin core is a core of `H_R`** (`β < a`). -/
theorem HR_hasCore (ha : 0 < a) (hab : β < a) (t : ℝ) : (HR ha β t).HasCore (coreR β) :=
  realisation_hasCore (KRop_isSelfAdjoint ha hab) (KRop_injective ha hab) (dense_spanR ha hab)
    (map_spanR_le ha hab) (coreR_le_domain ha hab t)

/-- **Essential self-adjointness, Dirichlet.** The closure of `H_D|coreD` is `H_D`; in particular
it is self-adjoint. -/
theorem HD_essentiallySelfAdjoint (ha : 0 < a) (t : ℝ) :
    ((HD ha t).domRestrict coreD).closure = HD ha t ∧
      IsSelfAdjoint ((HD ha t).domRestrict coreD).closure := by
  have h := (HD_hasCore ha t).closure_eq
  exact ⟨h, by rw [h]; exact HD_isSelfAdjoint ha t⟩

/-- **Essential self-adjointness, Robin** (`β < a`). -/
theorem HR_essentiallySelfAdjoint (ha : 0 < a) (hab : β < a) (t : ℝ) :
    ((HR ha β t).domRestrict (coreR β)).closure = HR ha β t ∧
      IsSelfAdjoint ((HR ha β t).domRestrict (coreR β)).closure := by
  have h := (HR_hasCore ha hab t).closure_eq
  exact ⟨h, by rw [h]; exact HR_isSelfAdjoint ha hab t⟩

/-- **Uniqueness, Dirichlet.** With `a = √(c − t)`, `t < c − β²`: every self-adjoint operator `T` on
`L²(0,∞)` whose domain contains each `C²` test function `φ` with compact support and `φ(0) = 0`, and
which acts on it as `−φ'' + c φ`, is `H_D`. -/
theorem HD_unique {c t : ℝ} (ht : t < c - β ^ 2) (ha : 0 < aOf c t) {T : L2 →ₗ.[ℂ] L2}
    (hT : IsSelfAdjoint T)
    (hext : ∀ (φ : ℝ → ℝ) (hφ : IsTest φ), φ 0 = 0 →
      ∃ h : hφ.memLp.toLp _ ∈ T.domain,
        (T ⟨hφ.memLp.toLp _, h⟩ : ℝ → ℂ) =ᵐ[μ] fun z => ((-deriv (deriv φ) z + c * φ z : ℝ) : ℂ)) :
    T = HD ha t := by
  refine eq_realisation_of_hasCore (KDop_injective ha) (HD_hasCore ha t) hT ?_
  refine domRestrict_le_of_generators ?_
  rintro _ ⟨φ, hφ, hφ0, rfl⟩
  obtain ⟨hD, hDe⟩ := HD_core ht ha hφ hφ0
  obtain ⟨hT', hTe⟩ := hext φ hφ hφ0
  exact ⟨hD, hT', Lp.ext (hDe.trans hTe.symm)⟩

/-- **Uniqueness, Robin.** With `a = √(c − t)`, `t < c − β²`: every self-adjoint operator `T` on
`L²(0,∞)` whose domain contains each `C²` test function `φ` with compact support and
`φ'(0) = −β φ(0)`, and which acts on it as `−φ'' + c φ`, is `H_R`. -/
theorem HR_unique {c t : ℝ} (ht : t < c - β ^ 2) (ha : 0 < aOf c t) (hab : β < aOf c t)
    {T : L2 →ₗ.[ℂ] L2} (hT : IsSelfAdjoint T)
    (hext : ∀ (φ : ℝ → ℝ) (hφ : IsTest φ), deriv φ 0 = -β * φ 0 →
      ∃ h : hφ.memLp.toLp _ ∈ T.domain,
        (T ⟨hφ.memLp.toLp _, h⟩ : ℝ → ℂ) =ᵐ[μ] fun z => ((-deriv (deriv φ) z + c * φ z : ℝ) : ℂ)) :
    T = HR ha β t := by
  refine eq_realisation_of_hasCore (KRop_injective ha hab) (HR_hasCore ha hab t) hT ?_
  refine domRestrict_le_of_generators ?_
  rintro _ ⟨φ, hφ, hφR, rfl⟩
  obtain ⟨hD, hDe⟩ := HR_core ht ha hab hφ hφR
  obtain ⟨hT', hTe⟩ := hext φ hφ hφR
  exact ⟨hD, hT', Lp.ext (hDe.trans hTe.symm)⟩

/-! ### Manuscript form -/

/-- Proposition 14.2 (§14.2), essential self-adjointness: with `c = ‖κ‖²`, `β > 0`, `t < c − β²` and
`a = √(c − t)`,

* the complex spans of `(−d²/dz² + c − t)` applied to the Dirichlet core and to the Robin core are
  dense in `L²(0,∞)`;
* `coreD`, `coreR β` are cores of `H_D`, `H_R`; the closures of `H_D|coreD`, `H_R|coreR β` are
  `H_D`, `H_R` and are self-adjoint;
* `H_D` (resp. `H_R`) is the only self-adjoint operator on `L²(0,∞)` containing the core functions
  in its domain and acting on them as `−φ'' + c φ`. -/
theorem prop14_2_essential_selfadjoint {κ : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hβ : 0 < β)
    (ht : t < ‖κ‖ ^ 2 - β ^ 2) :
    Dense (spanD (aOf (‖κ‖ ^ 2) t) : Set L2) ∧ Dense (spanR (aOf (‖κ‖ ^ 2) t) β : Set L2) ∧
    (HD (aOf_pos hβ ht) t).HasCore coreD ∧ (HR (aOf_pos hβ ht) β t).HasCore (coreR β) ∧
    IsSelfAdjoint ((HD (aOf_pos hβ ht) t).domRestrict coreD).closure ∧
    IsSelfAdjoint ((HR (aOf_pos hβ ht) β t).domRestrict (coreR β)).closure ∧
    (∀ T : L2 →ₗ.[ℂ] L2, IsSelfAdjoint T →
      (∀ (φ : ℝ → ℝ) (hφ : IsTest φ), φ 0 = 0 →
        ∃ h : hφ.memLp.toLp _ ∈ T.domain,
          (T ⟨hφ.memLp.toLp _, h⟩ : ℝ → ℂ) =ᵐ[μ]
            fun z => ((-deriv (deriv φ) z + ‖κ‖ ^ 2 * φ z : ℝ) : ℂ)) →
      T = HD (aOf_pos hβ ht) t) ∧
    (∀ T : L2 →ₗ.[ℂ] L2, IsSelfAdjoint T →
      (∀ (φ : ℝ → ℝ) (hφ : IsTest φ), deriv φ 0 = -β * φ 0 →
        ∃ h : hφ.memLp.toLp _ ∈ T.domain,
          (T ⟨hφ.memLp.toLp _, h⟩ : ℝ → ℂ) =ᵐ[μ]
            fun z => ((-deriv (deriv φ) z + ‖κ‖ ^ 2 * φ z : ℝ) : ℂ)) →
      T = HR (aOf_pos hβ ht) β t) := by
  have hab := lt_aOf hβ ht
  have ha := aOf_pos hβ ht
  exact ⟨dense_spanD ha, dense_spanR ha hab, HD_hasCore ha t, HR_hasCore ha hab t,
    (HD_essentiallySelfAdjoint ha t).2, (HR_essentiallySelfAdjoint ha hab t).2,
    fun T hT hext => HD_unique ht ha hT hext, fun T hT hext => HR_unique ht ha hab hT hext⟩

end

end Manuscript16.RobinDirichletEssentialSelfAdjoint

#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.graphMap_apply
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.continuous_graphMap
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.closure_eq_self_of_isClosed
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.realisation_hasCore
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.eq_realisation_of_hasCore
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.domRestrict_le_of_generators
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st1
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st2
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st_contDiff2
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st1_contDiff
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.hasDerivAt_st
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.hasDerivAt_st1
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.continuous_st1
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.continuous_st2
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st_eventually_const
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st1_eq_zero
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.st2_eq_zero
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.gfun
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.gfun_eq_zero
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.continuous_gfun
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.gfun_bounded
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.cutoff
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.deriv_eq
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.contDiff
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.memLp
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.isTest
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.eventuallyEq_mid
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.eventuallyEq_tail
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.Hloc_tailFun
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.Hloc_cutoff_sub
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.abs_Hloc_cutoff_sub_le
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.norm_sub_le
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.tendsto_exp_shift
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.tendsto
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.DecaySol.mem_closure
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.exists_tail_zero
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.I2_eq_zero
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.I1_eq
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.solD_tail
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.solR_tail
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.decaySol_D
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.decaySol_R
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.rangeD
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.rangeR
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.mem_closure_rangeD
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.mem_closure_rangeR
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.dense_of_mem_closure
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.spanD
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.spanR
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.dense_spanD
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.dense_spanR
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.coreD
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.coreR
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.map_spanD_le
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.map_spanR_le
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.coreD_le_domain
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.coreR_le_domain
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.HD_hasCore
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.HR_hasCore
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.HD_essentiallySelfAdjoint
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.HR_essentiallySelfAdjoint
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.HD_unique
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.HR_unique
#print axioms Manuscript16.RobinDirichletEssentialSelfAdjoint.prop14_2_essential_selfadjoint
