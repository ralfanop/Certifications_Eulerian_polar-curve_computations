import SpecialImaginaryPoint.M14DLMFIntrinsicSimplicity
import SpecialImaginaryPoint.GegenbauerSpectralRealisation
import Mathlib.Order.OrderIsoNat

/-! Intrinsic increasing enumeration. The compact resolvent is the actual
inverse of the shifted Legendre operator, not an abstract spectral assumption. -/
noncomputable section
namespace Manuscript14Gram.DLMF30
open MeasureTheory Set Filter Topology
open scoped InnerProductSpace
open Manuscript14Gram.Theorem52 Manuscript14Gram.Prop54 Manuscript14Gram.Spectral

theorem closed_legendre_nonneg (x : DClosed.domain) :
    0 ≤ RCLike.re ⟪DClosed x,(x:H)⟫_ℂ := by
  have hc : IsClosed {p : H × H | 0 ≤ RCLike.re ⟪p.2,p.1⟫_ℂ} :=
    isClosed_le continuous_const (by fun_prop)
  have hs : (DPMap.graph : Set (H × H)) ⊆ {p | 0 ≤ RCLike.re ⟪p.2,p.1⟫_ℂ} := by
    intro p hp
    obtain ⟨y,hy,hv⟩ := (LinearPMap.mem_graph_iff DPMap).mp hp
    change 0 ≤ RCLike.re ⟪p.2,p.1⟫_ℂ
    rw [← hy,← hv]
    exact DPMap_inner_self_nonneg y
  have hm := LinearPMap.mem_graph DClosed x
  change ( (x:H), DClosed x) ∈ (DClosed.graph : Set (H × H)) at hm
  rw [DClosed_graph_eq] at hm
  exact closure_minimal hs hc hm

theorem oblate_eigenvalue_nonneg (c l : ℝ) (v : H)
    (hv : v ∈ (AClosed c).domain) (hn : ‖v‖ = 1)
    (he : AClosed c ⟨v,hv⟩ = ((l-c^2:ℝ):ℂ) • v) : 0 ≤ l := by
  have hd := closed_legendre_nonneg ⟨v,hv⟩
  rw [AClosed_apply] at he
  have hD : DClosed ⟨v,hv⟩ = ((l-c^2:ℝ):ℂ) • v + ((c:ℂ)^2) • M v := by
    exact sub_eq_iff_eq_add.mp he
  have hM : ‖M v‖ ≤ 1 := by
    calc ‖M v‖ ≤ ‖M‖ * ‖v‖ := M.le_opNorm v
      _ ≤ 1 := by rw [hn,mul_one]; exact M_norm_le
  have hi : ‖⟪M v,v⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪M v,v⟫_ℂ‖ ≤ ‖M v‖ * ‖v‖ := norm_inner_le_norm _ _
      _ ≤ 1 := by rw [hn,mul_one]; exact hM
  have hr : (⟪M v,v⟫_ℂ).re ≤ 1 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans hi)
  rw [hD,inner_add_left,inner_smul_left,inner_smul_left,
    inner_self_eq_norm_sq_to_K,hn] at hd
  have hd' : 0 ≤ l-c^2+c^2*(⟪M v,v⟫_ℂ).re := by
    have hcast : (c:ℂ)^2 = ((c^2:ℝ):ℂ) := by push_cast <;> rfl
    rw [hcast] at hd
    have hcRe : ((c:ℂ)^2).re = c^2 := by
      rw [pow_two, Complex.mul_re]
      simp [pow_two]
    have hcIm : ((c:ℂ)^2).im = 0 := by
      rw [pow_two, Complex.mul_im]
      simp
    norm_num [Complex.conj_ofReal, Complex.ofReal_one, one_pow, mul_one,
      RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hd
    rw [hcRe,hcIm,zero_mul,sub_zero] at hd
    exact hd
  nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hr)]

theorem orthonormal_sep {κ : Type} (b : HilbertBasis κ ℂ H) {i j : κ}
    (hij : i ≠ j) : 1 ≤ dist (b i) (b j) := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (b i) (b i-b j)
  rw [inner_sub_right,b.orthonormal.inner_eq_zero hij,sub_zero,
    inner_self_eq_norm_sq_to_K,b.orthonormal.norm_eq_one i] at h
  simpa [dist_eq_norm] using h

theorem finite_orthonormal_in_compact {κ : Type} (b : HilbertBasis κ ℂ H)
    (s : Set κ) (K : Set H) (hK : IsCompact K) (hs : ∀ i ∈ s, b i ∈ K) :
    s.Finite := by
  classical
  obtain ⟨T,_,hT,hcover⟩ := hK.finite_cover_balls (by norm_num : (0:ℝ)<1/3)
  have hnear : ∀ i : s, ∃ z : T, dist (b i.1) z.1 < 1/3 := by
    intro i
    have h := hcover (hs i.1 i.2)
    simp only [mem_iUnion, Metric.mem_ball] at h
    obtain ⟨z,hz,hd⟩ := h
    exact ⟨⟨z,hz⟩,hd⟩
  choose F hF using hnear
  have hInj : Function.Injective F := by
    intro i j hij
    by_contra hn
    have hne : i.1 ≠ j.1 := fun h => hn (Subtype.ext h)
    have h1 := hF i
    have h2 := hF j
    rw [hij] at h1
    have htri := dist_triangle (b i.1) (F j).1 (b j.1)
    rw [dist_comm (F j).1 (b j.1)] at htri
    linarith [orthonormal_sep b hne]
  letI : Finite T := hT
  exact Set.finite_coe_iff.mp (Finite.of_injective F hInj)

theorem eigen_sublevel_finite (c : ℝ) {κ : Type} (b : HilbertBasis κ ℂ H)
    (l : κ → ℝ) (hd : ∀ i, b i ∈ (AClosed c).domain)
    (he : ∀ i, AClosed c ⟨b i,hd i⟩ = ((l i-c^2:ℝ):ℂ) • b i)
    (L : ℝ) : {i | l i ≤ L}.Finite := by
  obtain ⟨R,hR,_,hInv⟩ := AClosed_compact_resolvent c
  obtain ⟨K,hK,hsub⟩ := hR.image_closedBall_subset_compact (max 0 L+1)
  apply finite_orthonormal_in_compact b _ K hK
  intro i hi
  have hlo := oblate_eigenvalue_nonneg c (l i) (b i) (hd i)
    (b.orthonormal.norm_eq_one i) (he i)
  have hpre : ((l i+1:ℝ):ℂ) • b i ∈ Metric.closedBall (0:H) (max 0 L+1) := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,b.orthonormal.norm_eq_one,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    change l i ≤ L at hi
    linarith [hi,le_max_right (0:ℝ) L]
  apply hsub
  refine ⟨_,hpre,?_⟩
  have h := hInv ⟨b i,hd i⟩
  rw [he i,← add_smul] at h
  have hcast : ((l i-c^2:ℝ):ℂ)+((c^2+1:ℝ):ℂ)=((l i+1:ℝ):ℂ) := by push_cast; ring
  rw [hcast] at h
  exact h

theorem hilbert_index_infinite {κ : Type} (b : HilbertBasis κ ℂ H) : Infinite κ := by
  classical
  by_contra h
  letI : Finite κ := not_infinite_iff_finite.mp h
  letI : Fintype κ := Fintype.ofFinite κ
  letI : FiniteDimensional ℂ H := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
  exact (Module.Finite.not_linearIndependent_of_infinite eB) eB.orthonormal.linearIndependent

/-- Enumeration by the cardinality of strict lower sets. -/
theorem enumerate_locally_finite_range {κ : Type} [Infinite κ] (l : κ → ℝ)
    (hl : Function.Injective l) (hf : ∀ L : ℝ, {i | l i ≤ L}.Finite) :
    ∃ E : ℕ ≃ κ, StrictMono (l ∘ E) := by
  classical
  let S := Set.range l
  let e : κ ≃ S := Equiv.ofInjective l hl
  have hfin (x : S) : {y : S | y < x}.Finite := by
    let f : {y : S | y < x} → {i : κ | l i ≤ x.1} :=
      fun y => ⟨e.symm y.1, by
        have h := congrArg Subtype.val (e.apply_symm_apply y.1)
        change l (e.symm y.1) = y.1.1 at h
        change l (e.symm y.1) ≤ x.1
        rw [h]
        exact le_of_lt y.2⟩
    have hInj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      apply e.symm.injective
      exact congrArg Subtype.val hab
    letI : Finite {i : κ | l i ≤ x.1} := hf x.1
    exact Set.finite_coe_iff.mp (Finite.of_injective f hInj)
  let rank : S → ℕ := fun x => (hfin x).toFinset.card
  have hr : StrictMono rank := by
    intro x y hxy
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨?_,?_⟩
    · intro z hz
      rw [Set.Finite.mem_toFinset] at hz ⊢
      exact lt_trans hz hxy
    · intro h
      have hx : x ∈ (hfin y).toFinset := by
        rw [Set.Finite.mem_toFinset]
        exact hxy
      rw [← h,Set.Finite.mem_toFinset] at hx
      exact lt_irrefl x hx
  let r : S ≃o Set.range rank :=
    { Equiv.ofInjective rank hr.injective with
      map_rel_iff' := fun {a b} => hr.le_iff_le }
  letI : Infinite S := Infinite.of_injective e e.injective
  letI : Infinite (Set.range rank) := Infinite.of_injective r r.injective
  let N := Nat.Subtype.orderIsoOfNat (Set.range rank)
  refine ⟨N.toEquiv.trans (r.symm.toEquiv.trans e.symm),?_⟩
  intro i j hij
  have h := r.symm.strictMono (N.strictMono hij)
  change (r.symm (N i)).1 < (r.symm (N j)).1 at h
  have hval (z : S) : l (e.symm z) = z.1 := by
    exact congrArg Subtype.val (e.apply_symm_apply z)
  change l (e.symm (r.symm (N i))) < l (e.symm (r.symm (N j)))
  rw [hval,hval]
  exact h

theorem oblateInput_exists (c : ℝ) (hc : 0 < c) : Nonempty (OblateInput c) := by
  obtain ⟨κ,b,l,g,hg,hinj,hbg,hode,hn,hex⟩ := regular_spectrum_complete c hc
  have hE : ∀ i, ∃ h : b i ∈ (AClosed c).domain,
      AClosed c ⟨b i,h⟩ = ((l i-c^2:ℝ):ℂ) • b i := by
    intro i
    rw [hbg i]
    exact regular_solution_eigen c (l i) (g i) (hg i) (hode i)
  choose hd he using hE
  letI := hilbert_index_infinite b
  obtain ⟨E,hmono⟩ := enumerate_locally_finite_range l hinj (eigen_sublevel_finite c b l hd he)
  have hv : ∀ i, ∃ v : ℝ → ℂ, (∀ x, (v x).im = 0) ∧ ContDiff ℝ 2 v ∧
      (∀ x ∈ Icc (-1:ℝ) 1, spheroidalExpr (-c^2) (l i) v x=0) ∧
      ∃ x ∈ Icc (-1:ℝ) 1, v x ≠ 0 := by
    intro i
    obtain ⟨v,hr,hs,ho,hne⟩ := regular_solution_real c (l i) (g i) (hg i)
      (fun x hx => (expr_bridge c _ _ x).trans (hode i x hx)) (hn i)
    exact ⟨v,hr,hs,fun x hx => (expr_bridge c _ _ x).symm.trans (ho x hx),hne⟩
  choose v hr hs ho hne using hv
  refine ⟨{
    lam := l ∘ E
    lam_strictMono := hmono
    Ps := v ∘ E
    Ps_real := fun n => hr (E n)
    Ps_contDiff := fun n => hs (E n)
    Ps_eq := fun n => ho (E n)
    Ps_ne := fun n => hne (E n)
    unique := ?_ }⟩
  intro a w hw hwe hwn
  obtain ⟨i,hi,_,_⟩ := hex a w hw hwe hwn
  obtain ⟨k,hk⟩ := E.surjective i
  refine ⟨k,by simpa [Function.comp_def,hk] using hi,?_⟩
  obtain ⟨z,hz⟩ := regular_solution_proportional c (l i) (v i) w (hs i) hw
    (fun x hx => (expr_bridge c _ _ x).trans (ho i x hx))
    (fun x hx => (expr_bridge c _ _ x).trans (by rw [← hi]; exact hwe x hx)) (hne i)
  exact ⟨z,fun x hx => by simpa [Function.comp_def,hk] using hz hx⟩

#print axioms Manuscript14Gram.DLMF30.closed_legendre_nonneg
#print axioms Manuscript14Gram.DLMF30.oblate_eigenvalue_nonneg
#print axioms Manuscript14Gram.DLMF30.orthonormal_sep
#print axioms Manuscript14Gram.DLMF30.finite_orthonormal_in_compact
#print axioms Manuscript14Gram.DLMF30.eigen_sublevel_finite
#print axioms Manuscript14Gram.DLMF30.hilbert_index_infinite
#print axioms Manuscript14Gram.DLMF30.enumerate_locally_finite_range
#print axioms Manuscript14Gram.DLMF30.oblateInput_exists
end Manuscript14Gram.DLMF30
