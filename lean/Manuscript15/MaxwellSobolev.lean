import Mathlib
noncomputable section
open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped SchwartzMap InnerProductSpace
namespace Manuscript15.MaxwellSobolev

abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)
abbrev Linfty := Lp ℂ ⊤ (volume : Measure ℝ)
abbrev Pair := PiLp 2 (fun _ : Fin 2 => L2)
def valMap : Pair →L[ℂ] L2 := PiLp.proj 2 _ 0
def derMap : Pair →L[ℂ] L2 := PiLp.proj 2 _ 1
def weakTest (phi : 𝓢(ℝ, ℂ)) : Pair →L[ℂ] ℂ :=
  (innerSL ℂ (phi.toLp 2)).comp derMap +
  (innerSL ℂ ((SchwartzMap.derivCLM ℂ ℂ phi).toLp 2)).comp valMap

def graph : Submodule ℂ Pair := ⨅ phi : 𝓢(ℝ, ℂ), (weakTest phi).ker

abbrev H1 := graph
theorem graph_closed : IsClosed (graph : Set Pair) := by
  classical
  rw [graph,Submodule.coe_iInf]
  exact isClosed_iInter (fun phi => (weakTest phi).isClosed_ker)

instance : CompleteSpace H1 := graph_closed.completeSpace_coe

def J : H1 →L[ℂ] L2 := valMap.comp graph.subtypeL
def D : H1 →L[ℂ] L2 := derMap.comp graph.subtypeL

theorem weak_identity (u : H1) (phi : 𝓢(ℝ, ℂ)) :
    ⟪phi.toLp 2,D u⟫_ℂ + ⟪(SchwartzMap.derivCLM ℂ ℂ phi).toLp 2,J u⟫_ℂ = 0 := by
  have h : (u : Pair) ∈ (weakTest phi).ker := (iInf_le (fun phi => (weakTest phi).ker) phi) u.property
  simpa [weakTest,D,J] using h

theorem graph_norm (u : H1) : ‖u‖^2 = ‖J u‖^2 + ‖D u‖^2 := by
  change ‖(u : Pair)‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  rfl

def multiplier : Linfty →L[ℂ] L2 →L[ℂ] L2 :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ⊤ 2 2

theorem multiplier_ae (f : Linfty) (u : L2) :
    multiplier f u =ᵐ[volume] fun x => f x*u x := by
  exact (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r:=2) f u

/-- Riesz representative of the weak pencil; pairing with a test vector is
the distributional action on the conjugate test function. -/
def pencil (f g : Linfty) : H1 →L[ℂ] H1 :=
  D.adjoint.comp ((multiplier f).comp D) + J.adjoint.comp ((multiplier g).comp J)

theorem pencil_pair (f g : Linfty) (u v : H1) :
    ⟪v,pencil f g u⟫_ℂ =
      ⟪D v,multiplier f (D u)⟫_ℂ + ⟪J v,multiplier g (J u)⟫_ℂ := by
  simp [pencil,inner_add_right,ContinuousLinearMap.adjoint_inner_right]

theorem pencil_bound (f g : Linfty) (u : H1) :
    ‖pencil f g u‖ ≤ ‖pencil f g‖*‖u‖ :=
  (pencil f g).le_opNorm u

theorem pencil_coercive (f g : Linfty) (c : ℝ)
    (hf : ∀ w : L2, c*‖w‖^2 ≤ (⟪w,multiplier f w⟫_ℂ).re)
    (hg : ∀ w : L2, c*‖w‖^2 ≤ (⟪w,multiplier g w⟫_ℂ).re)
    (u : H1) : c*‖u‖^2 ≤ (⟪u,pencil f g u⟫_ℂ).re := by
  rw [pencil_pair,Complex.add_re,graph_norm]
  nlinarith [hf (D u),hg (J u)]

section Lax
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Application of the existing real Lax–Milgram theorem to the realification. -/
theorem complex_bijective (A : H →L[ℂ] H) (c : ℝ) (hc : 0 < c)
    (h : ∀ u, c*‖u‖^2 ≤ (⟪u,A u⟫_ℂ).re) : Function.Bijective A := by
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  let Ar : H →L[ℝ] H := A.restrictScalars ℝ
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp Ar
  have hb : IsCoercive B := by
    refine ⟨c,hc,fun u => ?_⟩
    change c*‖u‖*‖u‖ ≤ ⟪A u,u⟫_ℝ
    rw [real_inner_eq_re_inner ℂ,← inner_conj_symm]
    simp only [RCLike.conj_re]
    simpa [pow_two,mul_assoc] using h u
  let e := hb.continuousLinearEquivOfBilin
  have he : ∀ u : H, e u=A u := by
    intro u
    apply ext_inner_left ℝ
    intro v
    have hh := hb.continuousLinearEquivOfBilin_apply u v
    change ⟪e u,v⟫_ℝ = ⟪A u,v⟫_ℝ at hh
    exact (real_inner_comm (e u) v).trans (hh.trans (real_inner_comm v (A u)))
  exact ⟨fun x y hxy => e.injective (by simpa only [he] using hxy),
    fun y => ⟨e.symm y,by rw [← he]; exact e.apply_symm_apply y⟩⟩

def complexInverse (A : H →L[ℂ] H) (h : Function.Bijective A) : H ≃L[ℂ] H :=
  ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)

theorem inverse_bound (A : H →L[ℂ] H) (c : ℝ) (hc : 0 < c)
    (h : ∀ u, c*‖u‖^2 ≤ (⟪u,A u⟫_ℂ).re) (u : H) :
    c*‖u‖ ≤ ‖A u‖ := by
  by_cases h0 : ‖u‖=0
  · simp [h0]
  · have hu : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hh := (h u).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
    apply (mul_le_mul_iff_right₀ hu).mp
    nlinarith
end Lax

theorem realized_bijective (f g : Linfty) (c : ℝ) (hc : 0 < c)
    (hf : ∀ w : L2, c*‖w‖^2 ≤ (⟪w,multiplier f w⟫_ℂ).re)
    (hg : ∀ w : L2, c*‖w‖^2 ≤ (⟪w,multiplier g w⟫_ℂ).re) :
    Function.Bijective (pencil f g) :=
  complex_bijective (pencil f g) c hc (pencil_coercive f g c hf hg)

end Manuscript15.MaxwellSobolev
#print axioms Manuscript15.MaxwellSobolev.graph_closed
#print axioms Manuscript15.MaxwellSobolev.weak_identity
#print axioms Manuscript15.MaxwellSobolev.graph_norm
#print axioms Manuscript15.MaxwellSobolev.multiplier_ae
#print axioms Manuscript15.MaxwellSobolev.pencil_pair
#print axioms Manuscript15.MaxwellSobolev.pencil_bound
#print axioms Manuscript15.MaxwellSobolev.pencil_coercive
#print axioms Manuscript15.MaxwellSobolev.complex_bijective
#print axioms Manuscript15.MaxwellSobolev.inverse_bound
#print axioms Manuscript15.MaxwellSobolev.realized_bijective
