import Mathlib
noncomputable section
namespace Manuscript17.Dec17MRSQuadrature
open Real
/-! cor:m17-res-asymptotic, numerical paragraph. Exact transformed
quadrature identities, endpoint regularisation and enclosure transfer.
L denotes the actual Langevin function when instantiated; its monotonic
inverse and rigorous integration data must be supplied separately. -/
def u (U t : ℝ) := U*(1-t^2)
def B (L : ℝ→ℝ) (v : ℝ) := L v/v
def R (L : ℝ→ℝ) (U t : ℝ) := 2*U*t/Real.sqrt ((L U)^2-(L (u U t))^2)
def a (A : ℝ) := A/2
def F (A : ℝ) := A^2/16
def Iα (L D : ℝ→ℝ) (U t : ℝ) := R L U t/Real.pi*(u U t*L (u U t)*D (u U t))
def Iminus (L D : ℝ→ℝ) (U t : ℝ) := R L U t/Real.pi*(16*D (u U t)/B L (u U t))
def Iplus (L : ℝ→ℝ) (U t : ℝ) := R L U t/Real.pi*16

theorem u_endpoint_left (U : ℝ) : u U 0=U := by simp [u]
theorem u_endpoint_right (U : ℝ) : u U 1=0 := by simp [u]
theorem u_positive (U t : ℝ) (hU : 0 < U) (ht : 0 ≤ t) (ht' : t < 1) : 0 < u U t := by
  unfold u
  apply mul_pos hU
  nlinarith [mul_pos (sub_pos.mpr ht') (show 0 < 1+t by linarith)]
theorem u_strict_below (U t : ℝ) (hU : 0 < U) (ht : 0 < t) : u U t < U := by
  unfold u
  nlinarith [mul_pos hU (pow_pos ht 2)]
theorem u_derivative (U t : ℝ) : HasDerivAt (u U) (-2*U*t) t := by
  unfold u
  convert ((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).const_mul U using 1
  · rfl
  · simp [id_eq] <;> ring
theorem u_deficit (U t : ℝ) : U-u U t=U*t^2 := by unfold u; ring
theorem B_positive (L : ℝ→ℝ) (v : ℝ) (hv : 0 < v) (hL : 0 < L v) : 0 < B L v := div_pos hL hv
theorem h_from_B (L : ℝ→ℝ) (v : ℝ) (hv : v ≠ 0) (hL : L v ≠ 0) :
    4*v/L v=4/B L v := by unfold B; field_simp [hv,hL]
theorem radicand_factor (A b : ℝ) : A^2-b^2=(A-b)*(A+b) := by ring
theorem radicand_positive (L : ℝ→ℝ) (U t : ℝ) (hU : 0 < U) (ht : 0 < t) (ht' : t < 1)
    (hL : StrictMonoOn L (Set.Icc 0 U)) (h0 : L 0=0) :
    0 < (L U)^2-(L (u U t))^2 := by
  have hu := u_positive U t hU ht.le ht'
  have hh := u_strict_below U t hU ht
  have h1 := hL (show (0:ℝ) ∈ Set.Icc 0 U from ⟨le_rfl,hU.le⟩) ⟨hu.le,hh.le⟩ hu
  have h2 := hL ⟨hu.le,hh.le⟩ (show U ∈ Set.Icc 0 U from ⟨hU.le,le_rfl⟩) hh
  rw [h0] at h1
  rw [radicand_factor]
  exact mul_pos (sub_pos.mpr h2) (by linarith)
theorem R_positive (L : ℝ→ℝ) (U t : ℝ) (hU : 0 < U) (ht : 0 < t)
    (hd : 0 < (L U)^2-(L (u U t))^2) : 0 < R L U t := by unfold R; positivity
theorem R_squared (L : ℝ→ℝ) (U t : ℝ) (hd : 0 < (L U)^2-(L (u U t))^2) :
    R L U t^2=4*U^2*t^2/((L U)^2-(L (u U t))^2) := by
  unfold R
  rw [div_pow,Real.sq_sqrt hd.le]
  ring
theorem R_regularized_square (L : ℝ→ℝ) (U t S : ℝ) (ht : t ≠ 0) (hU : U ≠ 0)
    (hd : 0 < (L U)^2-(L (u U t))^2) (h : L U-L (u U t)=U*t^2*S) :
    R L U t^2=4*U/(S*(L U+L (u U t))) := by
  rw [R_squared L U t hd,radicand_factor,h]
  have hne : S*(L U+L (u U t)) ≠ 0 := by
    intro he
    have hh : (L U)^2-(L (u U t))^2=U*t^2*(S*(L U+L (u U t))) := by rw [radicand_factor,h]; ring
    rw [he,mul_zero] at hh
    linarith
  have hs := (mul_ne_zero_iff.mp hne).1
  have hl := (mul_ne_zero_iff.mp hne).2
  field_simp [ht,hU,hs,hl] <;> ring
theorem angular_jacobian (U t A b d : ℝ) (hA : 0 < A)
    (hd : 0 < A^2-b^2) :
    (2*U*t*d/A)/Real.sqrt (1-(b/A)^2)=2*U*t*d/Real.sqrt (A^2-b^2) := by
  have he : 1-(b/A)^2=(A^2-b^2)/A^2 := by field_simp [hA.ne'] <;> ring
  rw [he,Real.sqrt_div hd.le,Real.sqrt_sq_eq_abs,abs_of_pos hA]
  have hs := (Real.sqrt_pos.2 hd).ne'
  field_simp [hA.ne',hs] <;> ring
theorem lower_integrand_cancel (L D : ℝ→ℝ) (U t : ℝ)
    (hu : u U t ≠ 0) (hl : L (u U t) ≠ 0) :
    Iminus L D U t=R L U t/Real.pi*(16*D (u U t)*u U t/L (u U t)) := by
  unfold Iminus B
  field_simp [hu,hl,Real.pi_ne_zero] <;> ring
theorem difference_integrand (L D : ℝ→ℝ) (U t : ℝ) :
    Iplus L U t-2*Iminus L D U t=16*R L U t/Real.pi*(1-2*D (u U t)/B L (u U t)) := by
  unfold Iplus Iminus
  ring
theorem difference_sign (L D : ℝ→ℝ) (U t : ℝ) (hR : 0 < R L U t) (hb : 0 < B L (u U t)) :
    0 < Iplus L U t-2*Iminus L D U t ↔ 2*D (u U t) < B L (u U t) := by
  rw [difference_integrand]
  have hp : 0 < 16*R L U t/Real.pi := by positivity
  rw [mul_pos_iff_of_pos_left hp,sub_pos,div_lt_iff₀ hb,one_mul]
theorem F_from_a (A : ℝ) : F A=(a A)^2/4 := by unfold F a; ring
theorem a_monotone : StrictMono a := by intro x y h; unfold a; linarith
theorem F_monotone_positive : StrictMonoOn F (Set.Ioi 0) := by
  intro x hx y hy h
  unfold F
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  nlinarith [mul_pos (sub_pos.mpr h) (add_pos hy' hx')]
theorem bracket_a (A lo hi : ℝ) (hlo : lo ≤ A) (hhi : A ≤ hi) :
    a lo ≤ a A ∧ a A ≤ a hi := ⟨a_monotone.monotone hlo,a_monotone.monotone hhi⟩
theorem bracket_F (A lo hi : ℝ) (hl : 0 < lo) (hlo : lo ≤ A) (hhi : A ≤ hi) :
    F lo ≤ F A ∧ F A ≤ F hi :=
  ⟨F_monotone_positive.monotoneOn hl (hl.trans_le hlo) hlo,
   F_monotone_positive.monotoneOn (hl.trans_le hlo) (hl.trans_le (hlo.trans hhi)) hhi⟩
theorem root_bracket (G : ℝ→ℝ) (h : StrictMono G) (lo hi x : ℝ)
    (hl : G lo < 0) (hh : 0 < G hi) (hx : G x=0) : lo < x ∧ x < hi := by
  constructor
  · by_contra! hn; linarith [h.monotone hn]
  · by_contra! hn; linarith [h.monotone hn]
theorem root_bracket_condition (L H : ℝ→ℝ) (hL : ∀ x, 0 < L x)
    (h : StrictMono (fun x => H x/L x)) (lo hi x : ℝ)
    (hl : H lo-2*L lo < 0) (hh : 0 < H hi-2*L hi) (hx : H x=2*L x) :
    lo < x ∧ x < hi := by
  apply root_bracket (fun y => H y/L y-2) (fun a b hab => sub_lt_sub_right (h hab) _) lo hi x
  · have he := (div_lt_iff₀ (hL lo)).2 (show H lo < 2*L lo by linarith); linarith
  · have he := (lt_div_iff₀ (hL hi)).2 (show 2*L hi < H hi by linarith); linarith
  · rw [hx]
    field_simp [(hL x).ne'] <;> ring
theorem enclosure_from_monotone (f : ℝ→ℝ) (hf : Monotone f) (lo hi x L H : ℝ)
    (hlo : lo ≤ x) (hhi : x ≤ hi) (hL : L ≤ f lo) (hH : f hi ≤ H) :
    L ≤ f x ∧ f x ≤ H :=
  ⟨hL.trans (hf hlo),(hf hhi).trans hH⟩
#print axioms u_endpoint_left
#print axioms u_endpoint_right
#print axioms u_positive
#print axioms u_strict_below
#print axioms u_derivative
#print axioms u_deficit
#print axioms B_positive
#print axioms h_from_B
#print axioms radicand_factor
#print axioms radicand_positive
#print axioms R_positive
#print axioms R_squared
#print axioms R_regularized_square
#print axioms angular_jacobian
#print axioms lower_integrand_cancel
#print axioms difference_integrand
#print axioms difference_sign
#print axioms F_from_a
#print axioms a_monotone
#print axioms F_monotone_positive
#print axioms bracket_a
#print axioms bracket_F
#print axioms root_bracket
#print axioms root_bracket_condition
#print axioms enclosure_from_monotone
end Manuscript17.Dec17MRSQuadrature
