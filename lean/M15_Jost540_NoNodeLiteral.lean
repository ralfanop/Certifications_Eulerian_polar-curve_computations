import M15_Jost540_NodeMoment

/-! Close the literal no-node argument, including uniqueness from vanishing
Cauchy data. No assumption of spectral positivity is used in this proof. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Interval
namespace M15.NodeInequality

theorem zero_cauchy_backward (u du V : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : ∀ x, HasDerivAt du (V x*u x) x) (hV : Continuous V)
    (hb : u b=0) (hdb : du b=0) : u a=0 ∧ du a=0 := by
  let E := fun x => u x^2+du x^2
  have hE (x : ℝ) : HasDerivAt E (2*(1+V x)*u x*du x) x := by
    convert ((hu x).pow 2).add ((hdu x).pow 2) using 1
    simp
    ring
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image
    ((continuous_const.add hV).abs : Continuous (fun x => |1+V x|)).continuousOn
  have hCb (x : ℝ) (hx : x ∈ Icc a b) : |1+V x| ≤ C := hC ⟨x,hx,rfl⟩
  let G := fun x => Real.exp (C*x)*E x
  have hG (x : ℝ) :
      HasDerivAt G (Real.exp (C*x)*(C*E x+2*(1+V x)*u x*du x)) x := by
    convert (((hasDerivAt_id x).const_mul C).exp).mul (hE x) using 1
    simp
    ring
  have hnonneg (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ C*E x+2*(1+V x)*u x*du x := by
    have habs := hCb x hx
    have hC0 := (abs_nonneg (1+V x)).trans habs
    have h1 : 2*|u x*du x| ≤ E x := by
      rw [abs_mul]
      dsimp [E]
      nlinarith [sq_nonneg (|u x|-|du x|),sq_abs (u x),sq_abs (du x)]
    have he : |2*(1+V x)*u x*du x| ≤ C*E x := by
      rw [show 2*(1+V x)*u x*du x = (1+V x)*(2*(u x*du x)) by ring,
        abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul habs h1 (by positivity) hC0
    linarith [(abs_le.mp he).1]
  have hmono : MonotoneOn G (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact (continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt).continuousOn
    · exact fun x _ => (hG x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hG x).deriv]
      exact mul_nonneg (Real.exp_pos _).le (hnonneg x (interior_subset hx))
  have hi := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hg0 : G b=0 := by simp [G,E,hb,hdb]
  rw [hg0] at hi
  have ha0 : E a ≤ 0 := nonpos_of_mul_nonpos_right hi (Real.exp_pos _)
  dsimp [E] at ha0
  constructor <;> nlinarith [sq_nonneg (u a),sq_nonneg (du a)]

end M15.NodeInequality

namespace M15.Jost522.Fredholm.Eulerian
open M15.NodeInequality

theorem static_literal_node_energy_zero {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2)
    (ha : 0 ≤ a) (h : staticMinorDet (s:ℂ)=0) (hn : staticFullPsi (s:ℂ) a=0) :
    (∫ x in Ioi a, realStaticFullSlope s x^2)=0 := by
  obtain ⟨h1,h2⟩ := static_literal_node_inequalities hs0 hs1 ha h hn
  simp_rw [realStaticFull_slope_norm,sq_abs] at h1 h2
  let I := ∫ x in Ioi a, realStaticFullSlope s x^2
  have hI : 0 ≤ I := integral_nonneg fun x => sq_nonneg _
  have hm := nodeMoment_strict a ha
  have hle : I ≤ (∫ x in Ioi a, (x-a)*v x)*I := h1.trans h2
  by_contra hh
  have hp : 0 < I := lt_of_le_of_ne hI (Ne.symm hh)
  have hneg := mul_lt_mul_of_pos_right hm hp
  linarith

theorem static_literal_no_node_half {s a : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2)
    (ha : 0 ≤ a) (h : staticMinorDet (s:ℂ)=0) :
    staticFullPsi (s:ℂ) a ≠ 0 := by
  intro hn
  have hI := static_literal_node_energy_zero hs0 hs1 ha h hn
  have hnode : realStaticFullPsi s a=0 := by simp [realStaticFullPsi,hn]
  have hz (x : ℝ) (hx : a ≤ x) : realStaticFullPsi s x=0 := by
    have h := infinite_node_bound (realStaticFullPsi s) (realStaticFullSlope s) a x hx
      (realStaticFullPsi_deriv s) (realStaticFullSlope_cont s) hnode
      (realStaticFullSlope_sq_integrable ha ‹staticMinorDet (s:ℂ)=0›)
    rw [hI,mul_zero] at h
    nlinarith
  let b := a+1
  have hb : a < b := by dsimp [b]; linarith
  have hdb : realStaticFullSlope s b=0 := by
    have hd := realStaticFullPsi_deriv s b
    have hh : HasDerivAt (realStaticFullPsi s) 0 b := by
      apply (hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hb] with x hx
      exact hz x (show a < x from hx).le
    exact hd.unique hh
  have hzero := zero_cauchy_backward (realStaticFullPsi s) (realStaticFullSlope s)
    (fun x => v x-s*W x) 0 b (by linarith)
    (realStaticFullPsi_deriv s) (realStaticFullSlope_deriv s)
    (v_cont.sub (continuous_const.mul W_cont)) (hz b hb.le) hdb
  have hAt0 : realStaticFullPsi s 0=1 := by
    simp [realStaticFullPsi,staticFullPsi_zero]
  linarith [hzero.1]

theorem static_literal_no_node_full {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1/2)
    (h : staticMinorDet (s:ℂ)=0) (x : ℝ) : staticFullPsi (s:ℂ) x ≠ 0 := by
  change staticPsi (s:ℂ) |x| ≠ 0
  rw [← staticFullPsi_pos_half _ (abs_nonneg x)]
  exact static_literal_no_node_half hs0 hs1 (abs_nonneg x) h

end M15.Jost522.Fredholm.Eulerian
