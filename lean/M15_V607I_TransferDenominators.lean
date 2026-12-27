import M15_V607I_ForwardFrame

/-! Control of the exact matching denominators and the size of their
affine dependence on the endpoint logarithmic momentum. Constants
for the outgoing state are uniform on every prescribed finite set. -/
noncomputable section
set_option maxHeartbeats 1700000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
open M15.Threshold M15.CentralODE M15.Jost522.Fredholm

namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem growing_basis_bound :
    ∃ C : ℝ, 0<C ∧ ∀ d≥1, ∀ v : State,
      ‖g.basis c v (-((1/d:ℝ):ℂ)^2) d‖ ≤ C*d*‖v‖ := by
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  let C := 2*(Real.cosh 1*Real.exp (M*(Real.cosh 1)^2))
  refine ⟨C,by dsimp [C]; positivity,fun d hd v => ?_⟩
  let e := -((1/d:ℝ):ℂ)^2
  let f := g.basis c v e
  let p := g.basisMom c v e
  let V := Parametric.physicalPotential g.generator.scatteringProfile 1 c
  have h := uniform_forward_position (show 0<d by linarith) hM
    (fun t ht => by simpa [V,abs_of_nonneg ht] using hV t)
    (fun t => g.basis_deriv c v e t)
    (fun t => by simpa [e,V,energyCoeff,sub_neg_eq_add] using g.basisMom_deriv c v e t)
  change ‖f d‖≤_
  apply h.trans
  have hv : (f 0,p 0)=v := g.basisState_zero c v e
  rw [hv]
  unfold C
  have hh : 1+d≤2*d := by linarith
  have hC : 0≤Real.cosh 1*Real.exp (M*(Real.cosh 1)^2) := by positivity
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC) (norm_nonneg v)).trans_eq (by ring)

theorem growing_parity_bound :
    ∃ C : ℝ, 0<C ∧ ∀ d≥1,
      ‖g.evenBasis c (-((1/d:ℝ):ℂ)^2) d‖≤C*d ∧
      ‖g.oddBasis c (-((1/d:ℝ):ℂ)^2) d‖≤C*d := by
  obtain ⟨C,hC,h⟩ := g.growing_basis_bound c
  refine ⟨C,hC,fun d hd => ⟨?_,?_⟩⟩
  · simpa [evenBasis,Prod.norm_def] using h d hd ((1:ℂ),0)
  · simpa [oddBasis,Prod.norm_def] using h d hd ((0:ℂ),1)

theorem energy_moving_sheet {x : ℝ} (hx : 0<x) (j : ℤ) :
    energy (deck j (g.movingZ x)) = -((1/g.generator.distance x:ℝ):ℂ)^2 := by
  rw [energy,g.movingQ_exp hx j,g.movingQ_sq,movingR]
  push_cast
  rfl

theorem transferA_sub (e : ℂ) (s : ℝ) (a b : ℂ) :
    g.transferA c e s a-g.transferA c e s b=-(a-b)*g.oddBasis c e s := by
  unfold transferA
  ring

theorem transferB_sub (e : ℂ) (s : ℝ) (a b : ℂ) :
    g.transferB c e s a-g.transferB c e s b=(a-b)*g.evenBasis c e s := by
  unfold transferB
  ring

theorem moving_parity_bound :
    ∃ C : ℝ, 0<C ∧ ∀ x≥1, ∀ j : ℤ,
      ‖g.evenBasis c (energy (deck j (g.movingZ x))) (g.generator.distance x)‖≤C*g.generator.distance x ∧
      ‖g.oddBasis c (energy (deck j (g.movingZ x))) (g.generator.distance x)‖≤C*g.generator.distance x := by
  obtain ⟨C,hC,h⟩ := g.growing_parity_bound c
  refine ⟨C,hC,fun x hx j => ?_⟩
  rw [g.energy_moving_sheet (zero_lt_one.trans_le hx) j]
  exact h _ (hx.trans (g.generator.distance_ge (by linarith)))

theorem moving_radius_tendsto :
    Tendsto (fun x : ℝ => 1/g.generator.distance x) atTop (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa only [one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop g.hk n)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact one_div_pos.mpr (g.movingD_pos (zero_lt_one.trans_le hx))

end LogGeometry
namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

include m in
theorem matching_proper_upper_nonzero :
    ∀ᶠ x : ℝ in atTop,
      g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x) ≠ 0 ∧
      ‖g.rightProper c (LogGeometry.deck j (g.movingZ x)) (g.generator.distance x)‖≤2 := by
  obtain ⟨R,C,hR,hC,h⟩ := m.connector_uniform_small
  have hdlim := real_distance_atTop g.hk n
  filter_upwards [eventually_gt_atTop m.cutoff,eventually_ge_atTop R,
    hdlim.eventually (eventually_ge_atTop (max 1 (2*C+1)))] with x hx hxR hd
  let d := g.generator.distance x
  let f := g.rightProper c (LogGeometry.deck j (g.movingZ x)) d
  have hd1 : 1≤d := (le_max_left _ _).trans hd
  have hdC : 2*C+1≤d := (le_max_right _ _).trans hd
  have hs := (norm_fst_le _).trans (h x hxR 0 left_mem_uIcc)
  have hs' : ‖m.S x 0-1‖≤1/2 := by
    apply hs.trans
    apply (div_le_iff₀ (show 0<d^2 by positivity)).mpr
    nlinarith
  have he := (m.matching_modulations hx).1
  have hSn : m.S x 0≠0 := by
    intro hn
    rw [hn,zero_sub,norm_neg,norm_one] at hs'
    norm_num at hs'
  have hS : ‖m.S x 0‖≤2 := by
    have h' := norm_add_le (m.S x 0-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at h'
    linarith
  rw [he] at hSn hS
  have hef : 1≤‖Complex.exp (1:ℂ)‖ := by rw [Complex.norm_exp]; simp
  rw [norm_mul] at hS
  exact ⟨fun hf => hSn (by rw [hf,mul_zero]),
    (le_mul_of_one_le_left (norm_nonneg _) hef).trans hS⟩

end MovingFamily
namespace LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def movingSheetMomentum (j : ℤ) (x : ℝ) : ℂ :=
  g.rightMom c (deck j (g.movingZ x)) (g.generator.distance x)/
    g.rightProper c (deck j (g.movingZ x)) (g.generator.distance x)

theorem finite_matching_proper_upper_nonzero (S : Finset ℤ) :
    ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      g.rightProper c (deck j (g.movingZ x)) (g.generator.distance x)≠0 ∧
      ‖g.rightProper c (deck j (g.movingZ x)) (g.generator.distance x)‖≤2 :=
  finite_eventually_uniform S _ (fun j _ =>
    (Classical.choice (movingFamily_exists g c j)).matching_proper_upper_nonzero)

theorem finite_moving_transfer_lower (S : Finset ℤ) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ x : ℝ in atTop, ∀ j∈S,
      let d := g.generator.distance x
      let e := energy (deck j (g.movingZ x))
      let a := g.movingSheetMomentum c j x
      δ/d≤‖g.transferA c e d a‖ ∧ δ/d≤‖g.transferB c e d a‖ := by
  obtain ⟨δ,hδ,hden⟩ := g.finite_sheet_both_lower c S
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [g.moving_radius_tendsto.eventually hden,g.finite_matching_proper_upper_nonzero c S,
    eventually_ge_atTop (1:ℝ)] with x hx hf hx1
  intro j hj
  let d := g.generator.distance x
  let ζ := deck j (g.movingZ x)
  let a := g.movingSheetMomentum c j x
  have hd := g.movingD_pos (zero_lt_one.trans_le hx1)
  obtain ⟨hA,hB⟩ := hx j hj
  obtain ⟨hfn,hf2⟩ := hf j hj
  change δ*(1/d)≤‖g.centerA c ζ‖ at hA
  change δ*(1/d)≤‖g.centerB c ζ‖ at hB
  rw [g.centerA_log_transfer c ζ d hfn,norm_mul] at hA
  rw [g.centerB_log_transfer c ζ d hfn,norm_mul] at hB
  change (δ/2)/d≤‖g.transferA c (energy ζ) d a‖ ∧ (δ/2)/d≤‖g.transferB c (energy ζ) d a‖
  constructor
  · have hh := hA.trans (mul_le_mul_of_nonneg_right hf2 (norm_nonneg _))
    change δ*(1/d)≤2*‖g.transferA c (energy ζ) d a‖ at hh
    linarith [show δ*(1/d)=2*((δ/2)/d) by ring]
  · have hh := hB.trans (mul_le_mul_of_nonneg_right hf2 (norm_nonneg _))
    change δ*(1/d)≤2*‖g.transferB c (energy ζ) d a‖ at hh
    linarith [show δ*(1/d)=2*((δ/2)/d) by ring]

end LogGeometry
end M15.Normalized.ComplexGeometry
