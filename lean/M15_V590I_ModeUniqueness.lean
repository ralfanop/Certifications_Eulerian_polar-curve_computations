import M15_V574H_ComplexWronskian
import Mathlib.Analysis.ODE.Gronwall

/-! Uniqueness of the concrete Schrödinger initial value problem and the
two-ended outgoing-mode criterion. No frequency restriction is needed
for the differential uniqueness argument. -/
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Complex
namespace M15.SpatialContinuation

def solvesReal (A : ℝ → ℂ) (f : ℝ → ℂ) : Prop :=
  Differentiable ℝ f ∧ ∀ x : ℝ, HasDerivAt (deriv f) (A x*f x) x

theorem solvesReal_sub {A f g : ℝ → ℂ} (hf : solvesReal A f) (hg : solvesReal A g) :
    solvesReal A (fun x => f x-g x) := by
  refine ⟨hf.1.sub hg.1,fun x => ?_⟩
  have he : deriv (fun x => f x-g x) = fun x => deriv f x-deriv g x := by
    funext x
    exact ((hf.1 x).hasDerivAt.sub (hg.1 x).hasDerivAt).deriv
  rw [he]
  convert (hf.2 x).sub (hg.2 x) using 1
  ring

theorem solvesReal_smul {A f : ℝ → ℂ} (hf : solvesReal A f) (c : ℂ) :
    solvesReal A (fun x => c*f x) := by
  refine ⟨(differentiable_const c).mul hf.1,fun x => ?_⟩
  have he : deriv (fun x => c*f x) = fun x => c*deriv f x := by
    funext x
    exact ((hf.1 x).hasDerivAt.const_mul c).deriv
  rw [he]
  convert (hf.2 x).const_mul c using 1
  ring

theorem solvesReal_reflect {A f : ℝ → ℂ} (hf : solvesReal A f) :
    solvesReal (fun x => A (-x)) (fun x => f (-x)) := by
  have hder (x : ℝ) : HasDerivAt (fun x => f (-x)) (-deriv f (-x)) x := by
    convert ((hf.1 (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)) using 1
    simp
  refine ⟨fun x => (hder x).differentiableAt,fun x => ?_⟩
  rw [show deriv (fun x => f (-x)) = fun x => -deriv f (-x) from funext fun x => (hder x).deriv]
  convert ((hf.2 (-x)).scomp x (hasDerivAt_neg x)).neg using 1
  simp

def state (f : ℝ → ℂ) (x : ℝ) : ℂ × ℂ := (f x,deriv f x)

theorem state_deriv {A f : ℝ → ℂ} (hf : solvesReal A f) (x : ℝ) :
    HasDerivAt (state f) (deriv f x,A x*f x) x := by
  exact (hf.1 x).hasDerivAt.prodMk (hf.2 x)

theorem state_norm_bound {A f : ℝ → ℂ} {M : ℝ} {x : ℝ}
    (hM : 1 ≤ M) (ha : ‖A x‖ ≤ M) :
    ‖(deriv f x,A x*f x)‖ ≤ M*‖state f x‖ := by
  rw [Prod.norm_def, state,Prod.norm_def,norm_mul]
  apply max_le
  · calc
      _ ≤ max ‖f x‖ ‖deriv f x‖ := le_max_right _ _
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hM
  · exact mul_le_mul ha (le_max_left _ _) (norm_nonneg _) (by linarith)

theorem zero_initial_right {A f : ℝ → ℂ} (hA : Continuous A) (hf : solvesReal A f)
    {a b : ℝ} (hab : a ≤ b) (h0 : f a=0) (h1 : deriv f a=0) :
    f b = 0 := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.continuousOn : ContinuousOn A (Icc a b))
  let M := max 1 C
  have hM : 1 ≤ M := le_max_left _ _
  have hc : Continuous (state f) := continuous_iff_continuousAt.mpr (fun x => (state_deriv hf x).continuousAt)
  have hh : ‖state f b‖ ≤ gronwallBound 0 M 0 (b-a) :=
    norm_le_gronwallBound_of_norm_deriv_right_le
      (f:=state f) (f':=fun x => (deriv f x,A x*f x)) hc.continuousOn
      (fun x _ => (state_deriv hf x).hasDerivWithinAt)
      (by simp [state,h0,h1])
      (fun x hx => by rw [add_zero]; exact state_norm_bound hM ((hC x ⟨hx.1,hx.2.le⟩).trans (le_max_right _ _)))
      b ⟨hab,le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hh
  have hz := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  exact congrArg Prod.fst hz

theorem zero_initial_global {A f : ℝ → ℂ} (hA : Continuous A) (hf : solvesReal A f)
    {a : ℝ} (h0 : f a=0) (h1 : deriv f a=0) : f = 0 := by
  funext b
  rcases le_total a b with h|h
  · exact zero_initial_right hA hf h h0 h1
  · have hder : deriv (fun x => f (-x)) (-a) = -deriv f a := by
      have hh := ((hf.1 (-(-a))).hasDerivAt.scomp (-a) (hasDerivAt_neg (-a)))
      have hh' : HasDerivAt (fun x => f (-x)) (-deriv f a) (-a) := by simpa using hh
      exact hh'.deriv
    have hz := zero_initial_right (hA.comp continuous_neg) (solvesReal_reflect hf)
      (a:= -a) (b:= -b) (by linarith) (by simpa using h0) (by rw [hder,h1,neg_zero])
    simpa using hz

theorem initial_unique {A f g : ℝ → ℂ} (hA : Continuous A)
    (hf : solvesReal A f) (hg : solvesReal A g) {a : ℝ}
    (h0 : f a=g a) (h1 : deriv f a=deriv g a) : f=g := by
  have he : deriv (fun x => f x-g x) a = deriv f a-deriv g a :=
    ((hf.1 a).hasDerivAt.sub (hg.1 a).hasDerivAt).deriv
  have hh := zero_initial_global hA (solvesReal_sub hf hg) (a:=a)
    (sub_eq_zero.mpr h0) (by rw [he,h1,sub_self])
  funext x
  exact sub_eq_zero.mp (congrFun hh x)

theorem nonzero_state {A f : ℝ → ℂ} (hA : Continuous A)
    (hf : solvesReal A f) (hne : f≠0) (a : ℝ) :
    f a≠0 ∨ deriv f a≠0 := by
  by_contra! h
  exact hne (zero_initial_global hA hf h.1 h.2)

def realWronskian (f g : ℝ → ℂ) (a : ℝ) : ℂ :=
  f a*deriv g a-deriv f a*g a

theorem realWronskian_zero_of_proportional {f g : ℝ → ℂ} (hf : Differentiable ℝ f)
    (c : ℂ) (h : g=fun x => c*f x) (a : ℝ) : realWronskian f g a=0 := by
  rw [h,realWronskian,((hf a).hasDerivAt.const_mul c).deriv]
  ring

theorem wronskian_zero_iff_proportional {A f g : ℝ → ℂ} (hA : Continuous A)
    (hf : solvesReal A f) (hg : solvesReal A g) (hne : f ≠ 0) (a : ℝ) :
    realWronskian f g a=0 ↔ ∃ c : ℂ, g=fun x => c*f x := by
  constructor
  · intro hw
    unfold realWronskian at hw
    rcases nonzero_state hA hf hne a with h|h
    · let c := g a/f a
      refine ⟨c,initial_unique hA hg (solvesReal_smul hf c) (a:=a) ?_ ?_⟩
      · dsimp [c]; field_simp
      · rw [((hf.1 a).hasDerivAt.const_mul c).deriv]
        dsimp [c]
        field_simp
        linear_combination hw
    · by_cases hfa : f a = 0
      · let c := deriv g a/deriv f a
        refine ⟨c,initial_unique hA hg (solvesReal_smul hf c) (a:=a) ?_ ?_⟩
        · rw [hfa, mul_zero]
          rw [hfa,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at hw
          exact hw.resolve_left h
        · rw [((hf.1 a).hasDerivAt.const_mul c).deriv]
          dsimp [c]; field_simp
      · let c := g a/f a
        refine ⟨c,initial_unique hA hg (solvesReal_smul hf c) (a:=a) ?_ ?_⟩
        · dsimp [c]; field_simp
        · rw [((hf.1 a).hasDerivAt.const_mul c).deriv]
          dsimp [c]; field_simp; linear_combination hw
  · rintro ⟨c,h⟩
    exact realWronskian_zero_of_proportional hf.1 c h a

def commonOutgoingMode (f g : ℝ → ℂ) : Prop :=
  ∃ u : ℝ → ℂ, u ≠ 0 ∧ (∃ c : ℂ, u=fun x => c*f x) ∧ (∃ d : ℂ,u=fun x => d*g x)

theorem wronskian_zero_iff_common_mode {A f g : ℝ → ℂ} (hA : Continuous A)
    (hf : solvesReal A f) (hg : solvesReal A g) (hfn : f≠0) (hgn : g≠0) (a : ℝ) :
    realWronskian f g a=0 ↔ commonOutgoingMode f g := by
  rw [wronskian_zero_iff_proportional hA hf hg hfn]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨g,hgn,⟨c,hc⟩,⟨1,by simp⟩⟩
  · rintro ⟨u,hu,⟨c,hc⟩,⟨d,hd⟩⟩
    have hd0 : d ≠ 0 := by intro h; exact hu (by rw [hd,h]; funext x; simp)
    refine ⟨c/d,funext fun x => ?_⟩
    have he := congrFun (hd.symm.trans hc) x
    change d*g x=c*f x at he
    field_simp [hd0]
    linear_combination he

theorem parity_center {A f : ℝ → ℂ} (hA : Continuous A) (heven : ∀ x : ℝ, A (-x) = A x)
    (hf : solvesReal A f) (hn : f≠0) :
    commonOutgoingMode f (fun x => f (-x)) ↔ f 0=0 ∨ deriv f 0=0 := by
  have hg : solvesReal A (fun x => f (-x)) := by
    convert solvesReal_reflect hf using 1
    funext x
    exact heven x |>.symm
  have hgn : (fun x => f (-x)) ≠ 0 := by
    intro h
    apply hn
    funext x
    simpa using congrFun h (-x)
  rw [← wronskian_zero_iff_common_mode hA hf hg hn hgn (0:ℝ)]
  have hd : deriv (fun x => f (-x)) 0 = -deriv f 0 := by
    have hh := ((hf.1 (-(0:ℝ))).hasDerivAt.scomp (0:ℝ) (hasDerivAt_neg (0:ℝ)))
    have hd' : HasDerivAt (fun x => f (-x)) (-deriv f 0) 0 := by simpa using hh
    exact hd'.deriv
  rw [realWronskian,hd,neg_zero]
  rw [show f 0 * -deriv f 0 - deriv f 0 * f 0 = -2*(f 0*deriv f 0) by ring,
    mul_eq_zero,mul_eq_zero]
  norm_num

end M15.SpatialContinuation
