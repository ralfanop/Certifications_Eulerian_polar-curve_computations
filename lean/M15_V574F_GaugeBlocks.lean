import M15_V574F_TailCutoff

/-! Use bounded multipliers only, on disjoint half-lines. No unbounded
similarity of L² operators is invoked. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option quotPrecheck false
set_option linter.unusedSectionVars false
open MeasureTheory Filter Set Topology ContinuousLinearMap
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace M15.Jost522.Fredholm.ComplexWave
open M15.Fredholm
variable (ν : Measure ℝ) [IsFiniteMeasure ν]
local notation "H" => Ltwo ν
local notation "Op" => H →L[ℂ] H

structure Multiplier where
  f : ℝ → ℂ
  meas : StronglyMeasurable f
  B : ℝ
  bound : ∀ x, ‖f x‖ ≤ B

def Multiplier.op (a : Multiplier) : Op := weightedMul a.f a.meas a.B a.bound

theorem Multiplier.op_ae (a : Multiplier) (f : H) :
    (fun x => a.op ν f x) =ᵐ[ν] fun x => a.f x*f x :=
  weightedMul_ae _ _ _ _ _

def cutMult (s : Set ℝ) (hs : MeasurableSet s) : Multiplier where
  f := s.indicator (fun _ => 1)
  meas := stronglyMeasurable_const.indicator hs
  B := 1
  bound x := by by_cases h : x ∈ s <;> simp [h]

theorem cutMult_eq (s : Set ℝ) (hs : MeasurableSet s) : (cutMult s hs).op ν = cut ν s hs := rfl

def restrictedMult (s : Set ℝ) (hs : MeasurableSet s) (φ : ℝ → ℂ)
    (hm : StronglyMeasurable φ) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x ∈ s, ‖φ x‖ ≤ B) : Multiplier where
  f := s.indicator φ
  meas := hm.indicator hs
  B := B
  bound x := by by_cases h : x ∈ s <;> simp [h,hb,hB]

theorem mult_kernel_equiv (K L : BoundedKernel) (a b c d : Multiplier)
    (h : ∀ x y, a.f x*K.k x y*b.f y = c.f x*L.k x y*d.f y) :
    a.op ν*K.op ν*b.op ν = c.op ν*L.op ν*d.op ν := by
  ext f
  filter_upwards [a.op_ae ν (K.op ν (b.op ν f)),c.op_ae ν (L.op ν (d.op ν f)),
    (K.toL2 ν).operator_ae (b.op ν f),(L.toL2 ν).operator_ae (d.op ν f)] with x ha hc hk hl
  change a.op ν (K.op ν (b.op ν f)) x = c.op ν (L.op ν (d.op ν f)) x
  rw [ha,hc,hk,hl,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [b.op_ae ν f,d.op_ae ν f] with y hb hd
  rw [hb,hd]
  change a.f x*(K.k x y*(b.f y*f y)) = c.f x*(L.k x y*(d.f y*f y))
  calc
    _ = (a.f x*K.k x y*b.f y)*f y := by ring
    _ = _ := by rw [h]; ring

section blocks
variable (K L : BoundedKernel) (φ : ℝ → ℂ) (hφ : ∀ x, φ x ≠ 0)
  (h : ∀ x y, L.k x y = (φ x)⁻¹*K.k x y*φ y)
variable (s : Set ℝ) (hs : MeasurableSet s)
  (hm : StronglyMeasurable φ) (hm' : StronglyMeasurable (fun x => (φ x)⁻¹))
  (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
  (hb : ∀ x ∈ s, ‖φ x‖ ≤ B) (hc : ∀ x ∈ sᶜ, ‖(φ x)⁻¹‖ ≤ C)

local notation "P" => cut ν s hs
local notation "Q" => cut ν sᶜ hs.compl
local notation "A" => (restrictedMult s hs φ hm B hB hb)
local notation "D" => (restrictedMult sᶜ hs.compl (fun x => (φ x)⁻¹) hm' C hC hc)

include hφ h in
theorem gauge_block_AP : (A).op ν*L.op ν*P = P*K.op ν*(A).op ν := by
  simp only [← cutMult_eq]
  apply mult_kernel_equiv
  intro x y
  change s.indicator φ x*L.k x y*s.indicator (fun _ => 1) y =
      s.indicator (fun _ => 1) x*K.k x y*s.indicator φ y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx,hy,h]
  all_goals field_simp [hφ x]

include hφ h in
theorem gauge_block_AD : (A).op ν*L.op ν*(D).op ν = P*K.op ν*Q := by
  simp only [← cutMult_eq]
  apply mult_kernel_equiv
  intro x y
  change s.indicator φ x*L.k x y*((sᶜ).indicator (fun x => (φ x)⁻¹)) y =
      s.indicator (fun _ => 1) x*K.k x y*(sᶜ).indicator (fun _ => 1) y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx,hy,h]
  all_goals field_simp [hφ x,hφ y]

include hφ h in
theorem gauge_block_DQ : (D).op ν*K.op ν*Q = Q*L.op ν*(D).op ν := by
  simp only [← cutMult_eq]
  apply mult_kernel_equiv
  intro x y
  change (sᶜ).indicator (fun x => (φ x)⁻¹) x*K.k x y*(sᶜ).indicator (fun _ => 1) y =
      (sᶜ).indicator (fun _ => 1) x*L.k x y*(sᶜ).indicator (fun x => (φ x)⁻¹) y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx,hy,h]
  all_goals (field_simp [hφ y,hφ x]; ring)

include h in
theorem gauge_block_DA : (D).op ν*K.op ν*(A).op ν = Q*L.op ν*P := by
  simp only [← cutMult_eq]
  apply mult_kernel_equiv
  intro x y
  change (sᶜ).indicator (fun x => (φ x)⁻¹) x*K.k x y*s.indicator φ y =
      (sᶜ).indicator (fun _ => 1) x*L.k x y*s.indicator (fun _ => 1) y
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [hx,hy,h]

include hφ in
theorem gauge_left_faithful (f : H) (hf : (D).op ν f = 0) : Q f = 0 := by
  apply Lp.ext
  filter_upwards [(D).op_ae ν f,cut_ae ν sᶜ hs.compl f, (show (fun x => (0:H) x) =ᵐ[ν] fun _ => 0 from Lp.coeFn_zero ℂ 2 ν)] with x hx hy hz
  rw [hy,hz]
  change (D).op ν f x = _ at hx
  rw [hf,hz] at hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · change 0 = ((sᶜ).indicator (fun x => (φ x)⁻¹)) x*f x at hx
    rw [indicator_of_mem (show x ∈ sᶜ from hxs)] at hx
    have he : f x = 0 := (mul_eq_zero.mp hx.symm).resolve_left (inv_ne_zero (hφ x))
    simp [hxs,he]

end blocks
end M15.Jost522.Fredholm.ComplexWave
