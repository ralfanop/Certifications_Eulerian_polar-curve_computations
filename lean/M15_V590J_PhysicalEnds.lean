import M15_V590J_RealMatching
import M15_V590J_LeftRay

/-! Existence of the undeformed construction even at nonzero real frequency,
and exact identification on both ends of the normalized hierarchy. -/
noncomputable section
open Set Filter Topology Complex
open M15.Jost522.Fredholm
open M15.Jost522.Fredholm.ComplexWave
namespace M15.Normalized.ComplexGeometry

theorem realRayData_exists {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ) (w : UpperWave) :
    Nonempty (RayData k n c 0 w.q) := by
  obtain ⟨R,C,hR,hC,hm⟩ := strip_weighted_tail hk hn 0 c
  refine ⟨⟨hk,hn,R,hR,C,hC,w.nonzero,?_,?_,?_⟩⟩
  · intro z hz
    exact ⟨(hm z hz.1 (by simpa using hz.2)).1,(hm z hz.1 (by simpa using hz.2)).2.1⟩
  · intro x hx
    simpa [shifted_re] using (hm (shifted 0 x) (by simpa [shifted_re] using hx) (by simp [shifted_im])).2.2
  · intro x hx
    have ho := (hm (x:ℂ) (by simpa using hx) (by simp)).2.1
    rw [RayData.shifted_zero,Jplus_real k hk.le n (hR.trans_le hx) ho,Complex.mul_im]
    simp only [Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add]
    exact mul_nonneg w.im_nonneg ((scaledGenerator k hk.le n).D_pos x).le

namespace RayData
variable {k : ℝ} {n : ℕ} {c : ℂ} {w : UpperWave} (d : RayData k n c 0 w.q)

theorem left_real_matching {x : ℝ} (hx : x ≤ -d.R) :
    d.leftWave x = leftJost w d.realGenerator.scatteringProfile 1 c (d.realGenerator.distance x) := by
  unfold leftWave leftJost
  rw [d.jost_real_matching (-x) (by linarith),d.realGenerator.distance_odd]

theorem left_momentum_real_matching {x : ℝ} (hx : x < -d.R) :
    d.leftMomentum x = deriv (leftJost w d.realGenerator.scatteringProfile 1 c) (d.realGenerator.distance x) := by
  unfold leftMomentum
  rw [d.momentum_real_matching (-x) (by linarith),d.realGenerator.distance_odd,
    (leftJost_deriv w d.realGenerator.scatteringProfile 1 c _).deriv]

theorem normalizedGenerator_eq (d : RayData (scale n) n c 0 w.q) :
    d.realGenerator = normalizedGenerator n := rfl

theorem normalized_right_match (d : RayData (scale n) n c 0 w.q) {x : ℝ} (hx : d.R ≤ x) :
    d.jost x = rightJost w (M15.SpatialContinuation.concreteProfile n) 1 c
      ((normalizedGenerator n).distance x) := by
  rw [d.jost_real_matching x hx,d.normalizedGenerator_eq]
  rfl

theorem normalized_left_match (d : RayData (scale n) n c 0 w.q) {x : ℝ} (hx : x ≤ -d.R) :
    d.leftWave x = leftJost w (M15.SpatialContinuation.concreteProfile n) 1 c
      ((normalizedGenerator n).distance x) := by
  rw [d.left_real_matching hx,d.normalizedGenerator_eq]
  rfl

end RayData
end M15.Normalized.ComplexGeometry
