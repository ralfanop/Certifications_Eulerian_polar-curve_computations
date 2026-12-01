import Mathlib

/-! M15 grav-antipodal-J and projectors: actual measure-preserving
pullback on complex L2, including its inverse, orthogonal parity
decomposition and coefficient intertwining on homogeneous fields.
The round S3 measure invariance and harmonic completeness are separate. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Manuscript15.AntipodalGeometricPullback20261201

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

abbrev H (μ : Measure X) := Lp ℂ 2 μ

def pull (a : X → X) (ha : MeasurePreserving a μ μ) :
    H μ →ₗᵢ[ℂ] H μ := Lp.compMeasurePreservingₗᵢ ℂ a ha

theorem pull_ae (a : X → X) (ha : MeasurePreserving a μ μ) (f : H μ) :
    (fun x => pull a ha f x) =ᵐ[μ] (fun x => f (a x)) :=
  Lp.coeFn_compMeasurePreserving f ha

theorem pull_involutive (a : X → X) (ha : MeasurePreserving a μ μ)
    (hi : Function.Involutive a) : Function.Involutive (pull a ha) := by
  intro f
  change Lp.compMeasurePreserving a ha (Lp.compMeasurePreserving a ha f) = f
  rw [← Lp.compMeasurePreserving_comp_apply f ha ha]
  have he : a ∘ a = id := funext hi
  simp [he]

def unitaryPull (a : X → X) (ha : MeasurePreserving a μ μ)
    (hi : Function.Involutive a) : H μ ≃ₗᵢ[ℂ] H μ :=
  LinearIsometryEquiv.ofSurjective (pull a ha)
    (fun f => ⟨pull a ha f, pull_involutive a ha hi f⟩)

def plus (a : X → X) (ha : MeasurePreserving a μ μ) (f : H μ) :=
  (1/2:ℂ) • (f+pull a ha f)

def minus (a : X → X) (ha : MeasurePreserving a μ μ) (f : H μ) :=
  (1/2:ℂ) • (f-pull a ha f)

theorem plus_even (a : X → X) (ha : MeasurePreserving a μ μ)
    (hi : Function.Involutive a) (f : H μ) :
    pull a ha (plus a ha f) = plus a ha f := by
  simp only [plus, map_smul, map_add]
  rw [pull_involutive a ha hi f, add_comm f]

theorem minus_odd (a : X → X) (ha : MeasurePreserving a μ μ)
    (hi : Function.Involutive a) (f : H μ) :
    pull a ha (minus a ha f) = -minus a ha f := by
  simp only [minus,map_smul,map_sub,← smul_neg]
  rw [pull_involutive a ha hi f, neg_sub]

theorem decomposition (a : X → X) (ha : MeasurePreserving a μ μ) (f : H μ) :
    plus a ha f+minus a ha f=f := by
  unfold plus minus
  rw [← smul_add]
  have h : (f+pull a ha f)+(f-pull a ha f)=f+f := by abel
  rw [h, ← two_smul ℂ f, smul_smul]
  norm_num

theorem orthogonal_sectors (a : X → X) (ha : MeasurePreserving a μ μ)
    (f g : H μ) (hf : pull a ha f=f) (hg : pull a ha g= -g) :
    ⟪f,g⟫_ℂ=0 := by
  have h := (pull a ha).inner_map_map f g
  rw [hf,hg,inner_neg_right] at h
  exact (neg_eq_self.mp h)

theorem projected_orthogonal (a : X → X) (ha : MeasurePreserving a μ μ)
    (hi : Function.Involutive a) (f g : H μ) :
    ⟪plus a ha f,minus a ha g⟫_ℂ=0 :=
  orthogonal_sectors a ha _ _ (plus_even a ha hi f) (minus_odd a ha hi g)

theorem pull_homogeneous (a : X → X) (ha : MeasurePreserving a μ μ)
    (f : H μ) (l : ℕ) (hf : ∀ᵐ x ∂μ, f (a x)=(-1:ℂ)^l*f x) :
    pull a ha f = ((-1:ℂ)^l) • f := by
  apply Lp.ext
  filter_upwards [pull_ae a ha f, hf, Lp.coeFn_smul ((-1:ℂ)^l) f] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

end Manuscript15.AntipodalGeometricPullback20261201

#print axioms Manuscript15.AntipodalGeometricPullback20261201.pull_ae
#print axioms Manuscript15.AntipodalGeometricPullback20261201.pull_involutive
#print axioms Manuscript15.AntipodalGeometricPullback20261201.plus_even
#print axioms Manuscript15.AntipodalGeometricPullback20261201.minus_odd
#print axioms Manuscript15.AntipodalGeometricPullback20261201.decomposition
#print axioms Manuscript15.AntipodalGeometricPullback20261201.orthogonal_sectors
#print axioms Manuscript15.AntipodalGeometricPullback20261201.projected_orthogonal
#print axioms Manuscript15.AntipodalGeometricPullback20261201.pull_homogeneous
#print axioms Manuscript15.AntipodalGeometricPullback20261201.unitaryPull
