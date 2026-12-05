import Manuscript15.LorentzianModeEnergy20261201

noncomputable section
open Set
namespace Manuscript15.LorentzianGlobalEnergy20261201
open Manuscript15.LorentzianModeEnergy20261201

theorem scalar_antitone (m L : ℝ) (D : Set ℝ) (a f v H : ℝ → ℝ)
    (hm : 8 ≤ m) (hD : Convex ℝ D)
    (ha : ∀ t ∈ D, a t ≠ 0) (hH : ∀ t ∈ D, 0 ≤ H t)
    (hd : ∀ t ∈ D, HasDerivAt a (H t*a t) t)
    (hf : ∀ t ∈ D, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ D, HasDerivAt v (-7*H t*v t-scalarWeight m L (a t)*f t) t) :
    AntitoneOn (scalarEnergy m L a f v) D := by
  have h : ∀ t ∈ D, HasDerivAt (scalarEnergy m L a f v)
      (-14*H t*(v t)^2-2*H t*(m-8)/(a t)^2*(f t)^2) t :=
    fun t ht => scalar_energy_derivative m L (H t) t a f v (ha t ht)
      (hd t ht) (hf t ht) (hv t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
  · intro t ht
    exact (h t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact scalar_dissipation m (H t) (a t) (f t) (v t) hm (hH t (interior_subset ht))

theorem tensor_antitone (m : ℝ) (D : Set ℝ) (a f v H : ℝ → ℝ)
    (hD : Convex ℝ D)
    (ha : ∀ t ∈ D, a t ≠ 0) (hH : ∀ t ∈ D, 0 ≤ H t)
    (hd : ∀ t ∈ D, HasDerivAt a (H t*a t) t)
    (hf : ∀ t ∈ D, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ D, HasDerivAt v (-3*H t*v t-m/(a t)^2*f t) t) :
    AntitoneOn (tensorEnergy m a f v) D := by
  have h : ∀ t ∈ D, HasDerivAt (tensorEnergy m a f v)
      (-4*H t*(a t)^2*(v t)^2) t :=
    fun t ht => tensor_energy_derivative m (H t) t a f v (ha t ht)
      (hd t ht) (hf t ht) (hv t ht)
  apply antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
  · intro t ht
    exact (h t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact tensor_dissipation (H t) (a t) (v t) (hH t (interior_subset ht))

theorem scalar_global_bound (m L : ℝ) (D : Set ℝ) (a f v H : ℝ → ℝ)
    (hm : 8 ≤ m) (hL : L ≠ 0) (hD : Convex ℝ D)
    (ha : ∀ t ∈ D, a t ≠ 0) (hH : ∀ t ∈ D, 0 ≤ H t)
    (hd : ∀ t ∈ D, HasDerivAt a (H t*a t) t)
    (hf : ∀ t ∈ D, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ D, HasDerivAt v (-7*H t*v t-scalarWeight m L (a t)*f t) t)
    (t0 t : ℝ) (ht0 : t0 ∈ D) (ht : t ∈ D) (hle : t0 ≤ t) :
    (f t)^2 ≤ L^2/6*scalarEnergy m L a f v t0 := by
  exact scalar_bound m L (a t) (f t) (v t) _ hm hL
    (scalar_antitone m L D a f v H hm hD ha hH hd hf hv ht0 ht hle)

theorem tensor_global_bound (m : ℝ) (D : Set ℝ) (a f v H : ℝ → ℝ)
    (hm : 0 < m) (hD : Convex ℝ D)
    (ha : ∀ t ∈ D, a t ≠ 0) (hH : ∀ t ∈ D, 0 ≤ H t)
    (hd : ∀ t ∈ D, HasDerivAt a (H t*a t) t)
    (hf : ∀ t ∈ D, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ D, HasDerivAt v (-3*H t*v t-m/(a t)^2*f t) t)
    (t0 t : ℝ) (ht0 : t0 ∈ D) (ht : t ∈ D) (hle : t0 ≤ t) :
    (f t)^2 ≤ tensorEnergy m a f v t0/m := by
  exact tensor_bound m (a t) (f t) (v t) _ hm
    (tensor_antitone m D a f v H hD ha hH hd hf hv ht0 ht hle)

end Manuscript15.LorentzianGlobalEnergy20261201

#print axioms Manuscript15.LorentzianGlobalEnergy20261201.scalar_antitone
#print axioms Manuscript15.LorentzianGlobalEnergy20261201.tensor_antitone
#print axioms Manuscript15.LorentzianGlobalEnergy20261201.scalar_global_bound
#print axioms Manuscript15.LorentzianGlobalEnergy20261201.tensor_global_bound
