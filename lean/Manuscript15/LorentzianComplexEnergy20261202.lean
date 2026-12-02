import Manuscript15.LorentzianGlobalEnergy20261201

/-! M15 §11.10: complex mode energy equals the sum of the actual real
and imaginary component energies. Apply the real-mode results to both
components, with the component ODEs as explicit hypotheses. -/
noncomputable section
open Set
namespace Manuscript15.LorentzianComplexEnergy20261202
open Manuscript15.LorentzianModeEnergy20261201
open Manuscript15.LorentzianGlobalEnergy20261201

def scalarComplexEnergy (m L : ℝ) (a : ℝ → ℝ) (f v : ℝ → ℂ) (t : ℝ) :=
  ‖v t‖^2+scalarWeight m L (a t)*‖f t‖^2

def tensorComplexEnergy (m : ℝ) (a : ℝ → ℝ) (f v : ℝ → ℂ) (t : ℝ) :=
  (a t)^2*‖v t‖^2+m*‖f t‖^2

theorem norm_split (z : ℂ) : ‖z‖^2=z.re^2+z.im^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem scalar_split (m L : ℝ) (a : ℝ → ℝ) (f v : ℝ → ℂ) (t : ℝ) :
    scalarComplexEnergy m L a f v t =
      scalarEnergy m L a (fun s => (f s).re) (fun s => (v s).re) t+
      scalarEnergy m L a (fun s => (f s).im) (fun s => (v s).im) t := by
  unfold scalarComplexEnergy scalarEnergy
  rw [norm_split,norm_split]
  ring

theorem tensor_split (m : ℝ) (a : ℝ → ℝ) (f v : ℝ → ℂ) (t : ℝ) :
    tensorComplexEnergy m a f v t =
      tensorEnergy m a (fun s => (f s).re) (fun s => (v s).re) t+
      tensorEnergy m a (fun s => (f s).im) (fun s => (v s).im) t := by
  unfold tensorComplexEnergy tensorEnergy
  rw [norm_split,norm_split]
  ring

theorem scalar_complex_antitone (m L : ℝ) (D : Set ℝ) (a H : ℝ → ℝ)
    (f v : ℝ → ℂ) (hm : 8 ≤ m) (hD : Convex ℝ D)
    (ha : ∀ t ∈ D, a t ≠ 0) (hH : ∀ t ∈ D, 0 ≤ H t)
    (hd : ∀ t ∈ D, HasDerivAt a (H t*a t) t)
    (hf : ∀ t ∈ D, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ D, HasDerivAt v
      ((-7*H t) • v t-(scalarWeight m L (a t)) • f t) t) :
    AntitoneOn (scalarComplexEnergy m L a f v) D := by
  have hfr : ∀ t ∈ D, HasDerivAt (fun s => (f s).re) (v t).re t := by
    intro t ht
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have hfi : ∀ t ∈ D, HasDerivAt (fun s => (f s).im) (v t).im t := by
    intro t ht
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have hvr : ∀ t ∈ D, HasDerivAt (fun s => (v s).re)
      (-7*H t*(v t).re-scalarWeight m L (a t)*(f t).re) t := by
    intro t ht
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hv t ht)
    rw [map_sub, map_smul, map_smul] at h
    exact h
  have hvi : ∀ t ∈ D, HasDerivAt (fun s => (v s).im)
      (-7*H t*(v t).im-scalarWeight m L (a t)*(f t).im) t := by
    intro t ht
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hv t ht)
    rw [map_sub, map_smul, map_smul] at h
    exact h
  intro x hx y hy hxy
  rw [scalar_split,scalar_split]
  exact add_le_add
    (scalar_antitone m L D a _ _ H hm hD ha hH hd hfr hvr hx hy hxy)
    (scalar_antitone m L D a _ _ H hm hD ha hH hd hfi hvi hx hy hxy)

theorem tensor_complex_antitone (m : ℝ) (D : Set ℝ) (a H : ℝ → ℝ)
    (f v : ℝ → ℂ) (hD : Convex ℝ D)
    (ha : ∀ t ∈ D, a t ≠ 0) (hH : ∀ t ∈ D, 0 ≤ H t)
    (hd : ∀ t ∈ D, HasDerivAt a (H t*a t) t)
    (hf : ∀ t ∈ D, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ D, HasDerivAt v
      ((-3*H t) • v t-(m/(a t)^2) • f t) t) :
    AntitoneOn (tensorComplexEnergy m a f v) D := by
  have hfr : ∀ t ∈ D, HasDerivAt (fun s => (f s).re) (v t).re t := by
    intro t ht
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have hfi : ∀ t ∈ D, HasDerivAt (fun s => (f s).im) (v t).im t := by
    intro t ht
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
  have hvr : ∀ t ∈ D, HasDerivAt (fun s => (v s).re)
      (-3*H t*(v t).re-m/(a t)^2*(f t).re) t := by
    intro t ht
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hv t ht)
    rw [map_sub, map_smul, map_smul] at h
    exact h
  have hvi : ∀ t ∈ D, HasDerivAt (fun s => (v s).im)
      (-3*H t*(v t).im-m/(a t)^2*(f t).im) t := by
    intro t ht
    have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hv t ht)
    rw [map_sub, map_smul, map_smul] at h
    exact h
  intro x hx y hy hxy
  rw [tensor_split,tensor_split]
  exact add_le_add
    (tensor_antitone m D a _ _ H hD ha hH hd hfr hvr hx hy hxy)
    (tensor_antitone m D a _ _ H hD ha hH hd hfi hvi hx hy hxy)

theorem scalar_complex_bound (m L a E : ℝ) (f v : ℂ) (hm : 8 ≤ m)
    (hL : L ≠ 0) (hE : ‖v‖^2+scalarWeight m L a*‖f‖^2 ≤ E) :
    ‖f‖^2 ≤ L^2/6*E :=
  scalar_bound m L a ‖f‖ ‖v‖ E hm hL hE

theorem tensor_complex_bound (m a E : ℝ) (f v : ℂ) (hm : 0 < m)
    (hE : a^2*‖v‖^2+m*‖f‖^2 ≤ E) :
    ‖f‖^2 ≤ E/m :=
  tensor_bound m a ‖f‖ ‖v‖ E hm hE

end Manuscript15.LorentzianComplexEnergy20261202
#print axioms Manuscript15.LorentzianComplexEnergy20261202.norm_split
#print axioms Manuscript15.LorentzianComplexEnergy20261202.scalar_split
#print axioms Manuscript15.LorentzianComplexEnergy20261202.tensor_split
#print axioms Manuscript15.LorentzianComplexEnergy20261202.scalar_complex_antitone
#print axioms Manuscript15.LorentzianComplexEnergy20261202.tensor_complex_antitone
#print axioms Manuscript15.LorentzianComplexEnergy20261202.scalar_complex_bound
#print axioms Manuscript15.LorentzianComplexEnergy20261202.tensor_complex_bound
