import M15_Jost522_OrderedIntegrals
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fin.Tuple.Sort

/-! Strict order chambers in the finite product measure. Their disjointness
and equal measure require no non-atomic hypothesis. Repeated coordinates
are dealt with separately by the vanishing of the Fredholm minor. -/
noncomputable section
open MeasureTheory Set BigOperators
open scoped ENNReal
namespace M15.Jost522.Fredholm

abbrev TupleSpace (n : ℕ) := Fin n → ℝ

def productMeasure (n : ℕ) (ν : Measure ℝ) : Measure (TupleSpace n) :=
  Measure.pi (fun _ : Fin n => ν)

instance (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (productMeasure n ν) := by
  unfold productMeasure
  infer_instance

def strictChamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (TupleSpace n) :=
  {x | StrictMono (x ∘ p)}

theorem strictChamber_measurable {n : ℕ} (p : Equiv.Perm (Fin n)) :
    MeasurableSet (strictChamber p) := by
  have h : strictChamber p =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {x : TupleSpace n | x (p i) < x (p j)} := by
    ext x
    simp [strictChamber, StrictMono, Function.comp_def]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => (isOpen_lt (continuous_apply (p i)) (continuous_apply (p j))).measurableSet

theorem strictChamber_sort {n : ℕ} {x : TupleSpace n} {p : Equiv.Perm (Fin n)}
    (h : x ∈ strictChamber p) : p = Tuple.sort x := by
  apply (Tuple.eq_sort_iff).2
  have hs : StrictMono (x ∘ p) := h
  exact ⟨hs.monotone, fun i j hij he => False.elim ((hs hij).ne he)⟩

theorem strictChamber_disjoint (n : ℕ) :
    Pairwise (Function.onFun Disjoint (@strictChamber n)) := by
  intro p q hpq
  apply Set.disjoint_left.2
  intro x hp hq
  exact hpq ((strictChamber_sort hp).trans (strictChamber_sort hq).symm)

theorem strictChamber_cover {n : ℕ} (x : TupleSpace n) (hx : Function.Injective x) :
    x ∈ strictChamber (Tuple.sort x) := by
  change StrictMono (x ∘ Tuple.sort x)
  intro i j hij
  exact lt_of_le_of_ne (Tuple.monotone_sort x hij.le)
    (fun h => hij.ne ((Tuple.sort x).injective (hx h)))

theorem strictChamber_injective {n : ℕ} {p : Equiv.Perm (Fin n)} {x : TupleSpace n}
    (hx : x ∈ strictChamber p) : Function.Injective x := by
  have h : StrictMono (x ∘ p) := hx
  intro i j hij
  have he : (x ∘ p) (p.symm i) = (x ∘ p) (p.symm j) := by simpa using hij
  exact p.symm.injective (h.injective he)

theorem strictChamber_union (n : ℕ) :
    (⋃ p : Equiv.Perm (Fin n), strictChamber p) = {x | Function.Injective x} := by
  ext x
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Set.mem_iUnion.1 h
    exact strictChamber_injective hp
  · intro h
    exact Set.mem_iUnion.2 ⟨Tuple.sort x, strictChamber_cover x h⟩


def permuteTuple {n : ℕ} (p : Equiv.Perm (Fin n)) : TupleSpace n ≃ᵐ TupleSpace n :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p.symm

theorem permuteTuple_apply {n : ℕ} (p : Equiv.Perm (Fin n)) (x : TupleSpace n) :
    permuteTuple p x = x ∘ p := by
  funext i
  change MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) p.symm x i = x (p i)
  simpa using MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => ℝ) p.symm x (p i)

theorem permuteTuple_preserving {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (permuteTuple p) (productMeasure n ν) (productMeasure n ν) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => ν) p.symm

theorem strictChamber_preimage {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (permuteTuple p) ⁻¹' strictChamber (Equiv.refl (Fin n)) = strictChamber p := by
  ext x
  simp [strictChamber,permuteTuple_apply,Function.comp_def]

theorem strictChamber_measure {n : ℕ} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (p : Equiv.Perm (Fin n)) :
    productMeasure n ν (strictChamber p) =
    productMeasure n ν (strictChamber (Equiv.refl (Fin n))) := by
  rw [← strictChamber_preimage p]
  exact (permuteTuple_preserving ν p).measure_preimage
    (strictChamber_measurable _).nullMeasurableSet

theorem productMeasure_mass (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (productMeasure n ν).real univ = (ν.real univ)^n := by
  simp [measureReal_def,productMeasure,Measure.pi_univ,ENNReal.toReal_pow]

theorem strictChamber_factorial_bound (n : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (productMeasure n ν).real (strictChamber (Equiv.refl (Fin n))) ≤
      (ν.real univ)^n / (n.factorial : ℝ) := by
  let μ := productMeasure n ν
  have h := measureReal_mono (μ := μ)
    (subset_univ (⋃ p : Equiv.Perm (Fin n), strictChamber p))
  rw [productMeasure_mass] at h
  have he : μ (⋃ p : Equiv.Perm (Fin n), strictChamber p) =
      (n.factorial : ℝ≥0∞) * μ (strictChamber (Equiv.refl (Fin n))) := by
    rw [measure_iUnion (strictChamber_disjoint n) strictChamber_measurable, tsum_fintype]
    simp only [μ, strictChamber_measure ν, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [measureReal_def, he, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n)).2
  rw [mul_comm]
  exact h

end M15.Jost522.Fredholm
