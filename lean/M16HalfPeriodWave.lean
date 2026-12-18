import Mathlib

/-! M16 §10.1: exact energy-coordinate wave dynamics on arbitrary
integer-frequency coefficient families. The identification with geometric
coclosed one-forms on the round sphere is not assumed proved here. -/
namespace M16HalfPeriodWave

noncomputable def wave (w t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (t*w)*x.1 + Real.sin (t*w)*x.2,
   -Real.sin (t*w)*x.1 + Real.cos (t*w)*x.2)

noncomputable def energy (x : ℝ × ℝ) : ℝ := x.1^2 + x.2^2

theorem wave_zero (w : ℝ) (x : ℝ × ℝ) : wave w 0 x = x := by
  rcases x with ⟨u,v⟩
  simp [wave]

theorem wave_add (w t r : ℝ) (x : ℝ × ℝ) :
    wave w (t+r) x = wave w t (wave w r x) := by
  apply Prod.ext <;> simp [wave, add_mul, Real.sin_add, Real.cos_add] <;> ring

theorem wave_energy (w t : ℝ) (x : ℝ × ℝ) :
    energy (wave w t x) = energy x := by
  unfold energy wave
  dsimp
  calc
    _ = (x.1^2 + x.2^2) * (Real.sin (t*w)^2 + Real.cos (t*w)^2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem integer_phase (n : ℕ) :
    Real.sin ((n : ℝ)*Real.pi) = 0 ∧
    Real.cos ((n : ℝ)*Real.pi) = (-1 : ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add, Real.cos_add, ih.1, ih.2,
        Real.sin_pi, Real.cos_pi, pow_succ]
      constructor <;> ring

theorem halfperiod_mode (n : ℕ) (x : ℝ × ℝ) :
    wave (n : ℝ) Real.pi x = ((-1 : ℝ)^n*x.1, (-1 : ℝ)^n*x.2) := by
  have h := integer_phase n
  simp [wave, mul_comm Real.pi (n : ℝ), h.1, h.2]

theorem halfperiod_shift (n : ℕ) (t : ℝ) (x : ℝ × ℝ) :
    wave (n : ℝ) (t+Real.pi) x =
      wave (n : ℝ) t ((-1 : ℝ)^n*x.1, (-1 : ℝ)^n*x.2) := by
  rw [wave_add, halfperiod_mode]

variable {α : Type*}

noncomputable def evolve (l : α → ℕ) (t : ℝ) (x : α → ℝ × ℝ) : α → ℝ × ℝ :=
  fun k => wave (l k : ℝ) t (x k)

noncomputable def deck (l : α → ℕ) (x : α → ℝ × ℝ) : α → ℝ × ℝ :=
  fun k => ((-1 : ℝ)^(l k)*(x k).1, (-1 : ℝ)^(l k)*(x k).2)

def finiteEnergy (x : α → ℝ × ℝ) : Prop := Summable (fun k => energy (x k))

theorem evolve_zero (l : α → ℕ) (x : α → ℝ × ℝ) : evolve l 0 x = x := by
  funext k
  exact wave_zero _ _

theorem evolve_add (l : α → ℕ) (t r : ℝ) (x : α → ℝ × ℝ) :
    evolve l (t+r) x = evolve l t (evolve l r x) := by
  funext k
  exact wave_add _ _ _ _

theorem evolve_finite_energy_iff (l : α → ℕ) (t : ℝ) (x : α → ℝ × ℝ) :
    finiteEnergy (evolve l t x) ↔ finiteEnergy x := by
  have h : (fun k => energy (evolve l t x k)) = fun k => energy (x k) := by
    funext k
    exact wave_energy _ _ _
  unfold finiteEnergy
  rw [h]

theorem evolve_total_energy (l : α → ℕ) (t : ℝ) (x : α → ℝ × ℝ) :
    (∑' k, energy (evolve l t x k)) = ∑' k, energy (x k) := by
  apply tsum_congr
  intro k
  exact wave_energy _ _ _

theorem full_halfperiod (l : α → ℕ) (x : α → ℝ × ℝ) :
    evolve l Real.pi x = deck l x := by
  funext k
  exact halfperiod_mode _ _

theorem full_deck_equivariance (l : α → ℕ) (t : ℝ) (x : α → ℝ × ℝ) :
    evolve l (t+Real.pi) x = deck l (evolve l t x) := by
  rw [add_comm t Real.pi, evolve_add, full_halfperiod]

theorem full_deck_finite_energy (l : α → ℕ) (x : α → ℝ × ℝ) :
    finiteEnergy (deck l x) ↔ finiteEnergy x := by
  rw [← full_halfperiod]
  exact evolve_finite_energy_iff _ _ _

end M16HalfPeriodWave

#print axioms M16HalfPeriodWave.wave_zero
#print axioms M16HalfPeriodWave.wave_add
#print axioms M16HalfPeriodWave.wave_energy
#print axioms M16HalfPeriodWave.integer_phase
#print axioms M16HalfPeriodWave.halfperiod_mode
#print axioms M16HalfPeriodWave.halfperiod_shift
#print axioms M16HalfPeriodWave.evolve_zero
#print axioms M16HalfPeriodWave.evolve_add
#print axioms M16HalfPeriodWave.evolve_finite_energy_iff
#print axioms M16HalfPeriodWave.evolve_total_energy
#print axioms M16HalfPeriodWave.full_halfperiod
#print axioms M16HalfPeriodWave.full_deck_equivariance
#print axioms M16HalfPeriodWave.full_deck_finite_energy
