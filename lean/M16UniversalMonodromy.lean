import Mathlib

/-! Manuscript 16 (20261126 KREIN), §10.1–3 and §10.5.
The group and the translated Duhamel integral law are explicit hypotheses.
These results concern all times and arbitrary module-valued Cauchy data,
not a finite truncation. Analytic construction of the integral and of
the generator is a separate obligation. -/
namespace M16UniversalMonodromy

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

def orbit (T : ℝ → E →ₗ[K] E) (b : ℝ → E) (x : E) (t : ℝ) : E :=
  T t x + b t

def defect (T : ℝ → E →ₗ[K] E) (S : E →ₗ[K] E) (τ : ℝ) : E →ₗ[K] E :=
  T τ - S

theorem orbit_zero (T : ℝ → E →ₗ[K] E) (b : ℝ → E)
    (hT : ∀ x, T 0 x = x) (hb : b 0 = 0) (x : E) :
    orbit T b x 0 = x := by
  simp [orbit, hT, hb]

theorem translated_orbit_difference (T : ℝ → E →ₗ[K] E)
    (S : E →ₗ[K] E) (b : ℝ → E) (τ : ℝ)
    (hT : ∀ t u x, T (t + u) x = T t (T u x))
    (hS : ∀ t x, T t (S x) = S (T t x))
    (hb : ∀ t, b (t + τ) = T t (b τ) + S (b t))
    (x : E) (t : ℝ) :
    orbit T b x (t + τ) - S (orbit T b x t) =
      T t (defect T S τ x + b τ) := by
  simp only [orbit, defect, LinearMap.sub_apply, hT, hb, map_add, map_sub, hS]
  abel

theorem deck_iff_defect_equation (T : ℝ → E →ₗ[K] E)
    (S : E →ₗ[K] E) (b : ℝ → E) (τ : ℝ)
    (h0 : ∀ x, T 0 x = x) (hb0 : b 0 = 0)
    (hT : ∀ t u x, T (t + u) x = T t (T u x))
    (hS : ∀ t x, T t (S x) = S (T t x))
    (hb : ∀ t, b (t + τ) = T t (b τ) + S (b t))
    (x : E) :
    (∀ t, orbit T b x (t + τ) = S (orbit T b x t)) ↔
      defect T S τ x = -b τ := by
  constructor
  · intro h
    have hh := h 0
    rw [zero_add, orbit_zero T b h0 hb0] at hh
    change T τ x + b τ = S x at hh
    change T τ x - S x = -b τ
    calc
      T τ x - S x = T τ x - (T τ x + b τ) := by rw [hh]
      _ = -b τ := by abel
  · intro h t
    apply sub_eq_zero.mp
    rw [translated_orbit_difference T S b τ hT hS hb, h, neg_add_cancel, map_zero]

theorem existence_iff_range (T : ℝ → E →ₗ[K] E)
    (S : E →ₗ[K] E) (b : ℝ → E) (τ : ℝ)
    (h0 : ∀ x, T 0 x = x) (hb0 : b 0 = 0)
    (hT : ∀ t u x, T (t + u) x = T t (T u x))
    (hS : ∀ t x, T t (S x) = S (T t x))
    (hb : ∀ t, b (t + τ) = T t (b τ) + S (b t)) :
    (∃ x, ∀ t, orbit T b x (t + τ) = S (orbit T b x t)) ↔
      -b τ ∈ LinearMap.range (defect T S τ) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (deck_iff_defect_equation T S b τ h0 hb0 hT hS hb x).mp hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, (deck_iff_defect_equation T S b τ h0 hb0 hT hS hb x).mpr hx⟩

theorem solution_coset (F : E →ₗ[K] E) (c x₀ : E) (h₀ : F x₀ = c) (x : E) :
    F x = c ↔ x - x₀ ∈ LinearMap.ker F := by
  change F x = c ↔ F (x - x₀) = 0
  rw [map_sub, h₀, sub_eq_zero]

theorem free_halfperiod_obstruction (T : ℝ → E →ₗ[K] E)
    (S : E →ₗ[K] E) (b : ℝ → E) (τ : ℝ)
    (h0 : ∀ x, T 0 x = x) (hb0 : b 0 = 0)
    (hT : ∀ t u x, T (t + u) x = T t (T u x))
    (hS : ∀ t x, T t (S x) = S (T t x))
    (hb : ∀ t, b (t + τ) = T t (b τ) + S (b t))
    (hfree : T τ = S) (x : E) :
    (∀ t, orbit T b x (t + τ) = S (orbit T b x t)) ↔ b τ = 0 := by
  rw [deck_iff_defect_equation T S b τ h0 hb0 hT hS hb, defect, hfree, sub_self]
  simp

/-- A deck-equivariant source cannot vanish after a finite time unless it vanishes everywhere. -/
theorem no_nonzero_right_bounded_source (S : E →ₗ[K] E)
    (hinj : Function.Injective S) (τ : ℝ) (hτ : 0 < τ)
    (f : ℝ → E) (hf : ∀ t, f (t + τ) = S (f t))
    (R : ℝ) (hR : ∀ t, R < t → f t = 0) :
    ∀ t, f t = 0 := by
  intro t
  have hstep : ∀ n : ℕ, f (t + (n : ℝ) * τ) = 0 → f t = 0 := by
    intro n
    induction n with
    | zero =>
        simpa
    | succ n ih =>
        intro hn
        have he : t + ((n + 1 : ℕ) : ℝ) * τ = (t + (n : ℝ) * τ) + τ := by
          push_cast
          ring
        rw [he, hf] at hn
        apply ih
        apply hinj
        simpa using hn
  obtain ⟨n, hn⟩ := exists_nat_gt ((R - t) / τ)
  apply hstep n
  apply hR
  have hh := (div_lt_iff₀ hτ).mp hn
  linarith

/-- The forced Dirac sign in §10.5: b = -i J. -/
theorem dirac_forcing_range {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : V →ₗ[ℂ] V) (J : V) :
    -( (-Complex.I) • J ) ∈ LinearMap.range F ↔
      Complex.I • J ∈ LinearMap.range F := by
  rw [neg_smul, neg_neg]

end M16UniversalMonodromy

#print axioms M16UniversalMonodromy.orbit_zero
#print axioms M16UniversalMonodromy.translated_orbit_difference
#print axioms M16UniversalMonodromy.deck_iff_defect_equation
#print axioms M16UniversalMonodromy.existence_iff_range
#print axioms M16UniversalMonodromy.solution_coset
#print axioms M16UniversalMonodromy.free_halfperiod_obstruction
#print axioms M16UniversalMonodromy.no_nonzero_right_bounded_source
#print axioms M16UniversalMonodromy.dirac_forcing_range
