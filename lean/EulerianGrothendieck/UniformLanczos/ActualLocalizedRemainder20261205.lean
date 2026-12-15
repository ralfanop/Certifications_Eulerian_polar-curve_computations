import UniformLanczos.ActualLocalizedAffine20261205

noncomputable section
open Complex Finset Set
open UniformLanczos.Rate514
open UniformLanczos.ResolventPolynomialProducts20261129
open UniformLanczos.ResolventChainLocalization20261129
namespace UniformLanczos.ActualLocalizedRemainder20261205

def W (i : ℤ) : ℝ := 1+|(i:ℝ)|

theorem W_ge_one (i : ℤ) : 1 ≤ W i := by
  unfold W
  linarith [abs_nonneg (i:ℝ)]

theorem W_transport (i m : ℤ) : W m ≤ W i*(1+d i m) := by
  have h := abs_add_le (i:ℝ) ((m:ℝ)-(i:ℝ))
  rw [show (i:ℝ)+((m:ℝ)-(i:ℝ)) = (m:ℝ) by ring, abs_sub_comm (m:ℝ) (i:ℝ)] at h
  unfold W d
  nlinarith [mul_nonneg (abs_nonneg (i:ℝ)) (abs_nonneg ((i:ℝ)-(m:ℝ)))]

theorem W_left (m : ℤ) : W (m-1) ≤ 2*W m := by
  have h := abs_add_le (m:ℝ) (-(1:ℝ))
  simp only [← sub_eq_add_neg, abs_neg, abs_one] at h
  unfold W
  push_cast
  linarith [h, abs_nonneg (m:ℝ)]

theorem W_right (m : ℤ) : W (m+1) ≤ 2*W m := by
  have h := abs_add_le (m:ℝ) (1:ℝ)
  rw [abs_one] at h
  unfold W
  push_cast
  linarith [h, abs_nonneg (m:ℝ)]

def localAction (K : ℤ → ℤ → ℂ) (u : ℤ → ℝ) (x : ℤ → ℂ) (i : ℤ) : ℂ :=
  ∑' m : ℤ, K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))

def rowFactor (A c : ℝ) (p q : ℕ) : ℝ :=
  2*A*2^(p+q)*C c (p+q)*Z2

theorem rowFactor_nonneg {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) (p q : ℕ) :
    0 ≤ rowFactor A c p q := by
  unfold rowFactor C
  have hZ := Z2_nonneg
  positivity

/-- Weighted insertion of the two actual nearest-neighbor bonds.
Absolute lattice positions, not only relative distances, are allowed. -/
theorem weighted_action_term_bound (K : ℤ → ℤ → ℂ) (u : ℤ → ℝ) (x : ℤ → ℂ)
    (A c B D : ℝ) (p q : ℕ) (hA : 0 ≤ A) (hc : 0 < c)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hK : ∀ i m, ‖K i m‖ ≤ A*Real.exp (-c*d i m))
    (hu : ∀ m, |u m| ≤ B*W m^q)
    (hx : ∀ m, ‖x m‖ ≤ D*W m^p) (i m : ℤ) :
    ‖K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))‖ ≤
      (2*A*B*D*2^(p+q)*W i^(p+q)*C c (p+q))*((1+d i m)^2)⁻¹ := by
  let Q : ℝ := 2*A*B*D*2^(p+q)*W i^(p+q)*C c (p+q)
  have hW (m : ℤ) : 0 ≤ W m := (zero_le_one.trans (W_ge_one m))
  have hWi : 0 ≤ W i := hW i
  have hQ : 0 ≤ Q := by dsimp [Q]; unfold C; positivity
  have hb (m : ℤ) : ‖K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))‖ ≤
      Q*((1+d i m)^2)⁻¹ := by
    have hWm : 0 ≤ W m := hW m
    have hdm : 0 ≤ d i m := d_nonneg i m
    have hu0 : ‖(u m:ℂ)‖ ≤ B*(2*W m)^q := by
      have he : W m ≤ 2*W m := by linarith [hW m]
      have h := (hu m).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW m) he q) hB)
      simpa using h
    have hu1 : ‖(u (m+1):ℂ)‖ ≤ B*(2*W m)^q := by
      have h := (hu (m+1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW (m+1)) (W_right m) q) hB)
      simpa using h
    have hx0 : ‖x (m-1)‖ ≤ D*(2*W m)^p :=
      (hx (m-1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW (m-1)) (W_left m) p) hD)
    have hx1 : ‖x (m+1)‖ ≤ D*(2*W m)^p :=
      (hx (m+1)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hW (m+1)) (W_right m) p) hD)
    have hpair : ‖(u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1)‖ ≤
        2*B*D*(2*W m)^(p+q) := by
      calc
        _ ≤ ‖(u m:ℂ)*x (m-1)‖+‖(u (m+1):ℂ)*x (m+1)‖ := norm_add_le _ _
        _ ≤ (B*(2*W m)^q)*(D*(2*W m)^p)+(B*(2*W m)^q)*(D*(2*W m)^p) := by
          simp only [norm_mul]
          exact add_le_add (mul_le_mul hu0 hx0 (norm_nonneg _) (by positivity))
            (mul_le_mul hu1 hx1 (norm_nonneg _) (by positivity))
        _ = _ := by rw [pow_add]; ring
    have hpow : (2*W m)^(p+q) ≤
        2^(p+q)*W i^(p+q)*(1+d i m)^(p+q) := by
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (by linarith [W_transport i m]) _
    have hpref : 0 ≤ 2*A*B*D*2^(p+q)*W i^(p+q) := by positivity
    rw [norm_mul]
    calc
      _ ≤ (A*Real.exp (-c*d i m))*(2*B*D*(2*W m)^(p+q)) :=
        mul_le_mul (hK i m) hpair (norm_nonneg _) (by positivity)
      _ ≤ (A*Real.exp (-c*d i m))*
          (2*B*D*(2^(p+q)*W i^(p+q)*(1+d i m)^(p+q))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = (2*A*B*D*2^(p+q)*W i^(p+q))*
          ((1+d i m)^(p+q)*Real.exp (-c*d i m)) := by ring
      _ ≤ (2*A*B*D*2^(p+q)*W i^(p+q))*
          (C c (p+q)*((1+d i m)^2)⁻¹) :=
        mul_le_mul_of_nonneg_left (weighted_exp_bound c _ hc (d_nonneg i m) (p+q)) hpref
      _ = _ := by dsimp [Q]; ring
  exact hb m

theorem weighted_action_bound (K : ℤ → ℤ → ℂ) (u : ℤ → ℝ) (x : ℤ → ℂ)
    (A c B D : ℝ) (p q : ℕ) (hA : 0 ≤ A) (hc : 0 < c)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hK : ∀ i m, ‖K i m‖ ≤ A*Real.exp (-c*d i m))
    (hu : ∀ m, |u m| ≤ B*W m^q)
    (hx : ∀ m, ‖x m‖ ≤ D*W m^p) (i : ℤ) :
    ‖localAction K u x i‖ ≤ rowFactor A c p q*B*D*W i^(p+q) := by
  let Q : ℝ := 2*A*B*D*2^(p+q)*W i^(p+q)*C c (p+q)
  have hb (m : ℤ) : ‖K i m*((u m:ℂ)*x (m-1)+(u (m+1):ℂ)*x (m+1))‖ ≤
      Q*((1+d i m)^2)⁻¹ :=
    weighted_action_term_bound K u x A c B D p q hA hc hB hD hK hu hx i m
  have hg : Summable (fun m : ℤ => Q*((1+d i m)^2)⁻¹) :=
    (shifted_envelope_summable i).mul_left Q
  have hs : HasSum (fun m : ℤ => Q*((1+d i m)^2)⁻¹) (Q*Z2) := by
    have hh := hg.hasSum
    rw [tsum_mul_left, shifted_envelope_sum] at hh
    exact hh
  unfold localAction
  calc
    _ ≤ Q*Z2 := tsum_of_norm_bounded hs hb
    _ = _ := by dsimp [Q,rowFactor]; ring

/-- Iterate the exact error equation in a polynomially weighted
space. Uniform constants are obtained on the entire parameter family.
The assumptions are a uniform defect bound for the finite Taylor jet,
the exact resolvent equation, and a zeroth-order bound; they do not
include the desired all-order remainder. -/
theorem localized_error_iteration {ι : Type*} (h : ι → ℝ)
    (K : ι → ℤ → ℤ → ℂ) (u : ι → ℤ → ℝ)
    (E e : ι → ℤ → ℂ) (A c B D0 D1 : ℝ) (N p q : ℕ)
    (hA : 0 ≤ A) (hc : 0 < c) (hB : 0 ≤ B)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1)
    (hh : ∀ s, h s ∈ Icc (0:ℝ) 1)
    (hK : ∀ s i m, ‖K s i m‖ ≤ A*Real.exp (-c*d i m))
    (hu : ∀ s m, |u s m| ≤ (h s*B)*W m^q)
    (hE : ∀ s i, ‖E s i‖ ≤ D0*W i^p)
    (he : ∀ s i, ‖e s i‖ ≤ D1*(h s)^N*W i^p)
    (hEq : ∀ s i, E s i = e s i+localAction (K s) (u s) (E s) i) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s, ‖E s 0‖ ≤ L*(h s)^N := by
  have hW (i : ℤ) : 0 ≤ W i := zero_le_one.trans (W_ge_one i)
  have hind (n : ℕ) : n ≤ N → ∃ L : ℝ, 0 ≤ L ∧ ∀ s i,
      ‖E s i‖ ≤ L*(h s)^n*W i^(p+n*q) := by
    induction n with
    | zero =>
      intro hn
      exact ⟨D0,hD0,by simpa using hE⟩
    | succ n ih =>
      intro hn
      obtain ⟨L,hL,hLbound⟩ := ih (by omega)
      let R := rowFactor A c (p+n*q) q
      have hR : 0 ≤ R := rowFactor_nonneg hA hc _ _
      refine ⟨D1+R*B*L,by positivity,?_⟩
      intro s i
      have hs0 := (hh s).1
      have hs1 := (hh s).2
      have hp : p ≤ p+(n+1)*q := by omega
      have he' : ‖e s i‖ ≤ D1*(h s)^(n+1)*W i^(p+(n+1)*q) := by
        refine (he s i).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hs0 hs1 hn) hD1)
          (pow_le_pow_right₀ (W_ge_one i) hp) (pow_nonneg (hW i) _) (by positivity)
      have hstep := weighted_action_bound (K s) (u s) (E s)
        A c (h s*B) (L*(h s)^n) (p+n*q) q hA hc
        (by positivity) (by positivity) (hK s) (hu s) (hLbound s) i
      have hpower : p+n*q+q = p+(n+1)*q := by ring
      rw [hEq s i]
      calc
        _ ≤ ‖e s i‖+‖localAction (K s) (u s) (E s) i‖ := norm_add_le _ _
        _ ≤ D1*(h s)^(n+1)*W i^(p+(n+1)*q)+
            R*(h s*B)*(L*(h s)^n)*W i^(p+n*q+q) :=
          add_le_add he' hstep
        _ = _ := by rw [hpower,pow_succ]; ring
  obtain ⟨L,hL,hbound⟩ := hind N le_rfl
  exact ⟨L,hL,fun s => by simpa [W] using hbound s 0⟩

end UniformLanczos.ActualLocalizedRemainder20261205
#print axioms UniformLanczos.ActualLocalizedRemainder20261205.W_transport
#print axioms UniformLanczos.ActualLocalizedRemainder20261205.W_left
#print axioms UniformLanczos.ActualLocalizedRemainder20261205.W_right
#print axioms UniformLanczos.ActualLocalizedRemainder20261205.weighted_action_bound
#print axioms UniformLanczos.ActualLocalizedRemainder20261205.localized_error_iteration

#print axioms UniformLanczos.ActualLocalizedRemainder20261205.weighted_action_term_bound
