import M15_V607M_CanonicalGlobal
import M15_V607J_GlobalJumpCoefficients

/-! A genuine obstruction to a simultaneous, unweighted, all-integer
sheet expansion: the two meromorphic projective coordinates are reciprocal.
The already certified nonzero linear winding coefficients cannot both have
bounded absolute errors over all windings at any fixed radial parameter. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set Filter Topology Complex
open scoped Topology
namespace M15.Threshold

theorem reciprocal_norm_product_le_one (a b : ℂ) :
    ‖b/a‖*‖a/b‖≤1 := by
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  rw [← norm_mul,show b/a*(a/b)=1 by field_simp [ha,hb],norm_one]

theorem winding_error_lower {f : ℤ→ℂ} (s a : ℂ) (i j : ℤ) :
    ‖(j:ℂ)*a‖≤‖s*(f j-f i)-(j:ℂ)*a‖+‖s‖*(‖f j‖+‖f i‖) := by
  calc
    _ ≤ ‖(j:ℂ)*a-s*(f j-f i)‖+‖s*(f j-f i)‖ :=
      by simpa only [sub_zero] using
        (norm_sub_le_norm_sub_add_norm_sub ((j:ℂ)*a) (s*(f j-f i)) (0:ℂ))
    _ = ‖s*(f j-f i)-(j:ℂ)*a‖+‖s‖*‖f j-f i‖ := by
      rw [norm_sub_rev ((j:ℂ)*a) (s*(f j-f i)),norm_mul]
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)) _

/-- A stronger, fixed-radius obstruction: for any finite tolerance,
a positive winding violates at least one of the two estimates. -/
theorem reciprocal_winding_errors_unbounded (f h : ℤ→ℂ)
    (s t a b : ℂ) (ha : a≠0) (hb : b≠0)
    (hrec : ∀ j, ‖f j‖*‖h j‖≤1) (i : ℤ) (E : ℝ) :
    ∃ N : ℕ, E<‖s*(f (N:ℤ)-f i)-(N:ℂ)*a‖ ∨
      E<‖t*(h (N:ℤ)-h i)-(N:ℂ)*b‖ := by
  have ha0 := norm_pos_iff.mpr ha
  have hb0 := norm_pos_iff.mpr hb
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max ((E+‖s‖*(1+‖f i‖))/‖a‖) ((E+‖t‖*(1+‖h i‖))/‖b‖))
  have h1 : E+‖s‖*(1+‖f i‖)<(N:ℝ)*‖a‖ :=
    (div_lt_iff₀ ha0).mp ((le_max_left _ _).trans_lt hN)
  have h2 : E+‖t‖*(1+‖h i‖)<(N:ℝ)*‖b‖ :=
    (div_lt_iff₀ hb0).mp ((le_max_right _ _).trans_lt hN)
  refine ⟨N,?_⟩
  by_contra! he
  have hf := winding_error_lower (f:=f) s a i (N:ℤ)
  have hh := winding_error_lower (f:=h) t b i (N:ℤ)
  simp only [Int.cast_natCast,norm_mul,Complex.norm_natCast] at hf hh
  have hf1 : 1<‖f (N:ℤ)‖ := by
    by_contra! hf0
    have hz := mul_le_mul_of_nonneg_left (add_le_add_right hf0 ‖f i‖) (norm_nonneg s)
    linarith [he.1]
  have hh1 : 1<‖h (N:ℤ)‖ := by
    by_contra! hh0
    have hz := mul_le_mul_of_nonneg_left (add_le_add_right hh0 ‖h i‖) (norm_nonneg t)
    linarith [he.2]
  have hp : 1<‖f (N:ℤ)‖*‖h (N:ℤ)‖ := by nlinarith
  exact (not_lt_of_ge (hrec (N:ℤ))) hp

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem actual_ratio_reciprocal_norm (j : ℤ) (r : ℝ) :
    ‖g.Iat c j r‖*‖g.Hat c j r‖≤1 := by
  unfold Iat Hat impedance admittance
  exact reciprocal_norm_product_le_one _ _

/-- The known fixed-sheet coefficients are incompatible with simultaneous
absolute bounds on their normalized errors over the entire deck group.
This includes the exceptional nonzero logarithmic jump at c=1/2, n>1. -/
theorem actual_all_winding_jump_errors_unbounded (hc : c≠1/2 ∨ 1<n)
    (r E : ℝ) :
    ∃ N : ℕ, E<‖(jumpScale c r*(g.Aregularizer c r)^2)*
       (g.Iat c (N:ℤ) r-g.Iat c 0 r)-(N:ℂ)*g.impedanceJumpCoefficient c‖ ∨
      E<‖(jumpScale c r*(g.Bregularizer c r)^2)*
       (g.Hat c (N:ℤ) r-g.Hat c 0 r)-(N:ℂ)*g.admittanceJumpCoefficient c‖ :=
  reciprocal_winding_errors_unbounded (fun j => g.Iat c j r) (fun j => g.Hat c j r)
    _ _ _ _ (g.impedanceJumpCoefficient_ne c hc) (g.admittanceJumpCoefficient_ne c hc)
    (fun j => g.actual_ratio_reciprocal_norm c j r) 0 E

theorem no_unweighted_all_sheet_jump_bound (hc : c≠1/2 ∨ 1<n) (r : ℝ) :
    ¬ ∃ E : ℝ, ∀ j : ℤ,
      ‖(jumpScale c r*(g.Aregularizer c r)^2)*(g.Iat c j r-g.Iat c 0 r)-
        (j:ℂ)*g.impedanceJumpCoefficient c‖≤E ∧
      ‖(jumpScale c r*(g.Bregularizer c r)^2)*(g.Hat c j r-g.Hat c 0 r)-
        (j:ℂ)*g.admittanceJumpCoefficient c‖≤E := by
  rintro ⟨E,hE⟩
  obtain ⟨N,hN⟩ := g.actual_all_winding_jump_errors_unbounded c hc r E
  have h := hE (N:ℤ)
  simp only [Int.cast_natCast] at h
  exact hN.elim (not_lt_of_ge h.1) (not_lt_of_ge h.2)

theorem no_eventual_all_sheet_jump_control (hc : c≠1/2 ∨ 1<n)
    (ε : ℝ→ℝ) :
    ¬ ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(jumpScale c r*(g.Aregularizer c r)^2)*(g.Iat c j r-g.Iat c 0 r)-
        (j:ℂ)*g.impedanceJumpCoefficient c‖≤ε r ∧
      ‖(jumpScale c r*(g.Bregularizer c r)^2)*(g.Hat c j r-g.Hat c 0 r)-
        (j:ℂ)*g.admittanceJumpCoefficient c‖≤ε r := by
  intro h
  obtain ⟨r,hr⟩ := h.exists
  exact g.no_unweighted_all_sheet_jump_bound c hc r ⟨ε r,hr⟩

end M15.Normalized.ComplexGeometry.LogGeometry
