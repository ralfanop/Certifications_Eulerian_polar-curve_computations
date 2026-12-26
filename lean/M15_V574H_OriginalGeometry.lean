import M15_V574H_ComplexJacobian

/-! Exact transfer to the original, unnormalized hierarchy in addition to
the normalized convolution hierarchy. Both geometric ends are reflected. -/
noncomputable section
open Set Filter Topology Complex
namespace M15.Normalized.ComplexGeometry
def scaledGenerator (k : ℝ) (hk : 0 ≤ k) (n : ℕ) : Generator where
  h := h k n
  hp := hp k n
  hpp := hpp k n
  h_deriv := h_deriv _ _
  hp_deriv := hp_deriv _ _
  h_cont := h_cont _ _
  hp_cont := hp_cont _ _
  hpp_cont := hpp_cont _ _
  h_ge_one := h_ge_one _ _
  h_zero := h_zero _ _
  hp_zero := hp_zero _ _
  h_even := h_even _ _
  hp_odd := hp_odd _ _
  hpp_even := hpp_even _ _
  hpp_ge_one := hpp_ge_one hk n
  hp_pos := fun hu => hp_pos hk hu n
  abs_le_h := abs_le_h _ _
  curvature_lower := curvature_lower hk n
  relative_bound := hpp_relative_bound hk n

theorem scaledV_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (u : ℝ) :
    V k n u = ((scaledGenerator k hk n).v ((scaledGenerator k hk n).distance u):ℂ) := by
  let g := scaledGenerator k hk n
  rw [g.v_geometry, g.U_distance]
  have hd : g.D u ^ 4 = (1+hp k n u^2)^2 := by
    rw [show g.D u^4 = (g.D u^2)^2 by ring, g.D_sq]
    rfl
  change V k n u = ((hpp k n u / (h k n u * g.D u^4) : ℝ):ℂ)
  rw [hd]
  simp [V,H_real,H2_real,S_real]

theorem scaledK_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (u : ℝ) :
    K k n u = ((scaledGenerator k hk n).kappa ((scaledGenerator k hk n).distance u):ℂ) := by
  let g := scaledGenerator k hk n
  rw [g.kappa_geometry, g.U_distance, g.D_sq]
  change K k n u = ((1 / (h k n u^2*(1+hp k n u^2)) : ℝ):ℂ)
  simp [K,H_real,S_real]

theorem scaledW_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (u : ℝ) :
    W k n u = ((scaledGenerator k hk n).W ((scaledGenerator k hk n).distance u):ℂ) := by
  rw [W,scaledV_real k hk n u,scaledK_real k hk n u]
  simp [Generator.W]

theorem scaledP_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (c u : ℝ) :
    P k n c u = ((scaledGenerator k hk n).potential c ((scaledGenerator k hk n).distance u):ℂ) := by
  rw [P,scaledV_real k hk n u,scaledW_real k hk n u]
  simp [Generator.potential]


theorem original_profile (n : ℕ) (u : ℝ) (hu : u ≠ 0) :
    H (1/2:ℝ) n u = ((1 + u^2/2*(2*Real.sinh (u/2)/u)^(2*n) : ℝ):ℂ) := by
  rw [H_real]
  apply congrArg Complex.ofReal
  unfold h f A
  rw [B_formula _ _ (mul_ne_zero (by norm_num) hu)]
  have he : Real.sinh (1/2*u)/(1/2*u) = 2*Real.sinh (u/2)/u := by
    rw [show (1:ℝ)/2*u=u/2 by ring]
    field_simp [hu]
    ring
  rw [he, mul_pow, ← pow_mul]
  rw [Nat.mul_comm n 2]
  ring

theorem scaledJ_real (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (u : ℝ) :
    J k n u = ((scaledGenerator k hk n).D u : ℂ) := J_real k n u

theorem scaledP_at_inverse (k : ℝ) (hk : 0 ≤ k) (n : ℕ) (c x : ℝ) :
    P k n c ((scaledGenerator k hk n).U x) = ((scaledGenerator k hk n).potential c x : ℂ) := by
  rw [scaledP_real k hk, (scaledGenerator k hk n).distance_U]

theorem sinhc_even (z : ℂ) : sinhc (-z) = sinhc z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sinhc_formula (neg_ne_zero.mpr hz),sinhc_formula hz,Complex.sinh_neg,neg_div_neg_eq]

theorem H_even (k : ℝ) (n : ℕ) (z : ℂ) : H k n (-z) = H k n z := by
  simp [H,mul_neg,sinhc_even]

theorem H1_odd (k : ℝ) (n : ℕ) (z : ℂ) : H1 k n (-z) = -H1 k n z := by
  have hd := (H_entire k n (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg
  have he : (H k n) ∘ (Neg.neg : ℂ → ℂ) = H k n := funext (H_even k n)
  rw [he] at hd
  have hh := hd.unique (H_entire k n z).hasDerivAt
  change H1 k n (-z) * -1 = H1 k n z at hh
  linear_combination -hh

theorem H2_even (k : ℝ) (n : ℕ) (z : ℂ) : H2 k n (-z) = H2 k n z := by
  have hd := (H1_entire k n (-z)).hasDerivAt.comp z (hasDerivAt_id z).neg
  have he : (H1 k n) ∘ (Neg.neg : ℂ → ℂ) = fun w => -H1 k n w := funext (H1_odd k n)
  rw [he] at hd
  have hh := hd.unique (H1_entire k n z).hasDerivAt.neg
  change H2 k n (-z)* -1 = -H2 k n z at hh
  linear_combination -hh

theorem S_even (k : ℝ) (n : ℕ) (z : ℂ) : S k n (-z) = S k n z := by
  simp [S,H1_odd]

theorem regular_reflection (k : ℝ) (n : ℕ) (z : ℂ) :
    -z ∈ regular k n ↔ z ∈ regular k n := by
  simp [regular,H_even,S_even]

theorem V_even (k : ℝ) (n : ℕ) (z : ℂ) : V k n (-z) = V k n z := by
  simp [V,H2_even,H_even,S_even]
theorem K_even (k : ℝ) (n : ℕ) (z : ℂ) : K k n (-z) = K k n z := by
  simp [K,H_even,S_even]
theorem P_even (k : ℝ) (n : ℕ) (c z : ℂ) : P k n c (-z) = P k n c z := by
  simp [P,W,V_even,K_even]

end M15.Normalized.ComplexGeometry
