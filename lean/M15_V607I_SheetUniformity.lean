import M15_V607I_FiniteSheetTransfer

/-! Distinguish finite-sheet uniform asymptotics from a uniform bound
on the leading normalized jump across the entire deck group. -/
noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
open scoped Topology

namespace M15.Threshold

theorem finite_sheet_limit_uniform {α E : Type*} [NormedAddCommGroup E]
    {l : Filter α} (S : Finset ℤ) (F : ℤ → α → E) (v : ℤ → E)
    (h : ∀ j ∈ S, Tendsto (F j) l (𝓝 (v j))) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ x in l, ∀ j ∈ S, ‖F j x-v j‖<ε := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj IH =>
    have h1 := ((h j (Finset.mem_insert_self _ _)).sub tendsto_const_nhds).norm.eventually
      (gt_mem_nhds (show ‖v j-v j‖<ε by simp [hε]))
    have h2 := IH (fun i hi => h i (Finset.mem_insert_of_mem hi))
    filter_upwards [h1,h2] with x hx hy i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hx
    · exact hy i hi

theorem integer_linear_limits_not_uniform {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter α} [l.NeBot] (F : ℤ→α→E) {v : E}
    (hv : v≠0) (h : ∀ j : ℤ, Tendsto (F j) l (𝓝 ((j:ℂ) • v))) :
    ¬ ∃ C : ℝ, ∀ᶠ x in l, ∀ j : ℤ, ‖F j x‖≤C := by
  rintro ⟨C,hC⟩
  have hv0 := norm_pos_iff.mpr hv
  obtain ⟨N,hN⟩ := exists_nat_gt (C/‖v‖)
  have hh := le_of_tendsto (h (N:ℤ)).norm (hC.mono fun x hx => hx (N:ℤ))
  rw [norm_smul] at hh
  have hcast : ‖((N:ℤ):ℂ)‖=(N:ℝ) := by push_cast; simp
  rw [hcast] at hh
  exact (not_lt_of_ge hh) ((div_lt_iff₀ hv0).mp hN)

end M15.Threshold

namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem cubic_jump_linear (j : ℤ) :
    cubicJump (k:=k) (n:=n) c 0 j=(j:ℂ)*cubicJump (k:=k) (n:=n) c 0 1 := by
  simp [cubicJump]; ring

theorem half_log_jump_linear (j : ℤ) :
    halfLogJump (k:=k) (n:=n) 0 j=(j:ℂ)*halfLogJump (k:=k) (n:=n) 0 1 := by
  simp [halfLogJump]; ring

include g in
theorem cubic_unit_jump_nonzero (hc : c≠1/2) :
    cubicJump (k:=k) (n:=n) c 0 1≠0 := by
  unfold cubicJump
  have hβ := (inverseFourth_ne_iff g.hk g.hn c).mpr hc
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_pos.ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hβ) (by norm_num))
    (mul_ne_zero (mul_ne_zero (by norm_num) hπ) I_ne_zero)

theorem cubic_impedance_no_all_sheet_bound (hc : c≠1/2) (ha : g.zeroA c≠0) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(g.Iat c j r-g.Iat c 0 r)/(r:ℂ)^3‖≤C := by
  apply integer_linear_limits_not_uniform (v:=cubicJump (k:=k) (n:=n) c 0 1/(g.zeroA c)^2)
  · exact div_ne_zero (g.cubic_unit_jump_nonzero c hc) (pow_ne_zero _ ha)
  · intro j
    simpa only [cubic_jump_linear c j,smul_eq_mul,mul_div_assoc] using g.cubic_impedance_jump c 0 j ha

theorem cubic_admittance_no_all_sheet_bound (hc : c≠1/2) (hb : g.zeroB c≠0) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(g.Hat c j r-g.Hat c 0 r)/(r:ℂ)^3‖≤C := by
  apply integer_linear_limits_not_uniform (v:=-cubicJump (k:=k) (n:=n) c 0 1/(g.zeroB c)^2)
  · exact div_ne_zero (neg_ne_zero.mpr (g.cubic_unit_jump_nonzero c hc)) (pow_ne_zero _ hb)
  · intro j
    simpa only [cubic_jump_linear c j,smul_eq_mul,← mul_neg, mul_div_assoc] using g.cubic_admittance_jump c 0 j hb

theorem half_impedance_no_all_sheet_bound (hn : 1<n) (ha : g.zeroA (1/2)≠0) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(Real.log (1/r):ℂ)^2*((g.Iat (1/2) j r-g.Iat (1/2) 0 r)/(r:ℂ)^3)‖≤C := by
  apply integer_linear_limits_not_uniform (v:=halfLogJump (k:=k) (n:=n) 0 1/(g.zeroA (1/2))^2)
  · exact div_ne_zero (g.halfLogJump_ne hn (i:=0) (j:=1) (by decide)) (pow_ne_zero _ ha)
  · intro j
    simpa only [half_log_jump_linear j,smul_eq_mul,mul_div_assoc] using g.half_log_impedance_jump 0 j ha

theorem half_admittance_no_all_sheet_bound (hn : 1<n) (hb : g.zeroB (1/2)≠0) :
    ¬ ∃ C : ℝ, ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j : ℤ,
      ‖(Real.log (1/r):ℂ)^2*((g.Hat (1/2) j r-g.Hat (1/2) 0 r)/(r:ℂ)^3)‖≤C := by
  apply integer_linear_limits_not_uniform (v:=-halfLogJump (k:=k) (n:=n) 0 1/(g.zeroB (1/2))^2)
  · exact div_ne_zero (neg_ne_zero.mpr (g.halfLogJump_ne hn (i:=0) (j:=1) (by decide))) (pow_ne_zero _ hb)
  · intro j
    simpa only [half_log_jump_linear j,smul_eq_mul,← mul_neg,mul_div_assoc] using g.half_log_admittance_jump 0 j hb

theorem cubic_impedance_finite_sheet_limit (ha : g.zeroA c≠0) (S : Finset ℤ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j∈S,
      ‖(g.Iat c j r-g.Iat c 0 r)/(r:ℂ)^3-cubicJump (k:=k) (n:=n) c 0 j/(g.zeroA c)^2‖<ε :=
  finite_sheet_limit_uniform S _ _ (fun j _ => g.cubic_impedance_jump c 0 j ha) hε

theorem half_impedance_finite_sheet_limit (ha : g.zeroA (1/2)≠0) (S : Finset ℤ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ j∈S,
      ‖(Real.log (1/r):ℂ)^2*((g.Iat (1/2) j r-g.Iat (1/2) 0 r)/(r:ℂ)^3)-
        halfLogJump (k:=k) (n:=n) 0 j/(g.zeroA (1/2))^2‖<ε :=
  finite_sheet_limit_uniform S _ _ (fun j _ => g.half_log_impedance_jump 0 j ha) hε

end M15.Normalized.ComplexGeometry.LogGeometry
