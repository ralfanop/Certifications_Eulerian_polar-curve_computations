import M15_V590J_ShiftAsymptotics

/-! Direct fixed-ray mass estimates using the exact geometric functions.
No limit formula for the full scalar ratios is used. -/
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
namespace M15.Normalized.ComplexGeometry

theorem fixed_ray_distance_le_f_sq {k : ℝ} (hk : 0 < k) (n : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    (scaledGenerator k hk.le n).distance t ≤ (M15.Normalized.f k n t)^2 := by
  let g := scaledGenerator k hk.le n
  have hf := M15.Normalized.f_ge_self (k:=k) (show 0 ≤ t by linarith) n
  have h := g.distance_le (show 0 ≤ t by linarith)
  change g.distance t ≤ t+M15.Normalized.h k n t-1 at h
  unfold M15.Normalized.h at h
  nlinarith [mul_nonneg (show 0 ≤ t-2 by linarith) (show 0 ≤ t by linarith),
    pow_le_pow_left₀ (show 0 ≤ t by linarith) hf 2]

theorem fixed_ray_J_upper {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ≥ R, ‖Jplus k n (shifted y t)‖ ≤
      2*(scaledGenerator k hk.le n).D t := by
  have h := (Jplus_shift_ratio hk hn y).norm
  have he : ‖Complex.exp ((2*(n:ℂ)*(k:ℂ))*(y:ℂ)*I)‖=1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [he] at h
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h.eventually_lt_const (by norm_num : (1:ℝ)<2))
  obtain ⟨T,hT,hreg⟩ := strip_regular_right_estimates hk hn |y|
  refine ⟨max R T,hT.trans_le (le_max_right _ _),fun t ht => ?_⟩
  have hxT := (le_max_right R T).trans ht
  have houter : (t:ℂ) ∈ outer k n := lt_of_lt_of_le (by norm_num)
    (hreg t (by simpa using hxT) (by simp)).2.1
  have hh := hR t ((le_max_left R T).trans ht)
  rw [norm_div,Jplus_real k hk.le n (hT.trans_le hxT) houter,
    Complex.norm_real,Real.norm_of_nonneg ((scaledGenerator k hk.le n).D_pos t).le] at hh
  exact ((div_lt_iff₀ ((scaledGenerator k hk.le n).D_pos t)).mp hh).le


theorem fixed_ray_F_lower {k : ℝ} (hk : 0 < k) (n : ℕ) (y : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ≥ R,
      M15.Normalized.f k n t/2 ≤ ‖F k n (shifted y t)‖ := by
  have h := (shifted_F_ratio hk n y).norm
  have he : ‖Complex.exp ((k:ℂ)*(y:ℂ)*I)^n‖=1 := by
    rw [norm_pow,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  rw [he] at h
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    (tendsto_const_nhds.eventually_lt h (by norm_num : (1/2:ℝ)<1))
  refine ⟨max R 1,zero_lt_one.trans_le (le_max_right _ _),fun t ht => ?_⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_right R 1).trans ht)
  have hf : F k n (t:ℂ)=(M15.Normalized.f k n t:ℂ) := by
    unfold F M15.Normalized.f M15.Normalized.A
    push_cast
    rw [← Complex.ofReal_mul,sinhc_real]
  have hh := hR t ((le_max_left R 1).trans ht)
  rw [norm_div,hf,Complex.norm_real,Real.norm_of_nonneg (M15.Normalized.f_pos (k:=k) ht0 n).le] at hh
  have h := (lt_div_iff₀ (M15.Normalized.f_pos (k:=k) ht0 n)).mp hh
  linarith

theorem fixed_ray_P_decay {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ t ≥ R,
      ‖P k n c (shifted y t)‖ ≤ C/(scaledGenerator k hk.le n).distance t^4 := by
  obtain ⟨R,C,hR,hC,hb⟩ := strip_potential_decay_param hk hn |y| c
  obtain ⟨T,hT,hF⟩ := fixed_ray_F_lower hk n y
  let g := scaledGenerator k hk.le n
  refine ⟨max (max R T) 2,256*(C+1),by positivity,by positivity,fun t ht => ?_⟩
  have hxR := (le_max_left R T).trans ((le_max_left _ _).trans ht)
  have hxT := (le_max_right R T).trans ((le_max_left _ _).trans ht)
  have ht2 := (le_max_right (max R T) 2).trans ht
  have ht0 : 0 < t := by linarith
  have hD : 0 < g.distance t := ht0.trans_le (g.distance_ge ht0.le)
  have hbase := (hb (shifted y t) (by simpa [shifted_re] using hxR) (by simp [shifted_im])).1
  have hFpos : 0 < ‖F k n (shifted y t)‖ := (show 0 < M15.Normalized.f k n t/2 by
    exact div_pos (M15.Normalized.f_pos ht0 n) two_pos).trans_le (hF t hxT)
  have hs : M15.Normalized.f k n t ≤ 2*‖F k n (shifted y t)‖ := by linarith [hF t hxT]
  have hd : g.distance t ≤ 4*‖F k n (shifted y t)‖^2 := by
    have hh := pow_le_pow_left₀ (M15.Normalized.f_nonneg (k:=k) ht0.le n) hs 2
    have h := fixed_ray_distance_le_f_sq hk n ht2
    nlinarith
  have hh : g.distance t^4 ≤ 256*‖F k n (shifted y t)‖^8 := by
    have h := pow_le_pow_left₀ hD.le hd 4
    convert h using 1
    ring
  apply hbase.trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    C*g.distance t^4 ≤ C*(256*‖F k n (shifted y t)‖^8) := mul_le_mul_of_nonneg_left hh hC
    _ ≤ _ := by nlinarith [pow_nonneg (norm_nonneg (F k n (shifted y t))) 8]

theorem fixed_ray_weight_decay {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) (y : ℝ) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ t ≥ R,
      ‖P k n c (shifted y t)*Jplus k n (shifted y t)‖ ≤
      C*(scaledGenerator k hk.le n).D t/(scaledGenerator k hk.le n).distance t^4 := by
  obtain ⟨R,C,hR,hC,hb⟩ := fixed_ray_P_decay hk hn c y
  obtain ⟨T,hT,hj⟩ := fixed_ray_J_upper hk hn y
  refine ⟨max R T,2*C,hR.trans_le (le_max_left _ _),by positivity,fun t ht => ?_⟩
  rw [norm_mul]
  exact (mul_le_mul (hb t ((le_max_left R T).trans ht)) (hj t ((le_max_right R T).trans ht))
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Exact power-tail integral of the real proper-distance derivative,
at every positive radial endpoint. -/
theorem fixed_distance_density_integral {k : ℝ} (hk : 0 < k) (n : ℕ) {x : ℝ}
    (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    IntegrableOn (fun t => (scaledGenerator k hk.le n).D t/(scaledGenerator k hk.le n).distance t^(N+1)) (Ioi x) ∧
    (∫ t in Ioi x, (scaledGenerator k hk.le n).D t/(scaledGenerator k hk.le n).distance t^(N+1)) =
      1/((N:ℝ)*(scaledGenerator k hk.le n).distance x^N) := by
  let g := scaledGenerator k hk.le n
  let F := fun t => -1/((N:ℝ)*g.distance t^N)
  have hN0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd (t : ℝ) (ht : x ≤ t) : 0 < g.distance t :=
    (hx.trans_le ht).trans_le (g.distance_ge (hx.trans_le ht).le)
  have hder (t : ℝ) (ht : t ∈ Ici x) : HasDerivAt F (g.D t/g.distance t^(N+1)) t := by
    have hh := (hasDerivAt_const t (-1:ℝ)).div (((g.distance_deriv t).pow N).const_mul (N:ℝ))
      (mul_ne_zero hN0 (pow_ne_zero _ (hd t ht).ne'))
    apply hh.congr_deriv
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp only [Nat.succ_sub_one]
    simp only [pow_succ]
    field_simp [(hd t ht).ne',hN0]
    <;> ring
  have hdist : Tendsto g.distance atTop atTop := by
    apply tendsto_atTop_mono' _ (f₁:=fun t : ℝ => t) _ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact g.distance_ge ht
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp hdist
    have h' := (h.pow N).const_mul (-1/(N:ℝ))
    simp only [zero_pow hN.ne',mul_zero] at h'
    apply h'.congr
    intro t
    change (-1/(N:ℝ))*(g.distance t)⁻¹^N=F t
    unfold F
    rw [inv_pow]
    ring
  have hp (t : ℝ) (ht : t ∈ Ioi x) : 0 ≤ g.D t/g.distance t^(N+1) :=
    div_nonneg (g.D_pos t).le (pow_nonneg (hd t ht.le).le _)
  have hi := integrableOn_Ioi_deriv_of_nonneg' hder hp hlim
  have he := integral_Ioi_of_hasDerivAt_of_nonneg' hder hp hlim
  refine ⟨hi,?_⟩
  change (∫ t in Ioi x, g.D t/g.distance t^(N+1)) = _
  rw [he]
  unfold F
  ring

end M15.Normalized.ComplexGeometry
