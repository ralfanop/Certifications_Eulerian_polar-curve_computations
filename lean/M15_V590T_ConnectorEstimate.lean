import M15_V590T_MovingFamily

noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory intervalIntegral
open scoped Interval
namespace M15.Normalized.ComplexGeometry
open M15.CentralODE M15.Threshold

theorem moving_coeff_bounds {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n)
    (c : ℂ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ R M C : ℝ, 0 < R ∧ 0 < M ∧ 0 < C ∧ ∀ x ≥ R, ∀ v : ℝ, |v| ≤ B →
      ‖I*Jplus k n (shifted v x)/((scaledGenerator k hk.le n).distance x:ℂ)‖ ≤ M ∧
      ‖I*Jplus k n (shifted v x)*P k n c (shifted v x)/ (1/((scaledGenerator k hk.le n).distance x:ℂ))‖
        ≤ C/(scaledGenerator k hk.le n).distance x^2 := by
  let g := scaledGenerator k hk.le n
  let M := ‖2*(n:ℂ)*(k:ℂ)‖+1
  let C := ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖+1
  have h₁ := (joint_J_scaled hk hn hB).norm.eventually_lt_const (by dsimp [M]; linarith : ‖2*(n:ℂ)*(k:ℂ)‖ < M)
  have h₂ := (joint_scaled_weight hk hn hB c).norm.eventually_lt_const (by dsimp [C]; linarith : ‖inverseFourth k n c*(2*(n:ℂ)*(k:ℂ))‖ < C)
  obtain ⟨R,hR⟩ := tail_eventually_uniform (h₁.and h₂)
  refine ⟨max R 1,M,C,zero_lt_one.trans_le (le_max_right _ _),by dsimp [M]; positivity,by dsimp [C]; positivity,
    fun x hx v hv => ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans hx)
  have hd : 0 < g.distance x := hx0.trans_le (g.distance_ge hx0.le)
  have h := hR x ((le_max_left _ _).trans hx) v hv
  have hJ := h.1.le
  have hP := h.2.le
  change ‖Jplus k n (shifted v x)/((g.distance x:ℂ)*phase k n v)‖ ≤ M at hJ
  change ‖((g.distance x:ℂ)^3*(phase k n v)^3)*(P k n c (shifted v x)*Jplus k n (shifted v x))‖ ≤ C at hP
  rw [norm_div,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg hd.le] at hJ
  rw [norm_mul,norm_mul,norm_pow,norm_pow,phase_norm,one_pow,mul_one,Complex.norm_real,Real.norm_of_nonneg hd.le,norm_mul] at hP
  constructor
  · rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact hJ
  · rw [norm_div,norm_mul,norm_mul,Complex.norm_I,one_mul,norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd.le]
    apply (div_le_iff₀ (by positivity)).mpr
    have hh : ‖Jplus k n (shifted v x)‖*‖P k n c (shifted v x)‖ ≤ C/g.distance x^3 := by
      apply (le_div_iff₀ (by positivity)).mpr
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hP
    change ‖Jplus k n (shifted v x)‖*‖P k n c (shifted v x)‖ ≤ (C/g.distance x^2)*(1/g.distance x)
    convert hh using 1
    field_simp
    <;> ring <;> simp

namespace MovingFamily
variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ} {j : ℤ}
variable (m : MovingFamily g c j)

theorem connector_uniform_small :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x ≥ R,
      ∀ v ∈ [[(0:ℝ),turnShift k n j]], ‖(m.S x v-1,m.U x v)‖ ≤ C/g.generator.distance x^2 := by
  let y := turnShift k n j
  obtain ⟨R,M,C,hR,hM,hC,hcoeff⟩ := moving_coeff_bounds g.hk g.hn c (B:=|y|) (abs_nonneg y)
  obtain ⟨R',E,hR',hE,hseed⟩ := moving_ray_seed_bound g.hk g.hn c (T:=|y|) (abs_nonneg y)
  let K := |y| *M
  let L := max E (|y| *C)+1
  let H := max (max (max R R') (m.cutoff+1)) (L+1)
  have hL : 0 < L := by dsimp [L]; linarith [le_max_left E (|y| *C)]
  refine ⟨H,2*L*Real.exp (2*K+1),hR.trans_le ((le_max_left R R').trans ((le_max_left _ _).trans (le_max_left _ _))),by positivity,
    fun x hx v hv => ?_⟩
  have hxR : R ≤ x := (le_max_left R R').trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hxR' : R' ≤ x := (le_max_right R R').trans ((le_max_left _ _).trans ((le_max_left _ _).trans hx))
  have hcut : m.cutoff < x := by linarith [((le_max_right (max R R') (m.cutoff+1)).trans ((le_max_left _ _).trans hx))]
  have hxL : L+1 ≤ x := (le_max_right _ _).trans hx
  have hp : 0 < g.generator.distance x := g.movingD_pos (m.pos_of_cutoff hcut)
  let δ := L/g.generator.distance x^2
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hge := g.generator.distance_ge (m.pos_of_cutoff hcut).le
    nlinarith [sq_nonneg (g.generator.distance x-1)]
  have hseed' := hseed x hxR' y le_rfl (m.ray hcut) (m.ray_R_lt hcut).le
  have hinit : ‖(m.S x y-1,m.U x y)‖ ≤ δ := by
    rw [m.ray_seed_exact hcut]
    exact hseed'.trans (div_le_div_of_nonneg_right (by dsimp [L]; linarith [le_max_left E (|y| *C)]) (by positivity))
  let A := fun v => g.movingR x*m.J x v
  let D := fun v => m.J x v*m.V x v/g.movingR x
  have hi (v : ℝ) (hv : v ∈ [[(0:ℝ),y]]) : |v| < m.T :=
    (abs_le_of_uIcc_zero hv).trans_lt m.inside
  have ha (v : ℝ) (hv : v ∈ [[(0:ℝ),y]]) : |y| *‖A v‖ ≤ K := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg y)
    have h := (hcoeff x hxR v (abs_le_of_uIcc_zero hv)).1
    simpa [A,LogGeometry.movingR,J,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using h
  have hb (v : ℝ) (hv : v ∈ [[(0:ℝ),y]]) : |y| *‖D v‖ ≤ δ := by
    have h := (hcoeff x hxR v (abs_le_of_uIcc_zero hv)).2
    have h' : ‖D v‖ ≤ C/g.generator.distance x^2 := h
    calc
      _ ≤ |y| *(C/g.generator.distance x^2) := mul_le_mul_of_nonneg_left h' (abs_nonneg y)
      _ = (|y| *C)/g.generator.distance x^2 := by ring
      _ ≤ δ := div_le_div_of_nonneg_right (by dsimp [L]; linarith [le_max_right E (|y| *C)]) (by positivity)
  have h := reverse_connector_bound (m.S x) (m.U x) A D y δ K hδ hδ1 (by dsimp [K]; positivity)
      (fun v hv => m.S_deriv hcut (hi v hv)) (fun v hv => m.U_deriv hcut (hi v hv))
      ha hb hinit v hv
  convert h using 1
  dsimp [δ]
  ring

theorem S_uniform_tendsto :
    ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, 0 ≤ ε x ∧ ContinuousOn (m.S x) [[(0:ℝ),turnShift k n j]] ∧
      ∀ v ∈ [[(0:ℝ),turnShift k n j]], ‖m.S x v-1‖ ≤ ε x := by
  obtain ⟨R,C,hR,hC,h⟩ := m.connector_uniform_small
  let ε := fun x => C/g.generator.distance x^2
  refine ⟨ε,?_,?_⟩
  · have hh := ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (real_distance_atTop g.hk n)).pow 2
    have h' := hh.const_mul C
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at h'
    exact h'.congr (fun x => by dsimp [ε,Function.comp_def,LogGeometry.generator]; ring)
  · filter_upwards [eventually_ge_atTop R,eventually_gt_atTop m.cutoff] with x hx hc
    refine ⟨by dsimp [ε]; positivity,fun v hv => (m.S_deriv hc ((abs_le_of_uIcc_zero hv).trans_lt m.inside)).continuousAt.continuousWithinAt,?_⟩
    intro v hv
    exact (le_max_left _ _).trans (h x hx v hv)

theorem S_at_zero_limit : Tendsto (fun x => m.S x 0) atTop (𝓝 1) := by
  obtain ⟨ε,hε,h⟩ := m.S_uniform_tendsto
  have hn : Tendsto (fun x => ‖m.S x 0-1‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hε
    filter_upwards [h] with x hx
    exact hx.2.2 0 (left_mem_uIcc)
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have hh := hz.add_const 1
  simpa only [sub_add_cancel,zero_add] using hh

end MovingFamily
end M15.Normalized.ComplexGeometry
