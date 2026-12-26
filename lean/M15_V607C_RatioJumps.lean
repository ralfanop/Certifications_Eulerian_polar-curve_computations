import M15_V607C_SheetCenters
import M15_V607B_HalfLog
import M15_V590Q_OperatorRadial

noncomputable section
set_option maxHeartbeats 1200000
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric M15.Threshold
open scoped Topology
namespace M15.Normalized.ComplexGeometry.LogGeometry
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def Aat (j : ℤ) (r : ℝ) := g.centerA c (deck j (thresholdChart r))
def Bat (j : ℤ) (r : ℝ) := g.centerB c (deck j (thresholdChart r))
def Iat (j : ℤ) (r : ℝ) := g.impedance c (deck j (thresholdChart r))
def Hat (j : ℤ) (r : ℝ) := g.admittance c (deck j (thresholdChart r))
def Dat (i j : ℤ) (r : ℝ) := g.deckCross c (j-i) (deck i (thresholdChart r))

theorem Aat_sub_small (i j : ℤ) :
    Tendsto (fun r : ℝ => (g.Aat c j r-g.Aat c i r)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := g.sheet_center_pair_bound c i j
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun r : ℝ => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [h,self_mem_nhdsWithin] with r hr hp
  have hr' : 0 < r := hp
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr'.le]
  apply (div_le_iff₀ hr').mpr
  simpa only [Aat,pow_two,mul_assoc] using (norm_prod_le_iff.mp hr).1

theorem Bat_sub_small (i j : ℤ) :
    Tendsto (fun r : ℝ => (g.Bat c j r-g.Bat c i r)/(r:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := g.sheet_center_pair_bound c i j
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun r : ℝ => C*r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [h,self_mem_nhdsWithin] with r hr hp
  have hr' : 0 < r := hp
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr'.le]
  apply (div_le_iff₀ hr').mpr
  simpa only [Bat,pow_two,mul_assoc] using (norm_prod_le_iff.mp hr).2

theorem Aat_limit (j : ℤ) :
    Tendsto (g.Aat c j) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroA c)) := by
  have h := ((g.Aat_sub_small c 0 j).mul radial_ofReal_tendsto).add (g.chart_centerA_limit c)
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Aat,deck_zero,div_mul_cancel₀ _ (show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne')]

theorem Bat_limit (j : ℤ) :
    Tendsto (g.Bat c j) (𝓝[>] (0:ℝ)) (𝓝 (g.zeroB c)) := by
  have h := ((g.Bat_sub_small c 0 j).mul radial_ofReal_tendsto).add (g.chart_centerB_limit c)
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp [Bat,deck_zero,div_mul_cancel₀ _ (show (r:ℂ) ≠ 0 by exact_mod_cast (show 0 < r from hr).ne')]

theorem Dat_eq (i j : ℤ) (r : ℝ) :
    g.Dat c i j r = g.Aat c i r*g.Bat c j r-g.Aat c j r*g.Bat c i r := by
  simp [Dat,Aat,Bat,deckCross,deck_add]

theorem Iat_sub_eq (i j : ℤ) (r : ℝ) (hi : g.Aat c i r ≠ 0) (hj : g.Aat c j r ≠ 0) :
    g.Iat c j r-g.Iat c i r = g.Dat c i j r/(g.Aat c i r*g.Aat c j r) := by
  rw [g.Dat_eq]
  change g.Bat c j r/g.Aat c j r-g.Bat c i r/g.Aat c i r=_
  field_simp [hi,hj]
  <;> ring

theorem Hat_sub_eq (i j : ℤ) (r : ℝ) (hi : g.Bat c i r ≠ 0) (hj : g.Bat c j r ≠ 0) :
    g.Hat c j r-g.Hat c i r = -g.Dat c i j r/(g.Bat c i r*g.Bat c j r) := by
  rw [g.Dat_eq]
  change g.Aat c j r/g.Bat c j r-g.Aat c i r/g.Bat c i r=_
  field_simp [hi,hj]
  <;> ring

theorem normalized_impedance_jump (i j : ℤ) {s : ℝ → ℂ} {L : ℂ} (ha : g.zeroA c ≠ 0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => s r*(g.Iat c j r-g.Iat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 (L/(g.zeroA c)^2)) := by
  have h := hL.div ((g.Aat_limit c i).mul (g.Aat_limit c j)) (mul_ne_zero ha ha)
  rw [← pow_two] at h
  apply h.congr'
  filter_upwards [(g.Aat_limit c i).eventually_ne ha,(g.Aat_limit c j).eventually_ne ha] with r hi hj
  rw [g.Iat_sub_eq c i j r hi hj]
  change s r*g.Dat c i j r/(g.Aat c i r*g.Aat c j r)=_
  ring

theorem normalized_admittance_jump (i j : ℤ) {s : ℝ → ℂ} {L : ℂ} (hb : g.zeroB c ≠ 0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => s r*(g.Hat c j r-g.Hat c i r))
      (𝓝[>] (0:ℝ)) (𝓝 (-L/(g.zeroB c)^2)) := by
  have h := hL.neg.div ((g.Bat_limit c i).mul (g.Bat_limit c j)) (mul_ne_zero hb hb)
  rw [← pow_two] at h
  apply h.congr'
  filter_upwards [(g.Bat_limit c i).eventually_ne hb,(g.Bat_limit c j).eventually_ne hb] with r hi hj
  rw [g.Hat_sub_eq c i j r hi hj]
  change -(s r*g.Dat c i j r)/(g.Bat c i r*g.Bat c j r)=_
  ring

def cubicJump (i j : ℤ) : ℂ := -(4/3:ℂ)*inverseFourth k n c*((j-i:ℤ):ℂ)*(2*Real.pi*I)
def halfLogJump (i j : ℤ) : ℂ := (8/3:ℂ)*((n:ℂ)-1)/(2*(n:ℂ)*(k:ℂ))^2*((j-i:ℤ):ℂ)*(2*Real.pi*I)

theorem cubic_impedance_jump (i j : ℤ) (ha : g.zeroA c ≠ 0) :
    Tendsto (fun r : ℝ => (g.Iat c j r-g.Iat c i r)/(r:ℂ)^3) (𝓝[>] (0:ℝ))
      (𝓝 (cubicJump (k:=k) (n:=n) c i j/(g.zeroA c)^2)) := by
  have h := g.normalized_impedance_jump c i j (s:=fun r => ((r:ℂ)^3)⁻¹) (L:=cubicJump (k:=k) (n:=n) c i j) ha
    (by simpa [Dat,cubicJump,div_eq_mul_inv,mul_comm] using g.actual_pair_cubic_frequency_limit c i j)
  simpa [div_eq_mul_inv,mul_comm] using h

theorem cubic_admittance_jump (i j : ℤ) (hb : g.zeroB c ≠ 0) :
    Tendsto (fun r : ℝ => (g.Hat c j r-g.Hat c i r)/(r:ℂ)^3) (𝓝[>] (0:ℝ))
      (𝓝 (-cubicJump (k:=k) (n:=n) c i j/(g.zeroB c)^2)) := by
  have h := g.normalized_admittance_jump c i j (s:=fun r => ((r:ℂ)^3)⁻¹) (L:=cubicJump (k:=k) (n:=n) c i j) hb
    (by simpa [Dat,cubicJump,div_eq_mul_inv,mul_comm] using g.actual_pair_cubic_frequency_limit c i j)
  simpa [div_eq_mul_inv,mul_comm] using h

theorem half_log_impedance_jump (i j : ℤ) (ha : g.zeroA (1/2) ≠ 0) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^2*((g.Iat (1/2) j r-g.Iat (1/2) i r)/(r:ℂ)^3))
      (𝓝[>] (0:ℝ)) (𝓝 (halfLogJump (k:=k) (n:=n) i j/(g.zeroA (1/2))^2)) := by
  have h := g.normalized_impedance_jump (1/2) i j
    (s:=fun r => (Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹) (L:=halfLogJump (k:=k) (n:=n) i j) ha
    (by simpa [Dat,halfLogJump,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      g.half_actual_pair_log_frequency_explicit i j)
  simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h

theorem half_log_admittance_jump (i j : ℤ) (hb : g.zeroB (1/2) ≠ 0) :
    Tendsto (fun r : ℝ => (Real.log (1/r):ℂ)^2*((g.Hat (1/2) j r-g.Hat (1/2) i r)/(r:ℂ)^3))
      (𝓝[>] (0:ℝ)) (𝓝 (-halfLogJump (k:=k) (n:=n) i j/(g.zeroB (1/2))^2)) := by
  have h := g.normalized_admittance_jump (1/2) i j
    (s:=fun r => (Real.log (1/r):ℂ)^2*((r:ℂ)^3)⁻¹) (L:=halfLogJump (k:=k) (n:=n) i j) hb
    (by simpa [Dat,halfLogJump,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using
      g.half_actual_pair_log_frequency_explicit i j)
  simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h

theorem normalized_operator_jump (R : ℝ) (hR : 0 < R) (i j : ℤ) {s : ℝ → ℂ} {L : ℂ}
    (ha : g.zeroA c ≠ 0) (hb : g.zeroB c ≠ 0)
    (hL : Tendsto (fun r => s r*g.Dat c i j r) (𝓝[>] (0:ℝ)) (𝓝 L)) :
    Tendsto (fun r => s r • (g.projectiveOp c R (deck j (thresholdChart r))-
      g.projectiveOp c R (deck i (thresholdChart r)))) (𝓝[>] (0:ℝ))
      (𝓝 ((-L/(g.zeroB c)^2) • g.evenOp c R 0+(L/(g.zeroA c)^2) • g.oddOp c R 0)) := by
  have hE := radial_core_limit (g.evenOp_analytic c R 0 (mem_ball_self hR))
  have hO := radial_core_limit (g.oddOp_analytic c R 0 (mem_ball_self hR))
  have h := ((g.normalized_admittance_jump c i j hb hL).smul hE).add
    ((g.normalized_impedance_jump c i j ha hL).smul hO)
  apply h.congr
  intro r
  simp only [projectiveOp,energy,deck_exp,smul_sub,smul_add,mul_smul,Hat,Iat,sub_smul]
  abel

end M15.Normalized.ComplexGeometry.LogGeometry
