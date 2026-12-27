import M15_V607K_RegularizedFrame

/-! Compactified transport estimates. The endpoint infinity corresponds
to s=1 and the derivative in s is uniformly bounded. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex
namespace M15.Threshold

def compactPosition (t : ℝ) : ℝ := 1-1/(1+t)
def expandPosition (s : ℝ) : ℝ := (1-s)⁻¹-1

theorem compactPosition_nonneg {t : ℝ} (ht : 0≤t) : 0≤compactPosition t := by
  unfold compactPosition
  apply sub_nonneg.mpr
  exact (div_le_one (by linarith : 0<1+t)).mpr (by linarith)

theorem compactPosition_lt_one {t : ℝ} (ht : 0≤t) : compactPosition t<1 := by
  unfold compactPosition
  linarith [one_div_pos.mpr (show 0<1+t by linarith)]

theorem compactPosition_mono {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    compactPosition a≤compactPosition b := by
  unfold compactPosition
  apply sub_le_sub_left
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem expand_compact {t : ℝ} (_ht : 0≤t) :
    expandPosition (compactPosition t)=t := by
  unfold expandPosition compactPosition
  rw [show 1-(1-1/(1+t))=1/(1+t) by ring,one_div,inv_inv]
  ring

theorem expandPosition_mem {d s : ℝ} (hd : 0≤d) (hs : s∈Icc 0 (compactPosition d)) :
    expandPosition s∈Icc 0 d := by
  have hs1 : 0<1-s := by linarith [hs.2,compactPosition_lt_one hd]
  have hs' : 1/(1+d)≤1-s := by unfold compactPosition at hs; linarith [hs.2]
  refine ⟨?_,?_⟩
  · unfold expandPosition
    rw [sub_nonneg,← one_div]
    exact (le_div_iff₀ hs1).mpr (by linarith [hs.1])
  · have hh := (div_le_iff₀ (by linarith : 0<1+d)).mp hs'
    have hh' : (1-s)⁻¹≤1+d := by
      rw [← one_div]; exact (div_le_iff₀ hs1).mpr (by simpa [mul_comm] using hh)
    unfold expandPosition
    linarith

theorem expandPosition_deriv {s : ℝ} (hs : s<1) :
    HasDerivAt expandPosition (((1-s)⁻¹)^2) s := by
  have h := (((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).inv (by linarith : 1-s≠0)).sub_const 1
  convert h using 1
  simp [div_eq_mul_inv,inv_pow]

theorem compact_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z dz : ℝ→E} {d K : ℝ} (hd : 0≤d) (hK : 0≤K)
    (hz : ∀ t, HasDerivAt z (dz t) t)
    (hb : ∀ t∈Icc 0 d, ‖dz t‖≤K/(1+t)^2*‖z t‖) :
    (∀ t∈Icc 0 d, ‖z t‖≤Real.exp K*‖z 0‖) ∧
    (∀ a b : ℝ, 0≤a → a≤b → b≤d →
      ‖z b-z a‖≤K*(Real.exp K*‖z 0‖)*(1/(1+a)-1/(1+b))) := by
  let S := compactPosition d
  let F := fun s : ℝ => z (expandPosition s)
  let D := fun s : ℝ => ((1-s)⁻¹)^2 • dz (expandPosition s)
  have hS0 : 0≤S := compactPosition_nonneg hd
  have hS1 : S<1 := compactPosition_lt_one hd
  have hD (s : ℝ) (hs : s≤S) : HasDerivAt F (D s) s :=
    (hz _).scomp _ (expandPosition_deriv (hs.trans_lt hS1))
  have hbound (s : ℝ) (hs : s∈Icc 0 S) : ‖D s‖≤K*‖F s‖ := by
    have hs1 : 0<1-s := by linarith [hs.2]
    have H := hb _ (expandPosition_mem hd hs)
    dsimp only [D,F]
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
    rw [show 1+expandPosition s=(1-s)⁻¹ by unfold expandPosition; ring]
    field_simp [hs1.ne']
    <;> ring
  have hF0 : F 0=z 0 := by simp [F,expandPosition]
  have hnorm (s : ℝ) (hs : s∈Icc 0 S) : ‖F s‖≤Real.exp K*‖z 0‖ := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (a:=0) (b:=S) (δ:=‖F 0‖) (K:=K) (ε:=0)
      (fun u hu => (hD u hu.2).continuousAt.continuousWithinAt)
      (fun u hu => (hD u hu.2.le).hasDerivWithinAt)
      le_rfl (fun u hu => by simpa using hbound u ⟨hu.1,hu.2.le⟩) s hs
    rw [gronwallBound_ε0,hF0,sub_zero,mul_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK (hs.2.trans hS1.le))) (norm_nonneg _))
  have hmem (t : ℝ) (ht : t∈Icc 0 d) : compactPosition t∈Icc 0 S :=
    ⟨compactPosition_nonneg ht.1,compactPosition_mono ht.1 ht.2⟩
  refine ⟨fun t ht => ?_,fun a b ha hab hbd => ?_⟩
  · simpa [F,expand_compact ht.1] using hnorm _ (hmem t ht)
  · have hb0 := ha.trans hab
    have hma := hmem a ⟨ha,hab.trans hbd⟩
    have hmb := hmem b ⟨hb0,hbd⟩
    have h := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hD s hs.2).hasDerivWithinAt)
      (fun s hs => (hbound s hs).trans (mul_le_mul_of_nonneg_left (hnorm s hs) hK)) hma hmb
    simp only [F,expand_compact ha,expand_compact hb0] at h
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (compactPosition_mono ha hab))] at h
    convert h using 1
    unfold compactPosition
    ring

theorem regular_transport {w : ℂ} {d C : ℝ} (hd : 0≤d) (hwd : ‖w‖*d≤1)
    (hC : 0≤C) {V f p : ℝ→ℂ} (hV : ∀ t≥0, ‖V t‖≤C/(1+t)^4)
    (hf : ∀ t, HasDerivAt f (p t) t)
    (hp : ∀ t, HasDerivAt p ((V t+w^2)*f t) t) :
    let z := fun t => regularFrame w t (f t) (p t)
    let K := C*frameConstant^2
    (∀ t∈Icc 0 d, ‖z t‖≤Real.exp K*‖(f 0,p 0)‖) ∧
    (∀ a b : ℝ, 0≤a → a≤b → b≤d →
      ‖z b-z a‖≤K*(Real.exp K*‖(f 0,p 0)‖)*(1/(1+a)-1/(1+b))) := by
  let z := fun t => regularFrame w t (f t) (p t)
  have h := compact_transport (E:=ℂ × ℂ) (z:=z) (K:=C*frameConstant^2) hd (by positivity)
    (fun t => regularFrame_deriv t (hf t) (hp t))
    (fun t ht => regularFrame_deriv_bound ht.1
      ((mul_le_mul_of_nonneg_left ht.2 (norm_nonneg w)).trans hwd) hC (hV t ht.1))
  simpa only [z,regularFrame_zero_position] using h

end M15.Threshold
