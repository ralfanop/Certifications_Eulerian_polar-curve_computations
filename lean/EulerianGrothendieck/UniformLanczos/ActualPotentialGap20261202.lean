import UniformLanczos.Lemma56
import Bridge.Saddle.Corollary

noncomputable section
open Set Filter
open EulerianBridge.Saddle UniformLanczos.Lemma56
namespace UniformLanczos.ActualPotentialGap20261202

/-- An elementary endpoint barrier, obtained from the already proved
inverse-cumulant inequality and compact saddlepoint derivative estimate. -/
theorem actual_log_barrier {a s : ℝ} (ha : 0<a) (has : a<s) (hs : s<1/2) :
    ∃ H : ℕ, 4≤H ∧ ∀ M : ℕ, H≤M →
      Real.log (1/2-a)-Real.log (1/2-s)-3*(s-a) ≤ φM M s-φM M a := by
  obtain ⟨L,C,hC⟩ := lemma_5_5_phi (ha.trans has) hs
  obtain ⟨D,hD⟩ := exists_nat_gt C
  refine ⟨max (max L D) 4,le_max_right _ _,?_⟩
  intro M hM
  have h4 : 4≤M := (le_max_right _ _).trans hM
  have hL : L≤M := (le_max_left L D).trans ((le_max_left _ _).trans hM)
  have hDM : D≤M := (le_max_right L D).trans ((le_max_left _ _).trans hM)
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hCM : C/(M:ℝ)≤1 := (div_le_iff₀ hm).2 (by
    have h : (D:ℝ)≤M := by exact_mod_cast hDM
    linarith)
  let F := fun x : ℝ => φM M x + Real.log (1/2-x)+3*x
  have hd (x : ℝ) (hx : x∈Icc a s) :
      HasDerivAt F (deriv (φM M) x-(1/2-x)⁻¹+3) x := by
    have hp := hasDerivAt_φM_three (by omega : 3≤M)
      (w_scaled_pos (by omega : 2≤M) (show x∈Ioo (-(1/2):ℝ) (1/2) from
        ⟨by linarith [hx.1],hx.2.trans_lt hs⟩))
    have hp' : HasDerivAt (φM M) (deriv (φM M) x) x := by
      rw [hp.deriv]
      exact hp
    have hl := ((hasDerivAt_const x (1/2:ℝ)).sub (hasDerivAt_id x)).log
      (show (1/2:ℝ)-x≠0 by linarith [hx.2])
    have hf := (hp'.add hl).add ((hasDerivAt_id x).const_mul 3)
    convert hf using 1 <;> simp [F,div_eq_mul_inv] <;> ring
  have hmono : MonotoneOn F (Icc a s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a s)
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hd x ⟨hx.1.le,hx.2.le⟩).deriv]
      have h := (hC M hL x ⟨by linarith [hx.1],hx.2.le⟩).1
      have hlow := UL.Ip_lower (by linarith [hx.1] : 0≤x) (hx.2.trans hs)
      have h' := (abs_le.mp (h.trans hCM)).1
      rw [one_div] at hlow
      linarith
  have h := hmono (show a∈Icc a s from ⟨le_rfl,has.le⟩)
    (show s∈Icc a s from ⟨has.le,le_rfl⟩) has.le
  dsimp [F] at h
  linarith

theorem arbitrary_potential_gap (K : ℝ) (hK : 0≤K) :
    ∃ s : ℝ, 1/4<s ∧ s<1/2 ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M : ℕ, H≤M → K≤φM M s-φM M (1/4) := by
  let d : ℝ := (1/4)*Real.exp (-(K+2))
  let s : ℝ := 1/2-d
  have hd : 0<d := by dsimp [d]; positivity
  have hds : d<1/4 := by
    have h := Real.exp_lt_one_iff.mpr (show -(K+2)<0 by linarith)
    dsimp [d]
    linarith
  have hs : s<1/2 := by dsimp [s]; linarith
  have hsa : 1/4<s := by dsimp [s]; linarith
  obtain ⟨H,hH,h⟩ := actual_log_barrier (by norm_num : 0<(1/4:ℝ)) hsa hs
  refine ⟨s,hsa,hs,H,hH,?_⟩
  intro M hM
  have he : (1/2:ℝ)-s=d := by dsimp [s]; ring
  have hl : Real.log ((1/2:ℝ)-s)=Real.log (1/4)-(K+2) := by
    rw [he]
    dsimp [d]
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp]
    ring
  have h' := h M hM
  rw [show (1/2:ℝ)-1/4=1/4 by norm_num,hl] at h'
  linarith

/-- Density ratio at a fixed interior point and a sufficiently remote
point. No uniform recurrence asymptotics are used. -/
theorem arbitrary_density_ratio (K : ℝ) (hK : 0≤K) :
    ∃ s : ℝ, 1/4<s ∧ s<1/2 ∧ ∃ H : ℕ, 4≤H ∧
      ∀ M : ℕ, H≤M → gM M s≤gM M (1/4)*Real.exp (-K*(M:ℝ)) := by
  obtain ⟨s,hsa,hs,H,hH,h⟩ := arbitrary_potential_gap K hK
  refine ⟨s,hsa,hs,H,hH,?_⟩
  intro M hM
  have h4 : 4≤M := hH.trans hM
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hpos (x : ℝ) (hx : x∈Ioo (-(1/2):ℝ) (1/2)) : 0<gM M x := by
    unfold gM
    exact mul_pos hm (w_scaled_pos (by omega : 2≤M) hx)
  have ha := hpos (1/4) (by norm_num)
  have hb := hpos s ⟨by linarith,hs⟩
  have h' := h M hM
  unfold φM at h'
  have hh := mul_le_mul_of_nonneg_left h' hm.le
  have he : (M:ℝ)*(-(1/(M:ℝ))*Real.log (gM M s)-
        (-(1/(M:ℝ))*Real.log (gM M (1/4)))) =
      Real.log (gM M (1/4))-Real.log (gM M s) := by
    field_simp
    <;> ring
  rw [he] at hh
  have hlog : Real.log (gM M s)≤Real.log (gM M (1/4))+(-K*(M:ℝ)) := by linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rwa [Real.exp_add,Real.exp_log hb,Real.exp_log ha] at hexp

end UniformLanczos.ActualPotentialGap20261202
#print axioms UniformLanczos.ActualPotentialGap20261202.actual_log_barrier
#print axioms UniformLanczos.ActualPotentialGap20261202.arbitrary_potential_gap
#print axioms UniformLanczos.ActualPotentialGap20261202.arbitrary_density_ratio
