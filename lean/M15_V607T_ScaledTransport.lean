import M15_V607S_CentralCoverAudit

/-! Compactified forward transport on an arbitrary fixed scaled-frequency
disk. In particular the matching point |w|d=1 is strictly inside the
radius-two estimates, rather than at a Cauchy estimate's boundary. -/
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex MeasureTheory Metric
namespace M15.Threshold
open M15.CentralODE

theorem regularC_scaled (w : ℂ) (t : ℝ) :
    regularC w t=regularC (w*(t:ℂ)) 1 := by simp [regularC]

theorem regularS_scaled (w : ℂ) (t : ℝ) :
    regularS w t=(t:ℂ)*regularS (w*(t:ℂ)) 1 := by
  by_cases ht : t=0
  · subst t
    by_cases hw : w=0 <;> simp [regularS,hw]
  · by_cases hw : w=0
    · simp [hw,regularS]
    · have htc : (t:ℂ)≠0 := by exact_mod_cast ht
      simp only [regularS,if_neg hw,mul_ne_zero hw htc,if_false,Complex.ofReal_one,mul_one]
      field_simp [hw,htc] <;> ring

theorem regular_compact_bounds (R : ℝ) :
    ∃ H : ℝ, 1≤H ∧ ∀ (w : ℂ) (t : ℝ), 0≤t → ‖w‖*t≤R →
      ‖regularC w t‖≤H ∧ ‖regularS w t‖≤H*t := by
  let F := fun w : ℂ => (regularC w 1,regularS w 1)
  have hc : Continuous F := (regularC_entire 1).continuous.prodMk (regularS_entire 1).continuous
  have hcomp : IsCompact ((fun w : ℂ => ‖F w‖) '' closedBall 0 R) :=
    (isCompact_closedBall 0 R).image hc.norm
  obtain ⟨M,hM⟩ := hcomp.bddAbove
  refine ⟨max 1 M,le_max_left _ _,fun w t ht hwt => ?_⟩
  let z := w*(t:ℂ)
  have hz : z∈closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    simpa [z,norm_mul,Real.norm_of_nonneg ht] using hwt
  have hb : ‖F z‖≤max 1 M := (hM ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  constructor
  · rw [regularC_scaled]; exact (norm_fst_le (F z)).trans hb
  · rw [regularS_scaled,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht,mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_snd_le (F z)).trans hb) ht

theorem frameRhs_compact_bound {w V : ℂ} {t H M : ℝ} (ht : 0≤t)
    (hH : 0≤H) (hM : 0≤M) (hc : ‖regularC w t‖≤H)
    (hs : ‖regularS w t‖≤H*t) (hv : ‖V‖≤M/(1+t)^4) (z : State) :
    ‖frameRhs w V t z‖≤M*H^2/(1+t)^2*‖z‖ := by
  let f := regularC w t*z.1+regularS w t*z.2
  have hf : ‖f‖≤H*(1+t)*‖z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul hc (norm_fst_le z) (norm_nonneg _) hH)
      (mul_le_mul hs (norm_snd_le z) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hs' : ‖regularS w t‖≤H*(1+t) := hs.trans (mul_le_mul_of_nonneg_left (by linarith) hH)
  have hc' : ‖regularC w t‖≤H*(1+t) := hc.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (show (1:ℝ)≤1+t by linarith) hH)
  have he : H*(1+t)*(M/(1+t)^4)*(H*(1+t)*‖z‖)=M*H^2/(1+t)^2*‖z‖ := by
    field_simp [show 1+t≠0 by linarith] <;> ring
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖-regularS w t*V*f‖≤_
    rw [norm_mul,norm_mul,norm_neg,← he]
    exact mul_le_mul (mul_le_mul hs' hv (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)
  · change ‖regularC w t*V*f‖≤_
    rw [norm_mul,norm_mul,← he]
    exact mul_le_mul (mul_le_mul hc' hv (norm_nonneg _) (by positivity)) hf (norm_nonneg _) (by positivity)

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.CentralODE
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

theorem scaled_inner_transport (R : ℝ) :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (w : ℂ) (d : ℝ), 0≤d → ‖w‖*d≤R →
      (∀ t∈Icc 0 d, ‖g.innerFrame c v w t‖≤Real.exp K*‖v‖) ∧
      (∀ a b : ℝ, 0≤a → a≤b → b≤d →
        ‖g.innerFrame c v w b-g.innerFrame c v w a‖≤
          K*(Real.exp K*‖v‖)*(1/(1+a)-1/(1+b))) := by
  obtain ⟨H,hH,h⟩ := regular_compact_bounds R
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  refine ⟨M*H^2,by positivity,fun v w d hd hwd => ?_⟩
  have Ht := compact_transport (z:=fun t => g.innerFrame c v w t)
    (K:=M*H^2) hd (by positivity) (fun t => g.innerFrame_rhs c v w t) (fun t ht => ?_)
  · simpa only [g.innerFrame_zero_position] using Ht
  · have hwt := (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg w)).trans hwd
    obtain ⟨hc,hs⟩ := h w t ht.1 hwt
    apply frameRhs_compact_bound ht.1 (zero_le_one.trans hH) hM hc hs
    simpa [spatialPotential,abs_of_nonneg ht.1] using hV t

/-- The actual regularized inner frame converges to the fixed zero-energy
asymptotic data, uniformly on every fixed scaled-frequency disk. -/
theorem scaled_inner_matching (R : ℝ) (hR : 1≤R) :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (w : ℂ) (d : ℝ), 4*R≤d → ‖w‖*d≤R →
      ‖g.innerFrame c v w d-g.asymptoticData c v‖≤C*‖v‖/d := by
  obtain ⟨K,hK,h⟩ := g.scaled_inner_transport c R
  obtain ⟨L,hL,hq⟩ := g.innerFrame_overlap_quadratic c
  obtain ⟨M,hM,ha⟩ := g.asymptoticData_bound c
  let C := 4*R*K*Real.exp K+R*L*Real.exp L+4*R*M*Real.exp M
  refine ⟨C,by dsimp [C]; positivity,fun v w d hd hwd => ?_⟩
  let t := d/(4*R)
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hd0 : 0<d := by linarith
  have ht : 0≤t := by dsimp [t]; positivity
  have htd : t≤d := by dsimp [t]; apply div_le_self hd0.le; linarith
  have hw : ‖w‖≤R/d := (le_div_iff₀ hd0).mpr hwd
  have hrt : ‖w‖*(1+t)≤1/2 := by
    refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
    dsimp [t]
    have hei : R/d*(1+d/(4*R))=R/d+1/4 := by field_simp [hR0.ne',hd0.ne'] <;> ring
    rw [hei]
    have hq : R/d≤1/4 := (div_le_iff₀ hd0).mpr (by linarith)
    linarith
  have h1 := (h v w d hd0.le hwd).2 t d ht htd le_rfl
  have h2 := hq v w t ht hrt
  have h3 := ha v t ht
  rw [norm_sub_rev] at h3
  have H := (norm_sub_le_norm_sub_add_norm_sub (g.innerFrame c v w d)
      (g.innerFrame c v w t) (g.asymptoticData c v)).trans
    (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub (g.innerFrame c v w t)
      (g.innerFrame c v 0 t) (g.asymptoticData c v)).trans (add_le_add h2 h3)))
  refine H.trans ?_
  have htail : 1/(1+t)≤4*R/d := by
    apply (div_le_div_iff₀ (by positivity : 0<1+t) hd0).mpr
    dsimp [t]
    field_simp [hR0.ne'] <;> nlinarith
  have h1' : K*(Real.exp K*‖v‖)*(1/(1+t)-1/(1+d))≤K*(Real.exp K*‖v‖)*(4*R/d) :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans htail) (by positivity)
  have h2' : 2*L*(Real.exp L*‖v‖)*‖w‖^2*t≤L*Real.exp L*‖v‖*R/d := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 2) (by positivity)) ht).trans ?_
    dsimp [t]
    have he : 2*L*(Real.exp L*‖v‖)*(R/d)^2*(d/(4*R))=(L*Real.exp L*‖v‖*R/d)/2 := by field_simp [hR0.ne',hd0.ne'] <;> ring
    rw [he]
    linarith [show 0≤L*Real.exp L*‖v‖*R/d by positivity]
  have h3' : M*(Real.exp M*‖v‖)/(1+t)≤M*(Real.exp M*‖v‖)*(4*R/d) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left htail (by positivity)
  calc
    _ ≤ K*(Real.exp K*‖v‖)*(4*R/d)+(L*Real.exp L*‖v‖*R/d+M*(Real.exp M*‖v‖)*(4*R/d)) :=
      add_le_add h1' (add_le_add h2' h3')
    _ = _ := by unfold C; ring

end M15.Normalized.ComplexGeometry.LogGeometry
