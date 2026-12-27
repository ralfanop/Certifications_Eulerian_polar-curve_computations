import M15_V607K_FixedAsymptoticBasis

/-! All-order bounds for the spatial derivative of the regularized
frame, followed by quantitative actual singular matching at t=1/r.
The derivative remainder has two additional spatial decay powers. -/
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unnecessarySeqFocus false
open Set Filter Topology Complex Metric
namespace M15.Threshold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem fixedTaylor_one {F : ℂ→E} (hF : Differentiable ℂ F) :
    fixedTaylor F 1=deriv F 0 :=
  ((hF.hasFPowerSeriesOnBall 0 (R:=(1:NNReal)) (by norm_num)).hasFPowerSeriesAt.deriv).symm

omit [CompleteSpace E] in
theorem even_deriv_zero {F : ℂ→E} (hF : Differentiable ℂ F) (he : ∀ w, F (-w)=F w) :
    deriv F 0=0 := by
  have h := ((hF (-(0:ℂ))).hasDerivAt.scomp (0:ℂ) (hasDerivAt_neg (0:ℂ)))
  have heq : F ∘ (fun x : ℂ => -x)=F := funext he
  rw [heq,neg_zero,neg_one_smul] at h
  have hh := h.deriv
  have h2 : (2:ℂ) • deriv F 0=0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hh
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem fixedTaylor_even_one {F : ℂ→E} (hF : Differentiable ℂ F) (he : ∀ w, F (-w)=F w) :
    fixedTaylor F 1=0 := by rw [fixedTaylor_one hF,even_deriv_zero hF he]

theorem even_entire_quadratic_bound {F : ℂ→E} (hF : Differentiable ℂ F)
    (he : ∀ w, F (-w)=F w) {R A : ℝ} (hR : 0<R) (hA0 : 0≤A)
    (hA : ∀ z, ‖z‖=R → ‖F z‖≤A) {z : ℂ} (hz : ‖z‖/R≤1/2) :
    ‖F z-F 0‖≤2*A*(‖z‖/R)^2 := by
  have h := fixedTaylor_remainder hF hR hA0 hA hz 2
  simpa [Finset.sum_range_succ,fixedTaylor_zero hF,fixedTaylor_even_one hF he] using h

end M15.Threshold
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Threshold M15.SpatialContinuation M15.CentralODE M15.Jost522.Fredholm
variable {k : ℝ} {n : ℕ} {B : ℝ} (g : LogGeometry k n B) (c : ℂ)

def innerVelocity (v : State) (w : ℂ) (t : ℝ) : State :=
  let V := Parametric.physicalPotential g.generator.scatteringProfile 1 c t
  let f := g.basis c v (-w^2) t
  (-regularS w t*V*f,regularC w t*V*f)

theorem innerFrame_hasDerivAt (v : State) (w : ℂ) (t : ℝ) :
    HasDerivAt (fun t => g.innerFrame c v w t) (g.innerVelocity c v w t) t := by
  apply regularFrame_deriv t (g.basis_deriv c v (-w^2) t)
  simpa [energyCoeff,sub_neg_eq_add] using g.basisMom_deriv c v (-w^2) t

theorem innerVelocity_entire (v : State) (t : ℝ) :
    Differentiable ℂ (fun w => g.innerVelocity c v w t) := by
  have hE : Differentiable ℂ (fun w : ℂ => -w^2) := by fun_prop
  have hf := (differentiableOn_univ.mp (g.basis_analytic c v t).differentiableOn).comp hE
  unfold innerVelocity
  dsimp only
  exact (((regularS_entire t).neg.mul (differentiable_const _)).mul hf).prodMk
    (((regularC_entire t).mul (differentiable_const _)).mul hf)

theorem innerVelocity_even (v : State) (w : ℂ) (t : ℝ) :
    g.innerVelocity c v (-w) t=g.innerVelocity c v w t := by
  simp [innerVelocity,regularS_neg,regularC_neg]

theorem innerVelocity_bound :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (w : ℂ) (t : ℝ), 0≤t → ‖w‖*t≤1 →
      ‖g.innerVelocity c v w t‖≤K*(Real.exp K*‖v‖)/(1+t)^2 := by
  obtain ⟨M,hM,hV⟩ := g.actual_tail_upper c
  let K := M*frameConstant^2
  refine ⟨K,by dsimp [K]; positivity,fun v w t ht hwt => ?_⟩
  let e := -w^2
  let f := g.basis c v e
  let p := g.basisMom c v e
  let V := Parametric.physicalPotential g.generator.scatteringProfile 1 c
  have H : ∀ x≥0, ‖V x‖≤M/(1+x)^4 := fun x hx => by simpa [V,abs_of_nonneg hx] using hV x
  have h := regular_transport ht hwt hM H
    (fun t => g.basis_deriv c v e t)
    (fun t => by simpa [e,V,energyCoeff,sub_neg_eq_add] using g.basisMom_deriv c v e t)
  have hv : (f 0,p 0)=v := g.basisState_zero c v e
  have hh := h.1 t ⟨ht,le_rfl⟩
  change ‖regularFrame w t (f t) (p t)‖≤Real.exp K*‖(f 0,p 0)‖ at hh
  rw [hv] at hh
  have h' := regularFrame_deriv_bound ht hwt hM (f:=f t) (p:=p t) (H t ht)
  change ‖g.innerVelocity c v w t‖≤K/(1+t)^2*‖regularFrame w t (f t) (p t)‖ at h'
  exact h'.trans ((mul_le_mul_of_nonneg_left hh (by dsimp [K]; positivity)).trans_eq (by ring))

def velocityCoefficient (v : State) (t : ℝ) (m : ℕ) : State :=
  fixedTaylor (fun w => g.innerVelocity c v w t) m

theorem velocityCoefficient_series (v : State) (t : ℝ) (w : ℂ) :
    HasSum (fun m => w^m • g.velocityCoefficient c v t m) (g.innerVelocity c v w t) :=
  fixedTaylor_hasSum (g.innerVelocity_entire c v t) w

theorem velocityCoefficient_all_orders :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (t : ℝ), 0≤t →
      (∀ N : ℕ, ‖g.velocityCoefficient c v t N‖≤
        (K*(Real.exp K*‖v‖)/(1+t)^2)*(1+t)^N) ∧
      ∀ w : ℂ, ‖w‖*(1+t)≤1/2 → ∀ N : ℕ,
       ‖g.innerVelocity c v w t-∑ m ∈ Finset.range N,w^m • g.velocityCoefficient c v t m‖≤
        2*(K*(Real.exp K*‖v‖)/(1+t)^2)*(‖w‖*(1+t))^N := by
  obtain ⟨K,hK,h⟩ := g.innerVelocity_bound c
  refine ⟨K,hK,fun v t ht => ?_⟩
  let ρ := 1/(1+t)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρi : ρ⁻¹=1+t := by simp [ρ]
  have hb (w : ℂ) (hw : ‖w‖=ρ) : ‖g.innerVelocity c v w t‖≤K*(Real.exp K*‖v‖)/(1+t)^2 := by
    apply h v w t ht
    rw [hw]
    unfold ρ
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨fun m => ?_,fun w hw N => ?_⟩
  · have hh := fixedTaylor_bound (g.innerVelocity_entire c v t) hρ hb m
    rwa [hρi] at hh
  · have hh : ‖w‖/ρ≤1/2 := by rw [div_eq_mul_inv,hρi]; exact hw
    have H := fixedTaylor_remainder (g.innerVelocity_entire c v t) hρ (by positivity) hb hh N
    simpa only [div_eq_mul_inv,hρi,velocityCoefficient] using H

theorem actual_velocity_quadratic :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (w : ℂ) (t : ℝ), 0≤t →
      ‖w‖*(1+t)≤1/2 →
      ‖g.innerVelocity c v w t-g.innerVelocity c v 0 t‖≤2*K*(Real.exp K*‖v‖)*‖w‖^2 := by
  obtain ⟨K,hK,h⟩ := g.innerVelocity_bound c
  refine ⟨K,hK,fun v w t ht hwt => ?_⟩
  let ρ := 1/(1+t)
  have hρ : 0<ρ := by dsimp [ρ]; positivity
  have hρi : ρ⁻¹=1+t := by simp [ρ]
  have hb (w : ℂ) (hw : ‖w‖=ρ) : ‖g.innerVelocity c v w t‖≤K*(Real.exp K*‖v‖)/(1+t)^2 := by
    apply h v w t ht
    rw [hw]
    unfold ρ
    rw [one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hh : ‖w‖/ρ≤1/2 := by rw [div_eq_mul_inv,hρi]; exact hwt
  refine (even_entire_quadratic_bound (g.innerVelocity_entire c v t)
    (fun z => g.innerVelocity_even c v z t) hρ (by positivity) hb hh).trans_eq ?_
  simp only [div_eq_mul_inv,hρi]
  field_simp [show 1+t≠0 by linarith]
  <;> ring

theorem innerFrame_overlap_quadratic :
    ∃ K : ℝ, 0≤K ∧ ∀ (v : State) (w : ℂ) (t : ℝ), 0≤t →
      ‖w‖*(1+t)≤1/2 →
      ‖g.innerFrame c v w t-g.innerFrame c v 0 t‖≤
        2*K*(Real.exp K*‖v‖)*‖w‖^2*t := by
  obtain ⟨K,hK,h⟩ := g.actual_velocity_quadratic c
  refine ⟨K,hK,fun v w t ht hwt => ?_⟩
  let F := fun s => g.innerFrame c v w s-g.innerFrame c v 0 s
  let D := fun s => g.innerVelocity c v w s-g.innerVelocity c v 0 s
  have hF (s : ℝ) : HasDerivAt F (D s) s :=
    (g.innerFrame_hasDerivAt c v w s).sub (g.innerFrame_hasDerivAt c v 0 s)
  have hb (s : ℝ) (hs : s∈Icc 0 t) :
      ‖D s‖≤2*K*(Real.exp K*‖v‖)*‖w‖^2 :=
    h v w s hs.1 ((mul_le_mul_of_nonneg_left (by linarith [hs.2] : 1+s≤1+t) (norm_nonneg w)).trans hwt)
  have H := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hF s).hasDerivWithinAt)
    (fun s hs => hb s ⟨hs.1,hs.2.le⟩) t (show t∈Icc 0 t from ⟨ht,le_rfl⟩)
  have hzero : F 0=0 := by simp [F,g.innerFrame_zero_position]
  change ‖F t-F 0‖≤2*K*(Real.exp K*‖v‖)*‖w‖^2*(t-0) at H
  rw [hzero,sub_zero,sub_zero] at H
  exact H

/-- Actual singular matching at d=1/r, with an O(1/d) error. -/
theorem actual_singular_frame_matching :
    ∃ C : ℝ, 0≤C ∧ ∀ (v : State) (d : ℝ), 4≤d →
      ‖g.innerFrame c v ((1/d:ℝ):ℂ) d-g.asymptoticData c v‖≤C*‖v‖/d := by
  obtain ⟨K,hK,h⟩ := g.innerFrame_uniform c
  obtain ⟨L,hL,hq⟩ := g.innerFrame_overlap_quadratic c
  obtain ⟨M,hM,ha⟩ := g.asymptoticData_bound c
  let C := 4*K*Real.exp K+L*Real.exp L+4*M*Real.exp M
  refine ⟨C,by dsimp [C]; positivity,fun v d hd => ?_⟩
  let r := ((1/d:ℝ):ℂ)
  let t := d/4
  have hd0 : 0<d := by linarith
  have ht : 0≤t := div_nonneg hd0.le (by norm_num)
  have htd : t≤d := by dsimp [t]; linarith
  have hr : ‖r‖=1/d := by rw [show r=((1/d:ℝ):ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (one_div_pos.mpr hd0).le]
  have hrd : ‖r‖*d≤1 := by rw [hr]; field_simp [hd0.ne']
  have hrt : ‖r‖*(1+t)≤1/2 := by
    rw [hr,one_div,mul_comm,← div_eq_mul_inv]
    apply (div_le_iff₀ hd0).mpr
    dsimp [t]; linarith
  have h1 := (h v r d hd0.le hrd).2 t d ht htd le_rfl
  have h2 := hq v r t ht hrt
  have h3 := ha v t ht
  rw [norm_sub_rev] at h3
  have H := (norm_sub_le_norm_sub_add_norm_sub (g.innerFrame c v r d)
      (g.innerFrame c v r t) (g.asymptoticData c v)).trans
    (add_le_add h1 ((norm_sub_le_norm_sub_add_norm_sub (g.innerFrame c v r t)
      (g.innerFrame c v 0 t) (g.asymptoticData c v)).trans (add_le_add h2 h3)))
  refine H.trans ?_
  rw [hr]
  have htail : 1/(1+t)≤4/d := by
    apply (div_le_div_iff₀ (by linarith : 0<1+t) hd0).mpr
    dsimp [t]; linarith
  have h1' : K*(Real.exp K*‖v‖)*(1/(1+t)-1/(1+d))≤K*(Real.exp K*‖v‖)*(4/d) :=
    mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans htail) (by positivity)
  have h2' : 2*L*(Real.exp L*‖v‖)*(1/d)^2*t≤L*Real.exp L*‖v‖/d := by
    dsimp [t]
    have he : 2*L*(Real.exp L*‖v‖)*(1/d)^2*(d/4)=(L*Real.exp L*‖v‖/d)/2 := by
      field_simp [hd0.ne'] <;> ring
    rw [he]
    linarith [show 0≤L*Real.exp L*‖v‖/d by positivity]
  have h3' : M*(Real.exp M*‖v‖)/(1+t)≤M*(Real.exp M*‖v‖)*(4/d) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left htail (by positivity)
  calc
    _ ≤ K*(Real.exp K*‖v‖)*(4/d)+(L*Real.exp L*‖v‖/d+M*(Real.exp M*‖v‖)*(4/d)) :=
      add_le_add h1' (add_le_add h2' h3')
    _ = _ := by unfold C; ring

end M15.Normalized.ComplexGeometry.LogGeometry
