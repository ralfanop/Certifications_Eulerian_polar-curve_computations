import M15_V590M_ResolventAgreement

noncomputable section
set_option maxHeartbeats 1100000
open Set Complex Filter Topology MeasureTheory
namespace M15.Normalized.ComplexGeometry.CentralData
open M15.Jost522.Fredholm M15.ClosedForm
variable {k : ℝ} {n : ℕ} {c : ℂ} {a b B p ε : ℝ}
variable (d : CentralData k n c a b B (Metric.ball (p:ℂ) ε))

theorem W_upper_ne (hc : c.im=0) (hy0 : 0 ≤ d.y) (hyT : d.y < bridgeUpper k n)
    {q : ℂ} (hq : q ∈ Metric.ball (p:ℂ) ε) (hqi : q ∈ ComplexWave.upperHalf) (hqr : 0 < q.re) :
    d.W q ≠ 0 := by
  intro hw
  obtain ⟨u,hu,⟨L,hL⟩,⟨R,hR⟩⟩ := (d.W_mode_iff hq).mp hw
  let v := fun x => R*d.rightMom q x
  have hdu (x : ℝ) : HasDerivAt u (v x) x := by
    rw [hR]
    exact (d.rightProper_deriv hq x).const_mul R
  have hvL (x : ℝ) : v x = L*d.leftMom q x := by
    have he : HasDerivAt u (L*d.leftMom q x) x := by
      rw [hL]
      exact (d.leftProper_deriv hq x).const_mul L
    exact (hdu x).unique he
  have hdv (x : ℝ) : HasDerivAt v (d.coeff q x*u x) x := by
    have he := (d.rightMom_deriv hq x).const_mul R
    rw [hR]
    convert he using 1
    ring
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hdu x).continuousAt
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hdv x).continuousAt
  obtain ⟨A,hA,hb⟩ := right_left_decay d hy0 hyT hq hqi hqr.le
  let C := (‖R‖+‖L‖)*A
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : 0 < q.im := hqi
  have he (x : ℝ) :
      ‖u x‖ ≤ C*weight (-q.im) x ∧ ‖v x‖ ≤ C*weight (-q.im) x := by
    have h1 : ‖R‖*A ≤ C := by dsimp [C]; nlinarith [mul_nonneg (norm_nonneg L) hA]
    have h2 : ‖L‖*A ≤ C := by dsimp [C]; nlinarith [mul_nonneg (norm_nonneg R) hA]
    rcases le_total 0 x with hx|hx
    · rw [hR,weight,abs_of_nonneg hx]
      constructor
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hb x).1.1 (norm_nonneg R)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
      · change ‖R*d.rightMom q x‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hb x).1.2 (norm_nonneg R)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
    · rw [hL,hvL,weight,abs_of_nonpos hx,show -q.im * -x=q.im*x by ring]
      constructor
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hb x).2.1 (norm_nonneg L)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
      · rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (hb x).2.2 (norm_nonneg L)).trans
          (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  have huLp := continuous_memLp_of_exp_tails huc (T:=0) le_rfl hs hC (fun x _ => (he x).1)
  have hvLp := continuous_memLp_of_exp_tails hvc (T:=0) le_rfl hs hC (fun x _ => (he x).2)
  let z := fun x => d.coeff q x*u x
  have hpot : MemLp (fun x => Parametric.physicalPotential d.generator.scatteringProfile 1 c x*u x) 2 volume := by
    apply (Lp.memLp (d.potentialCLM (huLp.toLp u))).ae_eq
    filter_upwards [d.potentialCLM_ae (huLp.toLp u),huLp.coeFn_toLp] with x hp hx
    rw [hp,hx]
  have hzLp : MemLp z 2 volume := by
    apply (hpot.sub (huLp.const_smul (q^2))).ae_eq
    exact ae_of_all _ fun x => by unfold z coeff; simp [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
  have h1 := classical_weakDerivative huLp hvLp hvc hdu
  have h2 := classical_weakDerivative hvLp hzLp ((d.coeff_cont q).mul huc) hdv
  have hd : huLp.toLp u ∈ d.physicalH.domain := by
    change huLp.toLp u ∈ (d.physicalH.domain : Set HC)
    rw [d.physicalH_domain]
    exact ⟨hvLp.toLp v,hzLp.toLp z,h1,h2⟩
  let U : d.physicalH.domain := ⟨huLp.toLp u,hd⟩
  have eig : d.physicalH U-q^2 • U.val=0 := by
    rw [d.physicalH_weak U _ _ h1 h2]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (-(hzLp.toLp z)+d.potentialCLM U.val) (q^2 • U.val),
      Lp.coeFn_add (-(hzLp.toLp z)) (d.potentialCLM U.val),
      Lp.coeFn_neg (hzLp.toLp z),hzLp.coeFn_toLp,d.potentialCLM_ae U.val,
      Lp.coeFn_smul (q^2) U.val,huLp.coeFn_toLp,Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with x hsub hadd hneg hzx hpot hsm hux h0
    simp only [Pi.sub_apply,Pi.add_apply,Pi.neg_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at *
    rw [hsub,hadd,hneg,hzx,hpot,hsm,h0]
    change U.val x = u x at hux
    rw [hux]
    unfold z coeff
    ring
  have hn : (q^2).im ≠ 0 := by
    rw [pow_two,Complex.mul_im]
    exact ne_of_gt (add_pos (mul_pos hqr hs) (mul_pos hs hqr))
  have h0 := d.actualResolvent_left hc hn U
  rw [eig,map_zero] at h0
  apply hu
  apply (huc.ae_eq_iff_eq (volume : Measure ℝ) continuous_zero).mp
  have hU : huLp.toLp u=0 := h0.symm
  have hx := huLp.coeFn_toLp
  rw [hU] at hx
  exact hx.symm.trans (Lp.coeFn_zero ℂ 2 volume)

end M15.Normalized.ComplexGeometry.CentralData
