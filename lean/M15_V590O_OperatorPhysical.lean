import M15_V590O_LogOperator

noncomputable section
set_option maxHeartbeats 1150000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry.LogGeometry
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave M15.CentralODE M15.SpatialContinuation

theorem log_principal {q : ℂ} (hq : q ∈ upperHalf) : Complex.log q ∈ principalUpper := by
  change 0 < (Complex.log q).im ∧ (Complex.log q).im < Real.pi
  rw [Complex.log_im]
  exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hq.le)
    (fun h => (ne_of_gt hq) (Complex.arg_eq_zero_iff.mp h.symm).2),
    Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hq))⟩

theorem upper_slit {q : ℂ} (hq : q ∈ upperHalf) : q ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.mpr ⟨(Complex.arg_lt_pi_iff.mpr (Or.inr (ne_of_gt hq))).ne,upperHalf_nonzero hq⟩

variable {k : ℝ} {n : ℕ} {B : ℝ} {g : LogGeometry k n B} {c : ℂ}
variable (e : g.GrowthRegion c)

theorem weighted_physical {ζ : ℂ} (hz : ζ ∈ principalUpper) (he : ζ ∈ e.U)
    (hr : 0 < (Complex.exp ζ).re) (hc : c.im=0) :
    ∃ a b : ℝ, ∃ D : Set ℂ, ∃ d : CentralData k n c a b B D,
      ∃ hq : ((Complex.exp ζ)^2).im ≠ 0,
      g.W c ζ ≠ 0 ∧
      e.weightedResolvent ζ =
        (physicalOutput e.exponent_pos.le).comp ((d.physicalResolvent hq).comp (physicalInput e.exponent_pos.le)) := by
  let q := Complex.exp ζ
  have hq := exp_principal_upper hz
  have hqrot : q ∈ rotatedHalf k n 0 := by simpa [rotatedHalf,phase_zero,upperHalf] using hq
  obtain ⟨p⟩ := shiftChart_exists g.hk g.hn c g.Bpos g.reg (show |(0:ℝ)| < B by simpa using g.Bpos) hqrot
  let d := p.data
  have hd : q ∈ ball q p.r := mem_ball_self p.rpos
  have hy : d.y=0 := p.at_shift
  let U := ball q p.r ∩ (upperHalf ∩ Complex.log ⁻¹' e.U)
  have hopen : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    exact inter_mem (isOpen_ball.mem_nhds hw.1) (inter_mem (upperHalf_open.mem_nhds hw.2.1)
      ((continuousAt_clog (upper_slit hw.2.1)).preimage_mem_nhds (e.openU.mem_nhds hw.2.2)))
  have hlog : Complex.log q=ζ := Complex.log_exp (by linarith [hz.1,Real.pi_pos]) hz.2.le
  have hU : q ∈ U := ⟨hd,hq,by rw [mem_preimage,hlog]; exact he⟩
  have hpr (w : ℂ) (hw : w ∈ U) : d.rightProper w = g.rightProper c (Complex.log w) := by
    obtain ⟨T,hT,hproj⟩ := physical_overlap_interval k n hw.2.1
    have h := d.rightProper_matches (w:=openWave w hw.2.1) hw.1
      (by rw [hy]) hT (by rwa [hy])
      (fun v hv => hproj v ⟨(by linarith [hv.1]),hv.2⟩)
    have hh := (g.principal_physical c (log_principal hw.2.1)).2
    have hex : Complex.exp (Complex.log w)=w := Complex.exp_log (upperHalf_nonzero hw.2.1)
    funext x
    change d.rightProper w = rightJost (openWave w hw.2.1) d.generator.scatteringProfile 1 c at h
    rw [congrFun h x]
    -- The proof arguments of openWave are irrelevant.
    have hh' := hh x
    simp only [hex] at hh'
    exact hh'.symm
  let f : d.GrowthRegion :=
    ⟨U,hopen,inter_subset_left,e.L,e.Lpos,e.A,e.Apos,fun w hw x => by
      rw [hpr w hw,d.leftProper_reflect,hpr w hw]
      exact ⟨(e.bound _ hw.2.2 x).1,(e.bound _ hw.2.2 (-x)).1.trans_eq
        (by rw [abs_neg])⟩⟩
  have hT := (bridge_bounds g.hk g.hn).1.trans (bridge_bounds g.hk g.hn).2
  have hn := d.W_upper_ne_domain hc (by rw [hy]) (by rwa [hy]) hd hq hr
  have hW : d.W q = g.W c ζ := by
    rw [← d.W_proper hd 0,realWronskian]
    have hright := hpr q hU
    rw [hlog] at hright
    have hleft : d.leftProper q = g.leftProper c ζ := by
      funext x
      rw [d.leftProper_reflect,congrFun hright]
      rfl
    rw [hright,hleft]
    have hl : deriv (g.leftProper c ζ) 0 = -g.rightMom c ζ 0 := by
      have hh := (g.rightProper_deriv c ζ (-(0:ℝ))).scomp 0 (hasDerivAt_neg 0)
      simpa [leftProper,Function.comp_def] using hh.deriv
    rw [(g.rightProper_deriv c ζ 0).deriv,hl]
    unfold W leftProper rightProper rightMom
    simp only [neg_zero]
    have hu : g.generator.U 0 = 0 := by simpa using g.generator.U_zero
    rw [hu]
    simp only [Complex.ofReal_zero]
    ring
  have henergy := positive_freq_squared_im_ne hq hr
  refine ⟨p.a,p.b,ball q p.r,d,henergy, hW ▸ hn,?_⟩
  have hmatch : f.weightedResolvent q = f.compressedPhysicalDomain henergy :=
    f.agree_full_Hilbert_domain hc (by rw [hy]) (by rwa [hy]) hU hq hr.le henergy hn
  have hkernel (x y : ℝ) : d.green x y q = g.green c x y ζ := by
    rw [CentralData.green,CentralData.numerator,d.leftProper_reflect,hpr q hU,hlog,hW]
    rfl
  have hoperator : e.weightedResolvent ζ = f.weightedResolvent q := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [e.weightedResolvent_ae he v,f.weightedResolvent_ae hU v] with x hx hy'
    rw [hx]
    exact (integral_congr_ae (ae_of_all _ fun y => by rw [hkernel])).trans hy'.symm
  exact hoperator.trans hmatch

end M15.Normalized.ComplexGeometry.LogGeometry
