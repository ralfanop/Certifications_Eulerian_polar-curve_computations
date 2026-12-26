import M15_V590M_UpperNonvanishing

noncomputable section
set_option maxHeartbeats 800000
open Set Complex Filter Topology Metric MeasureTheory
namespace M15.Normalized.ComplexGeometry
open M15.Jost522.Fredholm M15.ClosedForm

theorem positive_freq_squared_im_ne {q : ℂ} (hi : 0 < q.im) (hr : 0 < q.re) :
    (q^2).im ≠ 0 := by
  rw [pow_two,Complex.mul_im]
  exact ne_of_gt (add_pos (mul_pos hr hi) (mul_pos hi hr))

theorem weighted_meromorphic_disk {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∃ a b B ε r : ℝ, 0 < ε ∧ 0 < r ∧
      ∃ d : CentralData k n c a b B (ball (p:ℂ) ε), ∃ e : d.GrowthRegion,
        ball (p:ℂ) r ⊆ e.U ∧ 0 < e.exponent ∧
        (∃ qp ∈ ball (p:ℂ) r, ∃ qm ∈ ball (p:ℂ) r, 0 < qp.im ∧ qm.im < 0) ∧
        IsClosed (d.physicalH.graph : Set (HC×HC)) ∧
        Dense (d.physicalH.domain : Set HC) ∧
        (d.physicalH.domain : Set HC) = SobolevH2C ∧
        MeromorphicOn e.weightedResolvent (ball (p:ℂ) r) ∧
        (∀ q ∈ ball (p:ℂ) r, ¬ ∀ᶠ w in 𝓝 q, d.W w=0) ∧
        (∀ q ∈ ball (p:ℂ) r, ∀ f : WeightedL2 e.exponent,
          (fun x => e.weightedResolvent q f x) =ᵐ[weightMeasure (-e.exponent)]
            fun x => ∫ y, d.green x y q*f y) ∧
        (c.im=0 → IsSelfAdjoint d.physicalH ∧
          ∀ q ∈ ball (p:ℂ) r, q ∈ ComplexWave.upperHalf →
            d.W q ≠ 0 ∧ ∀ hz : (q^2).im ≠ 0, e.weightedResolvent q=e.compressedPhysical hz) := by
  obtain ⟨a,b,B,ε,hε,d,hy,hyT⟩ := central_disk_exists hk hn c hp
  obtain ⟨e,he⟩ := d.growthRegion_exists (mem_ball_self hε)
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp e.openU _ he
  let r := min δ (p/2)
  have hr : 0 < r := lt_min hδ (by positivity)
  have hrsub : ball (p:ℂ) r ⊆ e.U := (ball_subset_ball (min_le_left _ _)).trans hsub
  have hpos {q : ℂ} (hq : q ∈ ball (p:ℂ) r) : 0 < q.re := by
    have h := (Complex.abs_re_le_norm (q-(p:ℂ))).trans_lt (by simpa [mem_ball,dist_eq_norm] using hq)
    rw [Complex.sub_re,Complex.ofReal_re] at h
    have h' := (abs_lt.mp h).1
    linarith [min_le_right δ (p/2)]
  refine ⟨a,b,B,ε,r,hε,hr,d,e,hrsub,e.exponent_pos,disk_has_upper_lower hr,
    d.physicalH_closed,d.physicalH_dense,d.physicalH_domain,(fun q hq => e.weightedResolvent_meromorphic q (hrsub hq)),
    fun _ hq => d.W_disk_no_zero_germ hp hε hy.le hyT (e.subD (hrsub hq)),
    fun _ hq f => e.weightedResolvent_ae (hrsub hq) f,?_⟩
  intro hc
  refine ⟨d.physicalH_selfadjoint hc,?_⟩
  intro q hq hqi
  have hW := d.W_upper_ne hc hy.le hyT (e.subD (hrsub hq)) hqi (hpos hq)
  exact ⟨hW,fun hz => e.agree_full_Hilbert hc hy.le hyT (hrsub hq) hqi (hpos hq).le hz hW⟩

end M15.Normalized.ComplexGeometry
