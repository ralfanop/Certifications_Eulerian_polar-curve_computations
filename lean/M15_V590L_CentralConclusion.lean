import M15_V590L_CompactGreen

/-! Combined conclusion for the concrete Eulerian family on actual
spectral disks crossing the real axis. -/
noncomputable section
set_option maxHeartbeats 700000
open Set Complex Filter Topology
namespace M15.Normalized.ComplexGeometry
open M15.SpatialContinuation
open M15.Jost522.Fredholm M15.Jost522.Fredholm.ComplexWave

theorem central_meromorphic_disk {k : ℝ} (hk : 0 < k) {n : ℕ} (hn : 0 < n) (c : ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∃ a b B ε : ℝ, 0 < ε ∧ ∃ d : CentralData k n c a b B (Metric.ball (p:ℂ) ε),
      (∃ qp ∈ Metric.ball (p:ℂ) ε, ∃ qm ∈ Metric.ball (p:ℂ) ε, 0 < qp.im ∧ qm.im < 0) ∧
      (∀ q ∈ Metric.ball (p:ℂ) ε, q ∈ upperHalf → 0 ≤ q.re →
        d.W q = frequencyWronskian d.generator.scatteringProfile 1 c q) ∧
      (∀ q ∈ Metric.ball (p:ℂ) ε, ¬ ∀ᶠ w in 𝓝 q, d.W w=0) ∧
      (∀ x y : ℝ, MeromorphicOn (d.green x y) (Metric.ball (p:ℂ) ε)) ∧
      (∀ T : ℝ, 0 ≤ T → MeromorphicOn (d.cutoffResolvent T) (Metric.ball (p:ℂ) ε)) ∧
      (∀ q ∈ Metric.ball (p:ℂ) ε, d.W q=0 ↔ ∃ x : ℝ, ∃ m : ℕ, localPole (d.green x x) q m) := by
  obtain ⟨a,b,B,ε,hε,d,hy,hyT⟩ := central_disk_exists hk hn c hp
  refine ⟨a,b,B,ε,hε,d,disk_has_upper_lower hε,
    fun _ hq hu hr => d.W_upper_agrees hy.le hyT hq hu hr,
    fun _ hq => d.W_disk_no_zero_germ hp hε hy.le hyT hq,
    d.green_meromorphic,fun _ hT => d.cutoffResolvent_meromorphic hT,?_⟩
  intro q hq
  constructor
  · intro h
    exact d.green_mode_pole hq (d.W_disk_no_zero_germ hp hε hy.le hyT hq) ((d.W_mode_iff hq).mp h)
  · rintro ⟨x,m,hm⟩
    exact (d.W_mode_iff hq).mpr (d.green_pole_mode hq hm)

theorem normalized_central_meromorphic_disk {n : ℕ} (hn : 0 < n) (c : ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∃ a b B ε : ℝ, 0 < ε ∧ ∃ d : CentralData (scale n) n c a b B (Metric.ball (p:ℂ) ε),
      (∀ T : ℝ, 0 ≤ T → MeromorphicOn (d.cutoffResolvent T) (Metric.ball (p:ℂ) ε)) ∧
      (∀ q ∈ Metric.ball (p:ℂ) ε, d.W q=0 ↔ ∃ x : ℝ, ∃ m : ℕ, localPole (d.green x x) q m) := by
  obtain ⟨a,b,B,ε,hε,d,_,_,_,_,hO,hP⟩ := central_meromorphic_disk (scale_pos hn) hn c hp
  exact ⟨a,b,B,ε,hε,d,hO,hP⟩

theorem original_central_meromorphic_disk {n : ℕ} (hn : 0 < n) (c : ℂ)
    {p : ℝ} (hp : 0 < p) :
    ∃ a b B ε : ℝ, 0 < ε ∧ ∃ d : CentralData (1/2) n c a b B (Metric.ball (p:ℂ) ε),
      (∀ T : ℝ, 0 ≤ T → MeromorphicOn (d.cutoffResolvent T) (Metric.ball (p:ℂ) ε)) ∧
      (∀ q ∈ Metric.ball (p:ℂ) ε, d.W q=0 ↔ ∃ x : ℝ, ∃ m : ℕ, localPole (d.green x x) q m) := by
  obtain ⟨a,b,B,ε,hε,d,_,_,_,_,hO,hP⟩ := central_meromorphic_disk (by norm_num : 0 < (1/2:ℝ)) hn c hp
  exact ⟨a,b,B,ε,hε,d,hO,hP⟩

end M15.Normalized.ComplexGeometry
