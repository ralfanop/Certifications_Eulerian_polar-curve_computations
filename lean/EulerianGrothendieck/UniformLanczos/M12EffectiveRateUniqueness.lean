import UniformLanczos.M12FiniteRateDescent

set_option maxHeartbeats 12000000
noncomputable section
open Set Finset Filter MeasureTheory
open scoped Topology
open UniformLanczos.Theorem516Contract20261205
open UniformLanczos.ActualFormalJacobiJets20261204
open UniformLanczos.Theorem59 UniformLanczos.Rate514ConcreteBridge
open UniformLanczos.M12FiniteRateDescent
namespace UniformLanczos.M12EffectiveRateUniqueness

def gridIndex (a : ℝ) (M : ℕ) : ℕ := ⌊(M:ℝ)*a⌋₊
def grid (a : ℝ) (M : ℕ) : ℝ := (gridIndex a M:ℝ)/(M:ℝ)

theorem grid_dist (a : ℝ) (ha : 0<a) (M : ℕ) (hM : 0<M) :
    dist (grid a M) a ≤ 1/(M:ℝ) := by
  have hm : 0<(M:ℝ) := by exact_mod_cast hM
  have hfloor : (gridIndex a M:ℝ) ≤ (M:ℝ)*a :=
    Nat.floor_le (mul_nonneg hm.le ha.le)
  have hlt : (M:ℝ)*a < (gridIndex a M:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : grid a M ≤ a := (div_le_iff₀ hm).2 (by linarith)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu)]
  have he : -(grid a M-a) = ((M:ℝ)*a-(gridIndex a M:ℝ))/(M:ℝ) := by
    unfold grid
    field_simp
    <;> ring
  rw [he]
  exact div_le_div_of_nonneg_right (by linarith) hm.le

theorem grid_tendsto (a : ℝ) (ha : 0<a) :
    Tendsto (grid a) atTop (𝓝 a) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨K,hK⟩ := exists_nat_gt (1/e)
  refine ⟨max K 1,?_⟩
  intro M hM
  have hM1 : 1≤M := (le_max_right _ _).trans hM
  have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hKM : (K:ℝ)≤(M:ℝ) := by exact_mod_cast ((le_max_left K 1).trans hM)
  have hinv : 1/(M:ℝ)<e := (div_lt_iff₀ hm).2 (by
    have h := (div_lt_iff₀ he).mp (hK.trans_le hKM)
    nlinarith)
  exact (grid_dist a ha M (by omega)).trans_lt hinv

/-- Uniqueness belongs to the actual expansion, independently of the
choice of complex contour or of a formal representation of the coefficients. -/
theorem effective_rate_unique (N : ℕ) (b c : Profiles)
    (hb : ∀ q<N, ContinuousOn (b q) (Set.Ioi (0:ℝ)))
    (hc : ∀ q<N, ContinuousOn (c q) (Set.Ioi (0:ℝ)))
    (hrb : FiniteRate b N) (hrc : FiniteRate c N) :
    ∀ q<N, EqOn (b q) (c q) (Set.Ioi (0:ℝ)) := by
  induction N with
  | zero => intro q hq; omega
  | succ N ih =>
    have hprev := ih (fun q hq => hb q (by omega)) (fun q hq => hc q (by omega))
      (finite_rate_drop_one b N hrb (hb N (by omega)))
      (finite_rate_drop_one c N hrc (hc N (by omega)))
    intro q hq
    by_cases hq' : q<N
    · exact hprev q hq'
    have hqN : q=N := by omega
    subst q
    intro a ha
    have hap : 0<a := ha
    let S := Icc (a/2) (a+1)
    have hS : IsCompact S := isCompact_Icc
    have hpos : S ⊆ Set.Ioi (0:ℝ) := fun x hx => by
      have h : a/2≤x := hx.1
      exact show 0<x by linarith
    obtain ⟨C,hC,Mb,hMb,eb⟩ := hrb S hS hpos
    obtain ⟨D,hD,Mc,hMc,ec⟩ := hrc S hS hpos
    have hgrid := grid_tendsto a hap
    have hSnh : S ∈ 𝓝 a := by
      apply Filter.mem_of_superset (Ioo_mem_nhds (show a/2<a by linarith) (show a<a+1 by linarith))
      exact Ioo_subset_Icc_self
    have hmem : ∀ᶠ M : ℕ in atTop, grid a M ∈ S := hgrid.eventually hSnh
    have hbound : ∀ᶠ M : ℕ in atTop,
        |b N (grid a M)-c N (grid a M)| ≤ (C+D)/(M:ℝ) := by
      filter_upwards [hmem, eventually_ge_atTop (max Mb Mc)] with M hM hlarge
      have hmb : Mb≤M := (le_max_left _ _).trans hlarge
      have hmc : Mc≤M := (le_max_right _ _).trans hlarge
      have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
      let x := grid a M
      have hx : x ∈ Set.Ioi (0:ℝ) := hpos hM
      have hs : (∑ k∈range N,b k x/(M:ℝ)^k) =
          ∑ k∈range N,c k x/(M:ℝ)^k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hprev k (Finset.mem_range.mp hk) hx]
      have e₁ := eb M (gridIndex a M) hmb hM
      have e₂ := ec M (gridIndex a M) hmc hM
      change |Real.sqrt (betaM M (gridIndex a M))/(M:ℝ) -
        ∑ k∈range (N+1),b k x/(M:ℝ)^k|≤_ at e₁
      change |Real.sqrt (betaM M (gridIndex a M))/(M:ℝ) -
        ∑ k∈range (N+1),c k x/(M:ℝ)^k|≤_ at e₂
      rw [Finset.sum_range_succ,hs] at e₁
      rw [Finset.sum_range_succ] at e₂
      have hdiff : |(b N x-c N x)/(M:ℝ)^N| ≤ (C+D)/(M:ℝ)^(N+1) := by
        calc
          _ = |(Real.sqrt (betaM M (gridIndex a M))/(M:ℝ) -
            ((∑ k∈range N,c k x/(M:ℝ)^k)+c N x/(M:ℝ)^N)) -
            (Real.sqrt (betaM M (gridIndex a M))/(M:ℝ) -
            ((∑ k∈range N,c k x/(M:ℝ)^k)+b N x/(M:ℝ)^N))| := by
              congr 1
              rw [sub_div]
              ring
          _ ≤ _ := (abs_sub_le _ 0 _).trans (by
            rw [sub_zero,zero_sub,abs_neg,add_comm C D,add_div]
            exact add_le_add e₂ e₁)
      rw [abs_div,abs_of_nonneg (pow_nonneg hm.le _)] at hdiff
      have hh := (div_le_iff₀ (pow_pos hm N)).mp hdiff
      have he : (C+D)/(M:ℝ)^(N+1)*(M:ℝ)^N=(C+D)/(M:ℝ) := by
        rw [pow_succ]
        field_simp
      exact hh.trans_eq he
    have hcb := (hb N (by omega)).continuousAt (isOpen_Ioi.mem_nhds ha)
    have hcc := (hc N (by omega)).continuousAt (isOpen_Ioi.mem_nhds ha)
    have hlim : Tendsto (fun M : ℕ => b N (grid a M)-c N (grid a M))
        atTop (𝓝 (b N a-c N a)) :=
      (hcb.tendsto.comp hgrid).sub (hcc.tendsto.comp hgrid)
    have hz : Tendsto (fun M : ℕ => b N (grid a M)-c N (grid a M))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro e he
      obtain ⟨K,hK⟩ := exists_nat_gt ((C+D)/e)
      obtain ⟨M0,h0⟩ := eventually_atTop.1 hbound
      refine ⟨max (max M0 K) 1,?_⟩
      intro M hM
      have hM0 : M0≤M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
      have hKM : K≤M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
      have hM1 : 1≤M := (le_max_right _ _).trans hM
      have hm : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
      have hKr : (K:ℝ)≤(M:ℝ) := by exact_mod_cast hKM
      have hinv : (C+D)/(M:ℝ)<e :=
        (div_lt_iff₀ hm).2 (by
          have h := (div_lt_iff₀ he).mp (hK.trans_le hKr)
          nlinarith)
      rw [Real.dist_eq,sub_zero]
      exact (h0 M hM0).trans_lt hinv
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim hz)

/-- Author-approved revised target. Existence still requires the literal
canonical profile, genuine sums and exact recursion, and the same rate
at every finite order. Uniqueness concerns every continuous family
giving the actual rate, not arbitrary formal solutions of the recursion. -/
def RevisedStatement : Prop :=
  ∀ N : ℕ, 0<N →
    ∃ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
      ProfileConditions b f γ N ∧ FiniteRate b N ∧
      (∀ c : Profiles, (∀ q<N, ContinuousOn (c q) (Set.Ioi (0:ℝ))) →
        FiniteRate c N → ∀ q<N, EqOn (b q) (c q) (Set.Ioi (0:ℝ)))

theorem revised_from_existence
    (h : ∀ N : ℕ, 0<N →
      ∃ (b : Profiles) (f : ℕ → ℂ → ℂ) (γ : ℝ → ℝ → ℂ),
        ProfileConditions b f γ N ∧ FiniteRate b N) : RevisedStatement := by
  intro N hN
  obtain ⟨b,f,γ,hb,hr⟩ := h N hN
  refine ⟨b,f,γ,hb,hr,?_⟩
  intro c hc hrc
  exact effective_rate_unique N b c (fun q hq => (hb.1 q hq).continuousOn) hc hr hrc

end UniformLanczos.M12EffectiveRateUniqueness
#print axioms UniformLanczos.M12EffectiveRateUniqueness.grid_dist
#print axioms UniformLanczos.M12EffectiveRateUniqueness.grid_tendsto
#print axioms UniformLanczos.M12EffectiveRateUniqueness.effective_rate_unique
#print axioms UniformLanczos.M12EffectiveRateUniqueness.revised_from_existence
