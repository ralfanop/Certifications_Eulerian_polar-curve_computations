import M15_V607I_GlobalTransferAudit

/-! A countable diagonal selection upgrades simultaneous fixed-sheet
estimates to genuine joint estimates on a growing sheet window. No
claim of an explicit growth rate or a common radius for all integers
is made. The selection can accommodate every finite list of tests and
every countable set of truncation orders. -/
noncomputable section
set_option maxHeartbeats 1300000
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
open Set Filter Topology
open scoped Topology
namespace M15.Threshold

def sheetBox (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

theorem mem_sheetBox {N : ℕ} {j : ℤ} : j ∈ sheetBox N ↔ j.natAbs ≤ N := by
  rw [sheetBox,Finset.mem_Icc,← abs_le]
  change |j|≤(N:ℤ) ↔ j.natAbs≤N
  rw [Int.abs_eq_natAbs]
  omega

theorem sheetBox_mono : Monotone sheetBox := by
  intro m n h j hj
  exact mem_sheetBox.mpr ((mem_sheetBox.mp hj).trans h)

def decreasingRadii (a : ℕ→ℝ) : ℕ→ℝ
  | 0 => min (a 0) 1
  | m+1 => min (a (m+1)) (min (decreasingRadii a m/2) (1/((m:ℝ)+2)))

theorem decreasingRadii_pos (a : ℕ→ℝ) (ha : ∀ m, 0<a m) (m : ℕ) :
    0<decreasingRadii a m := by
  induction m with
  | zero => simp [decreasingRadii,ha]
  | succ m ih => exact lt_min (ha _) (lt_min (by positivity) (by positivity))

theorem decreasingRadii_le (a : ℕ→ℝ) (m : ℕ) : decreasingRadii a m≤a m := by
  cases m <;> exact min_le_left _ _

theorem decreasingRadii_anti (a : ℕ→ℝ) (ha : ∀ m, 0<a m) :
    StrictAnti (decreasingRadii a) := by
  apply strictAnti_nat_of_succ_lt
  intro m
  exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt
    (by linarith [decreasingRadii_pos a ha m])

theorem decreasingRadii_le_inv (a : ℕ→ℝ) (m : ℕ) :
    decreasingRadii a m≤1/((m:ℝ)+1) := by
  cases m with
  | zero => simpa [decreasingRadii] using min_le_right (a 0) (1:ℝ)
  | succ m =>
    change min (a (m+1)) (min (decreasingRadii a m/2) (1/((m:ℝ)+2))) ≤ _
    rw [Nat.cast_succ,show (m:ℝ)+1+1=(m:ℝ)+2 by ring]
    exact (min_le_right _ _).trans (min_le_right _ _)

theorem decreasingRadii_limit (a : ℕ→ℝ) (ha : ∀ m, 0<a m) :
    Tendsto (decreasingRadii a) atTop (𝓝 0) :=
  squeeze_zero (fun m => (decreasingRadii_pos a ha m).le) (decreasingRadii_le_inv a)
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem finite_order_pair_eventually (P : ℕ→ℤ→ℤ→ℝ→Prop)
    (h : ∀ m i j, ∀ᶠ r in 𝓝[>] (0:ℝ), P m i j r) (N : ℕ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ m≤N, ∀ i∈sheetBox N, ∀ j∈sheetBox N, P m i j r := by
  have hh := finite_eventually_uniform (Finset.range (N+1))
    (fun m r => ∀ i∈sheetBox N, ∀ j∈sheetBox N, P m i j r)
    (fun m _ => finite_eventually_uniform (sheetBox N)
      (fun i r => ∀ j∈sheetBox N, P m i j r)
      (fun i _ => finite_eventually_uniform (sheetBox N) (fun j r => P m i j r) (fun j _ => h m i j)))
  filter_upwards [hh] with r hr
  exact fun m hm i hi j hj => hr m (Finset.mem_range.mpr (by omega)) i hi j hj

theorem joint_sheet_radii (P : ℕ→ℤ→ℤ→ℝ→Prop)
    (h : ∀ m i j, ∀ᶠ r in 𝓝[>] (0:ℝ), P m i j r) :
    ∃ ρ : ℕ→ℝ, (∀ N, 0<ρ N) ∧ StrictAnti ρ ∧ Tendsto ρ atTop (𝓝 0) ∧
      ∀ N r, 0<r → r<ρ N → ∀ m≤N, ∀ i∈sheetBox N, ∀ j∈sheetBox N, P m i j r := by
  have hh (N : ℕ) : ∃ δ : ℝ, 0<δ ∧
      ∀ r : ℝ, 0<r → r<δ → ∀ m≤N, ∀ i∈sheetBox N, ∀ j∈sheetBox N, P m i j r := by
    obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (finite_order_pair_eventually P h N)
    exact ⟨δ,hδ,fun r hr hrd => hsub ⟨hr,hrd⟩⟩
  choose a ha hp using hh
  refine ⟨decreasingRadii a,decreasingRadii_pos a ha,decreasingRadii_anti a ha,decreasingRadii_limit a ha,?_⟩
  intro N r hr hrd
  exact hp N r hr (hrd.trans_le (decreasingRadii_le a N))

def sheetWindow (ρ : ℕ→ℝ) (r : ℝ) : ℕ := by
  classical
  exact Nat.findGreatest (fun N => r<ρ N) ⌊1/r⌋₊

theorem sheetWindow_valid {ρ : ℕ→ℝ} {r : ℝ} (hr : r<ρ 0) :
    r<ρ (sheetWindow ρ r) := by
  classical
  exact Nat.findGreatest_spec (P:=fun N => r<ρ N) (Nat.zero_le _) hr

theorem sheetWindow_tendsto (ρ : ℕ→ℝ) (hρ : ∀ N, 0<ρ N) :
    Tendsto (sheetWindow ρ) (𝓝[>] (0:ℝ)) atTop := by
  classical
  apply tendsto_atTop.mpr
  intro N
  have hrad : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), r<ρ N :=
    (eventually_lt_nhds (hρ N)).filter_mono nhdsWithin_le_nhds
  have hinv := tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (N:ℝ))
  filter_upwards [hrad,hinv,self_mem_nhdsWithin] with r h1 h2 hr
  exact Nat.le_findGreatest
    ((Nat.le_floor_iff (one_div_nonneg.mpr (show 0<r from hr).le)).mpr (by simpa [one_div] using h2)) h1

theorem joint_growing_sheet_window (P : ℕ→ℤ→ℤ→ℝ→Prop)
    (h : ∀ m i j, ∀ᶠ r in 𝓝[>] (0:ℝ), P m i j r) :
    ∃ W : ℝ→ℕ, Tendsto W (𝓝[>] (0:ℝ)) atTop ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ m≤W r, ∀ i∈sheetBox (W r), ∀ j∈sheetBox (W r), P m i j r := by
  obtain ⟨ρ,hρ,_,_,h⟩ := joint_sheet_radii P h
  refine ⟨sheetWindow ρ,sheetWindow_tendsto ρ hρ,?_⟩
  filter_upwards [(eventually_lt_nhds (hρ 0)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with r hr hr0
  exact h _ r hr0 (sheetWindow_valid hr)

end M15.Threshold
