import Mathlib
import Manuscript15.FiniteIntervalBridge

noncomputable section
open Finset Filter Set
open scoped Topology
open Manuscript15.FiniteIntervalBridge

namespace Manuscript15.MachinGrid

def atanPartial (q m : ℕ) : ℚ :=
  ∑ k ∈ range m, (-1:ℚ)^k/((2*k+1:ℕ):ℚ)/(q:ℚ)^(2*k+1)

def term (q : ℕ) (k : ℕ) : ℝ :=
  (1/(q:ℝ))^(2*k+1)/((2*k+1:ℕ):ℝ)

theorem term_antitone (q : ℕ) (hq : 1<q) : Antitone (term q) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hx : 0≤1/(q:ℝ) := by positivity
  have hx1 : 1/(q:ℝ)≤1 := by
    apply (div_le_one (by positivity)).2
    linarith
  apply antitone_nat_of_succ_le
  intro k
  unfold term
  have hpow : (1/(q:ℝ))^(2*(k+1)+1)≤(1/(q:ℝ))^(2*k+1) :=
    pow_le_pow_of_le_one hx hx1 (by omega)
  have hd : ((2*k+1:ℕ):ℝ)≤((2*(k+1)+1:ℕ):ℝ) := by exact_mod_cast (show 2*k+1≤2*(k+1)+1 by omega)
  exact (div_le_div_of_nonneg_right hpow (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hd)

theorem term_summable (q : ℕ) (hq : 1<q) : Summable (term q) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hx : 0≤1/(q:ℝ) := by positivity
  have hx1 : 1/(q:ℝ)<1 := (div_lt_one (by positivity)).2 hq'
  apply Summable.of_nonneg_of_le (fun k => by unfold term; positivity) _ (summable_geometric_of_lt_one hx hx1)
  intro k
  unfold term
  have hd : (1:ℝ)≤((2*k+1:ℕ):ℝ) := by exact_mod_cast (show 1≤2*k+1 by omega)
  calc
    _ ≤ (1/(q:ℝ))^(2*k+1) := (div_le_self (by positivity) hd)
    _ ≤ _ := pow_le_pow_of_le_one hx hx1.le (by omega)

theorem partial_cast (q m : ℕ) :
    (atanPartial q m:ℝ) = ∑ k ∈ range m, (-1:ℝ)^k*term q k := by
  unfold atanPartial term
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [div_pow,one_pow]
  ring

/-- The actual rational endpoints used in the existing 100-term Machin certificate. -/
theorem arctan_bounds (q : ℕ) (hq : 1<q) :
    (atanPartial q 100:ℝ) ≤ Real.arctan (1/(q:ℝ)) ∧
      Real.arctan (1/(q:ℝ)) ≤ (atanPartial q 101:ℝ) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have hx : ‖1/(q:ℝ)‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).2 hq'
  have hs := Real.hasSum_arctan hx
  have he : (fun k : ℕ => (-1:ℝ)^k*(1/(q:ℝ))^(2*k+1)/((2*k+1:ℕ):ℝ)) =
      (fun k : ℕ => (-1:ℝ)^k*term q k) := by
    funext k
    unfold term
    ring
  rw [he] at hs
  have ht := (term_summable q hq).tendsto_alternating_series_tsum
  rw [hs.tsum_eq] at ht
  rw [partial_cast,partial_cast]
  exact ⟨(term_antitone q hq).alternating_series_le_tendsto ht 50,
    (term_antitone q hq).tendsto_le_alternating_series ht 50⟩

def piLo : ℚ := 16*atanPartial 5 100-4*atanPartial 239 101
def piHi : ℚ := 16*atanPartial 5 101-4*atanPartial 239 100

theorem pi_enclosure : (piLo:ℝ)≤Real.pi ∧ Real.pi≤(piHi:ℝ) := by
  have h5 := arctan_bounds 5 (by norm_num)
  have h239 := arctan_bounds 239 (by norm_num)
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num [one_div] at h5 h239
  unfold piLo piHi
  push_cast
  constructor <;> linarith

/-- Eulerian recurrence in the exact zero-based descent convention. -/
def row : ℕ → List ℕ
  | 0 => [1]
  | n+1 => (List.range (n+1)).map fun k =>
      (k+1)*((row n)[k]?.getD 0) +
      (n+1-k)*(if k=0 then 0 else ((row n)[k-1]?.getD 0))

def E (n k : ℕ) : ℕ := ((row n)[k]?).getD 0

theorem row_recurrence (n k : ℕ) (hk : k<n+1) :
    E (n+1) k = (k+1)*E n k+(n+1-k)*(if k=0 then 0 else E n (k-1)) := by
  unfold E
  simp [row,List.getElem?_map,List.getElem?_range,hk]

theorem row_size (n : ℕ) : (row (n+1)).length=n+1 := by
  simp [row]

def centralDiff (n : ℕ) : ℕ :=
  if n%2=1 then E n (n/2)-E n (n/2-1)
  else E n (n/2-1)-E n (n/2-2)

def r (n : ℕ) : ℚ :=
  radicand n (centralDiff n) (if n%2=1 then 216 else 864)

def S : ℕ := 10^120

/-- Any checked integer endpoints give true slope bounds using the exact Machin enclosure. -/
theorem grid_sound (n L H : ℕ)
    (hl : (L:ℚ)^2≤r n*piLo*(S:ℚ)^2)
    (hh : r n*piHi*(S:ℚ)^2≤(H:ℚ)^2) :
    ((L:ℚ)/(S:ℚ):ℝ)≤normalized (r n) ∧
      normalized (r n)≤((H:ℚ)/(S:ℚ):ℝ) := by
  have hg := square_grid (r n) piLo piHi L H S (by norm_num [S]) hl hh
  have he := normalized_enclosure (r n) piLo piHi ((L:ℚ)/(S:ℚ)) ((H:ℚ)/(S:ℚ))
  have hr : 0 ≤ r n := by unfold r radicand; positivity
  have h := he hr (by positivity) (by positivity) pi_enclosure hg.1 hg.2
  simpa only [Rat.cast_div] using h

end Manuscript15.MachinGrid

#print axioms Manuscript15.MachinGrid.term_antitone
#print axioms Manuscript15.MachinGrid.term_summable
#print axioms Manuscript15.MachinGrid.partial_cast
#print axioms Manuscript15.MachinGrid.arctan_bounds
#print axioms Manuscript15.MachinGrid.pi_enclosure
#print axioms Manuscript15.MachinGrid.row_recurrence
#print axioms Manuscript15.MachinGrid.row_size
#print axioms Manuscript15.MachinGrid.grid_sound
