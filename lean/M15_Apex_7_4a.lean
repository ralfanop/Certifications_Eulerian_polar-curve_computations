import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
Eulerian Wormholes, M15. Proposition 7.4a (504-page version, pp. 100–101).
Main geometric theorem: M15.Apex.proposition_7_4a.
Comparison with the manuscript notation: M15.Apex.Text.semantic_7_4a.
Lean 4.19.0 and mathlib v4.19.0.
-/

/-! M15 (24), (25), (433), (446c). The second argument of E is one-based. -/
noncomputable section
namespace M15.Apex

def E : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, k => if k = 1 then 1 else 0
  | n+2, k => k * E (n+1) k + (n+3-k) * E (n+1) (k-1)

theorem rec433 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    E (n+1) k = k * E n k + (n+2-k) * E n (k-1) := by
  cases n with
  | zero => omega
  | succ m => rw [E]

@[simp] theorem zeroCol (n : ℕ) : E n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n = 0
    · subst n; rfl
    simp [rec433 (show 1 ≤ n by omega), ih]

theorem outside (n k : ℕ) (hk : n < k) : E n k = 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simp [E, show k ≠ 1 by omega]
    rw [rec433 (by omega), ih k (by omega), ih (k-1) (by omega)]
    simp

theorem edge {n : ℕ} (hn : 1 ≤ n) : E n 1 = 1 := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => simp [rec433 hn, ih]

theorem reflect {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n+1) :
    E n (n+1-k) = E n k := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => interval_cases k <;> rfl
  | succ n hn ih =>
    by_cases h : k = 0
    · subst k; rw [zeroCol, outside _ _ (by omega)]
    by_cases u : k = n+2
    · subst k; rw [outside (n+1) (n+2) (by omega), Nat.sub_self, zeroCol]
    rw [rec433 hn, rec433 hn,
        show n+1+1-k = n+1-(k-1) by omega, ih (by omega),
        show n+2-(n+1-(k-1)) = k by omega,
        show n+1-(k-1)-1 = n+1-k by omega, ih (by omega),
        show n+1-(k-1) = n+2-k by omega, add_comm]

theorem rowSum {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n+1), E n k = n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    simp_rw [rec433 hn]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, outside n (n+1) (by omega),
      mul_zero, add_zero, Finset.sum_range_succ' (fun k => (n+2-k)*E n (k-1)),
      Nat.sub_zero, zeroCol, mul_zero, add_zero, ← Finset.sum_add_distrib,
      Nat.factorial_succ, ← ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.add_sub_cancel, ← add_mul]
    have := Finset.mem_range.mp hk
    rw [show k+(n+2-(k+1))=n+1 by omega]

theorem rising {n k : ℕ} (hn : 1 ≤ n) (hk : 2*k ≤ n) : E n k ≤ E n (k+1) := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => have : k = 0 := by omega
            subst k; simp
  | succ n hn ih =>
    by_cases hz : k = 0
    · subst k; simp
    by_cases he : 2*k = n+1
    · have h := reflect (n := n+1) (k := k) (by omega) (by omega)
      rw [show n+1+1-k=k+1 by omega] at h
      exact h.ge
    rw [rec433 hn, rec433 hn, Nat.add_sub_cancel]
    calc
      _ ≤ k * E n k + (n+2-k)*E n k :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (by
          have h := ih (k:=k-1) (by omega)
          rwa [Nat.sub_add_cancel (by omega)] at h)) _
      _ = (k+1)*E n k + (n+2-(k+1))*E n k := by
        rw [← add_mul, ← add_mul, show k+(n+2-k)=k+1+(n+2-(k+1)) by omega]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (ih (by omega))) _

theorem upTo {n i j : ℕ} (hn : 1 ≤ n) (h : i ≤ j) (hj : 2*j ≤ n+1) :
    E n i ≤ E n j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (rising hn (by omega))

theorem band {n k i : ℕ} (hn : 1 ≤ n) (l : k ≤ i) (r : i+k ≤ n+1) :
    E n k ≤ E n i := by
  by_cases h : 2*i ≤ n+1
  · exact upTo hn l h
  rw [← reflect (k:=i) hn (by omega)]
  exact upTo hn (by omega) (by omega)

theorem block {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (h : 2*k ≤ n+1) :
    (n+2-2*k)*E n k ≤ n.factorial := by
  let s := Finset.Icc k (n+1-k)
  have hsub : s ⊆ Finset.range (n+1) := by
    intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  have hc : s.card = n+2-2*k := by rw [Nat.card_Icc]; omega
  calc
    _ = ∑ _j ∈ s, E n k := by rw [Finset.sum_const, hc, smul_eq_mul]
    _ ≤ ∑ j ∈ s, E n j := Finset.sum_le_sum fun j hj => by
      have := Finset.mem_Icc.mp hj
      exact band hn this.1 (by omega)
    _ ≤ _ := by
      rw [← rowSum hn]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

def p (n k : ℕ) : ℝ := (E n k : ℝ) / n.factorial
def x (n k : ℕ) : ℝ := (k : ℝ) / (n+1 : ℝ)
def vertex (n k : ℕ) : ℝ × ℝ := (x n k, p n k)

end M15.Apex
end

/-! Vertex bounds in Proposition 7.4a, including the exceptional endpoints. -/
noncomputable section
namespace M15.Apex

def a (N : ℕ) : ℝ := 1 / (N+1 : ℝ)
def b (N : ℕ) : ℝ := 1 / (N.factorial : ℝ)
def L (N : ℕ) (z : ℝ) : ℝ := 4 * (((N : ℝ)+1)*z-1) / (3*(N-1 : ℝ))

theorem facPos (n : ℕ) : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n

theorem bottom {n N k : ℕ} (hn : 3 ≤ n) (hnN : n ≤ N) (h : 1 ≤ k) (u : k ≤ n) :
    b N ≤ p n k := by
  have hE := band (n:=n) (k:=1) (i:=k) (by omega) h (by omega)
  rw [edge (by omega)] at hE
  exact div_le_div₀ (by positivity) (by exact_mod_cast hE) (facPos n)
    (by exact_mod_cast Nat.factorial_le hnN)

theorem halfX {n k : ℕ} (hk : 2*k ≤ n+1) : x n k ≤ 1/2 := by
  unfold x
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : 2*(k:ℝ) ≤ n+1 := by exact_mod_cast hk
  linarith

theorem lowerX {n N k : ℕ} (hnN : n ≤ N) (hk : 1 ≤ k) : a N ≤ x n k := by
  unfold a x
  exact div_le_div₀ (by positivity) (by exact_mod_cast hk) (by positivity)
    (by exact_mod_cast Nat.add_le_add_right hnN 1)

theorem monoLine {m N : ℕ} {z : ℝ} (hm : 2 ≤ m) (h : m ≤ N) (hz : z ≤ 1/2) :
    L m z ≤ L N z := by
  have hm' : 2 ≤ (m:ℝ) := by exact_mod_cast hm
  have h' : (m:ℝ) ≤ N := by exact_mod_cast h
  unfold L
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1-2*z by linarith)]

/-- Full inequality chain in (446e), for every permitted N, n and k. -/
theorem eq446e {n N k : ℕ} (hn : 6 ≤ n) (hu : n ≤ N) (hk : 2 ≤ k) (ht : 2*k ≤ n) :
    p n k ≤ 1 / ((n:ℝ)+2-2*k) ∧
    1 / ((n:ℝ)+2-2*k) < 4*((k:ℝ)-1)/(3*(n-1:ℝ)) ∧
    4*((k:ℝ)-1)/(3*(n-1:ℝ)) = L n (x n k) ∧ L n (x n k) ≤ L N (x n k) := by
  have hn' : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht' : 2*(k:ℝ) ≤ n := by exact_mod_cast ht
  have hx : (↑(n+2-2*k) : ℝ)*(E n k:ℝ) ≤ (n.factorial:ℝ) := by
    exact_mod_cast block (k:=k) (n:=n) (by omega) (by omega) (by omega)
  rw [Nat.cast_sub (by omega)] at hx
  push_cast at hx
  refine ⟨?_,?_,?_,monoLine (by omega) hu (halfX (by omega))⟩
  · rw [p, div_le_div_iff₀ (facPos n) (by linarith)]
    linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr ht')]
  · unfold L x
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ)+1 ≠ 0)]

theorem endFac {n : ℕ} (hn : 6 ≤ n) : 3*n*(n+1) < 4*n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h : n+2 ≤ n*(n+1) := by nlinarith
    calc
      _ ≤ (n+1)*(3*n*(n+1)) := by
        nlinarith [Nat.mul_le_mul_left (3*(n+1)) h]
      _ < (n+1)*(4*n.factorial) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = _ := by ring

theorem endBound {n : ℕ} (hn : 6 ≤ n) : p n 1 < L (n+1) (x n 1) := by
  have h : 3*(n:ℝ)*(n+1) < 4*n.factorial := by exact_mod_cast endFac hn
  have hp : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [p, edge (by omega), Nat.cast_one]
  calc
    _ < 4 / (3*(n:ℝ)*(n+1)) := by
      rw [div_lt_div_iff₀ (facPos n) (by positivity)]
      linarith
    _ = L (n+1) (x n 1) := by
      unfold L x
      push_cast
      rw [add_sub_cancel_right]
      field_simp
      ring

theorem centralBound {m : ℕ} (hm : 1 ≤ m) :
    p (2*m+1) (m+1) ≤ 2/3 := by
  have h1 : 1 ≤ 2*m := by omega
  have h := block (n:=2*m) (k:=m) h1 hm (by omega)
  rw [show 2*m+2-2*m=2 by omega] at h
  have he := reflect (n:=2*m) (k:=m) h1 (by omega)
  rw [show 2*m+1-m=m+1 by omega] at he
  have hE : E (2*m+1) (m+1) = 2*(m+1)*E (2*m) m := by
    rw [rec433 h1, he, Nat.add_sub_cancel, show 2*m+2-(m+1)=m+1 by omega]
    ring
  have hi : 3*E (2*m+1) (m+1) ≤ 2*(2*m+1).factorial := by
    rw [hE, Nat.factorial_succ]
    nlinarith [Nat.mul_le_mul_left (2*(2*m+1)) h,
      Nat.mul_le_mul_right (E (2*m) m) (show 3*(2*(m+1)) ≤ 2*(2*m+1)*2 by omega)]
  rw [p, div_le_div_iff₀ (facPos _) (by norm_num), mul_comm _ (3:ℝ)]
  exact_mod_cast hi

theorem smallBound {n k : ℕ} (hn : 3 ≤ n) (hu : n ≤ 5)
    (hk : 1 ≤ k) (ht : 2*k ≤ n+1) : p n k ≤ L 6 (x n k) := by
  have : k ≤ 3 := by omega
  interval_cases n <;> interval_cases k <;>
    first | omega | norm_num [p, E, Nat.factorial, L, x]

theorem underLine {N n k : ℕ} (hN : 6 ≤ N) (hn : 3 ≤ n) (hu : n ≤ N)
    (hk : 1 ≤ k) (ht : 2*k ≤ n+1) :
    p n k = b N ∨ p n k ≤ L N (x n k) := by
  by_cases sm : n ≤ 5
  · exact Or.inr ((smallBound hn sm hk ht).trans (monoLine (by omega) hN (halfX ht)))
  by_cases e : k = 1
  · subst k
    by_cases h : n = N
    · subst n; left; rw [p, edge (by omega), Nat.cast_one, b]
    right
    exact (endBound (n:=n) (by omega)).le.trans (monoLine (by omega) (by omega) (halfX ht))
  right
  by_cases h : 2*k ≤ n
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := eq446e (by omega) hu (by omega) h
    exact h₁.trans (h₂.le.trans (h₃.le.trans h₄))
  have he : x n k = 1/2 := by
    have : 2*(k:ℝ) = n+1 := by exact_mod_cast (show 2*k=n+1 by omega)
    rw [x, div_eq_div_iff (by positivity) (by norm_num)]
    linarith
  have hL : L N (1/2) = 2/3 := by
    have : 6 ≤ (N:ℝ) := by exact_mod_cast hN
    rw [L, div_eq_div_iff (by linarith) (by norm_num)]
    ring
  rw [he, hL]
  convert centralBound (m:=k-1) (by omega) using 2 <;> omega

end M15.Apex
end

/-! Exact convex hull of the union of all closed edges, with equal coordinate scales. -/
noncomputable section
namespace M15.Apex
abbrev Plane := ℝ × ℝ

def profile (n : ℕ) : Set Plane :=
  {z | ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ z ∈ segment ℝ (vertex n k) (vertex n (k+1))}

def family (N : ℕ) : Set Plane :=
  {z | ∃ n : ℕ, 3 ≤ n ∧ n ≤ N ∧ z ∈ profile n}

def leftBase (N : ℕ) : Plane := (a N, b N)
def rightBase (N : ℕ) : Plane := (1-a N, b N)
def apex : Plane := (1/2, 2/3)
def corners (N : ℕ) : Set Plane := {leftBase N, apex, rightBase N}
def triangle (N : ℕ) : Set Plane := convexHull ℝ (corners N)

theorem vertex_mem {N n k : ℕ} (hn : 3 ≤ n) (hu : n ≤ N) (hk : 1 ≤ k) (ht : k ≤ n) :
    vertex n k ∈ family N := by
  refine ⟨n,hn,hu,?_⟩
  by_cases h : k < n
  · exact ⟨k,hk,h,left_mem_segment ℝ _ _⟩
  refine ⟨k-1,by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel hk]
  exact right_mem_segment ℝ _ _

theorem mirror {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    vertex n (n+1-k) = (1-x n k, p n k) := by
  unfold vertex x p
  rw [reflect hn (by omega), Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  congr 1
  field_simp

theorem corners_mem {N : ℕ} (hN : 6 ≤ N) : corners N ⊆ family N := by
  have l := vertex_mem (n:=N) (k:=1) (by omega) (le_refl N) le_rfl (by omega)
  have r := vertex_mem (n:=N) (k:=N+1-1) (by omega) (le_refl N) (by omega) (by omega)
  rw [mirror (by omega) (by omega)] at r
  have c := vertex_mem (n:=3) (k:=2) le_rfl (show 3 ≤ N by omega) (by decide) (by decide)
  have top : vertex 3 2 = apex := by norm_num [vertex, apex, x, p, E, Nat.factorial]
  rw [top] at c
  have ed : E N 1 = 1 := edge (by omega)
  intro z hz
  simp only [corners, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · simpa only [vertex, x, p, ed, Nat.cast_one, leftBase, a, b] using l
  · exact c
  · simpa only [x, p, ed, Nat.cast_one, rightBase, a, b] using r

theorem mix {S : Set Plane} (h : Convex ℝ S) {u v : Plane} (hu : u ∈ S) (hv : v ∈ S)
    {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    ((1-t)*u.1+t*v.1,(1-t)*u.2+t*v.2) ∈ S := by
  exact h hu hv (sub_nonneg.mpr h1) ht (by ring)

theorem vertical {S : Set Plane} (h : Convex ℝ S) {z d y w : ℝ}
    (hd : (z,d) ∈ S) (hw : (z,w) ∈ S) (l : d ≤ y) (r : y ≤ w) :
    (z,y) ∈ S := by
  rcases l.eq_or_lt with e | e
  · exact e ▸ hd
  have hpos : 0 < w-d := by linarith
  have o := mix h hd hw (div_nonneg (sub_nonneg.mpr l) hpos.le)
    ((div_le_iff₀ hpos).mpr (by linarith))
  dsimp only at o
  convert o using 2
  · ring
  · field_simp
    ring

theorem leftWidth {N : ℕ} (hN : 6 ≤ N) : a N < 1/2 := by
  have : 6 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [a, div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem lineParam {N : ℕ} (hN : 6 ≤ N) (z : ℝ) :
    L N z = ((z-a N)/(1/2-a N))*(2/3) := by
  have hu : 0 < 1/2-a N := sub_pos.mpr (leftWidth hN)
  have hn : 6 ≤ (N:ℝ) := by exact_mod_cast hN
  rw [← mul_div_right_comm, L, div_eq_div_iff (by linarith) hu.ne']
  unfold a
  field_simp
  ring

theorem side {N : ℕ} (hN : 6 ≤ N) {z y : ℝ} (ha : a N ≤ z) (hz : z ≤ 1/2)
    (lo : b N ≤ y) (up : y = b N ∨ y ≤ L N z) :
    (z,y) ∈ triangle N ∧ (1-z,y) ∈ triangle N := by
  have h : Convex ℝ (triangle N) := convex_convexHull _ _
  have l : (a N,b N) ∈ triangle N := subset_convexHull ℝ (corners N) (by simp [corners,leftBase])
  have r : (1-a N,b N) ∈ triangle N := subset_convexHull ℝ (corners N) (by simp [corners,rightBase])
  have c : ((1:ℝ)/2,(2:ℝ)/3) ∈ triangle N :=
    subset_convexHull ℝ (corners N) (by simp [corners,apex])
  have mid : ((1:ℝ)/2,b N) ∈ triangle N := by
    convert mix h l r (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) using 2 <;> ring
  let t := (z-a N)/(1/2-a N)
  have hw : 0 < 1/2-a N := sub_pos.mpr (leftWidth hN)
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hw.le
  have t1 : t ≤ 1 := (div_le_iff₀ hw).mpr (by linarith)
  have eq : (1-t)*a N+t*(1/2) = z := by
    have hh : t * (1/2-a N) = z-a N := div_mul_cancel₀ _ hw.ne'
    linarith
  have eq' : (1-t)*(1-a N)+t*(1/2) = 1-z := by linarith
  have hh : (1-t)*b N+t*b N = b N := by ring
  have ml := mix h l mid t0 t1
  have mr := mix h r mid t0 t1
  have tl := mix h l c t0 t1
  have tr := mix h r c t0 t1
  dsimp only at ml mr tl tr
  rw [eq,hh] at ml
  rw [eq',hh] at mr
  rw [eq] at tl
  rw [eq'] at tr
  rcases up with rfl | u
  · exact ⟨ml,mr⟩
  rw [lineParam hN] at u
  have htop : y ≤ (1-t)*b N+t*(2/3) :=
    le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr t1) (by unfold b; positivity)) u
  exact ⟨vertical h ml tl lo htop, vertical h mr tr lo htop⟩

theorem allVertices {N n k : ℕ} (hN : 6 ≤ N) (hn : 3 ≤ n) (hu : n ≤ N)
    (hk : 1 ≤ k) (ht : k ≤ n) : vertex n k ∈ triangle N := by
  by_cases h : 2*k ≤ n+1
  · exact (side hN (lowerX hu hk) (halfX h) (bottom hn hu hk ht) (underLine hN hn hu hk h)).1
  let i := n+1-k
  have hi : 1 ≤ i := by unfold i; omega
  have hit : i ≤ n := by unfold i; omega
  have hh : 2*i ≤ n+1 := by unfold i; omega
  have hm := (side hN (lowerX hu hi) (halfX hh) (bottom hn hu hi hit)
    (underLine hN hn hu hi hh)).2
  rw [← mirror (by omega) hit, show n+1-i=k by unfold i; omega] at hm
  exact hm

/-- (446a), for every N, including interior points of every edge. -/
theorem hull {N : ℕ} (hN : 6 ≤ N) : convexHull ℝ (family N) = triangle N := by
  apply Set.Subset.antisymm _ (convexHull_mono (corners_mem hN))
  refine convexHull_min ?_ (convex_convexHull _ _)
  rintro z ⟨n,hn,hu,k,hk,ht,hz⟩
  exact (convex_convexHull ℝ (corners N)).segment_subset
    (allVertices hN hn hu hk ht.le) (allVertices hN hn hu (by omega) ht) hz

end M15.Apex
end

/-! Angles measured by the Euclidean dot product in the equal-scale coordinates.
The convexity arguments on pairs use no norm. In particular we never use
the product (sup) norm of a pair to measure a Euclidean angle. -/
noncomputable section
open Filter Topology Real
namespace M15.Apex

def directionAngle (u v : Plane) : ℝ :=
  arccos ((u.1*v.1 + u.2*v.2) /
    (√(u.1^2 + u.2^2) * √(v.1^2 + v.2^2)))

def angleAt (P Q R : Plane) := directionAngle (P-Q) (R-Q)

def apexAngle (m : ℕ) := angleAt (vertex (2*m+1) m) (vertex (2*m+1) (m+1))
    (vertex (2*m+1) (m+2))

def alpha3 := apexAngle 1
def alpha5 := apexAngle 2

def beta (N : ℕ) := angleAt (rightBase N) (leftBase N) apex
def betaRight (N : ℕ) := angleAt (leftBase N) (rightBase N) apex
def slope (N : ℕ) := (2/3 - b N) / (1/2 - a N)
def pGamma : ℝ := 1 / π * arctan (1/2)

theorem isosceles (N : ℕ) : betaRight N = beta N := by
  unfold betaRight beta angleAt directionAngle leftBase rightBase apex
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, zero_mul, add_zero]
  rw [show a N - (1-a N) = -(1-a N-a N) by ring,
      show 1/2-(1-a N) = -(1/2-a N) by ring, neg_mul_neg, neg_sq, neg_sq]

theorem acute_inverse {s : ℝ} (hs : 0 ≤ s) :
    arccos (1 / √(1+s^2)) = arctan s := by
  rw [← Real.cos_arctan]
  apply Real.arccos_cos
  · simpa using Real.arctan_le_arctan hs
  · linarith [Real.arctan_lt_pi_div_two s, Real.pi_pos]

theorem rayAngle {w d h : ℝ} (hw : 0 < w) (hd : 0 < d) (hh : 0 ≤ h) :
    directionAngle (w,0) (d,h) = arctan (h/d) := by
  have hr : √(1+(h/d)^2) = √(d^2+h^2) / d := by
    rw [show 1+(h/d)^2 = (d^2+h^2)/d^2 by field_simp, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
  rw [← acute_inverse (div_nonneg hh hd.le), hr]
  simp only [directionAngle, zero_mul, add_zero, zero_pow (by decide : 2 ≠ 0), Real.sqrt_sq hw.le]
  rw [mul_div_mul_left _ _ hw.ne', one_div, inv_div]

theorem height {N : ℕ} (hN : 6 ≤ N) : b N < 2/3 := by
  have hm : 6 ≤ (N.factorial:ℝ) := by exact_mod_cast hN.trans (Nat.self_le_factorial N)
  rw [b, div_lt_div_iff₀ (facPos N) (by norm_num)]
  linarith

theorem baseAngle {N : ℕ} (hN : 6 ≤ N) : beta N = arctan (slope N) := by
  have ha := leftWidth hN
  have hb := height hN
  unfold beta angleAt rightBase leftBase apex slope
  rw [Prod.mk_sub_mk, Prod.mk_sub_mk, sub_self]
  exact rayAngle (by linarith) (by linarith) (by linarith)

theorem tanBase {N : ℕ} (hN : 6 ≤ N) :
    tan (beta N) = 4/3 * (((N:ℝ)+1)/(N-1 : ℝ)) * (1-3/(2*(N.factorial:ℝ))) := by
  have hn : 6 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := facPos N
  have hu := sub_pos.mpr (leftWidth hN)
  have hd : (N:ℝ)-1 ≠ 0 := by linarith
  rw [baseAngle hN, Real.tan_arctan, slope, div_eq_iff hu.ne', a, b]
  field_simp
  ring

theorem slopeLimit : Tendsto slope atTop (𝓝 (4/3 : ℝ)) := by
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf : Tendsto Nat.factorial atTop atTop := tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have hb : Tendsto b atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat 1).comp hf
  have hi := ((tendsto_const_nhds (x:=(2:ℝ)/3)).sub hb).div
    ((tendsto_const_nhds (x:=(1:ℝ)/2)).sub ha) (by norm_num)
  norm_num at hi
  exact hi

theorem betaLimit : Tendsto beta atTop (𝓝 (arctan (4/3))) := by
  apply (Real.continuous_arctan.continuousAt.tendsto.comp slopeLimit).congr'
  filter_upwards [eventually_ge_atTop 6] with N hN
  exact (baseAngle hN).symm

theorem alpha3_cosine : alpha3 = arccos (3/5) := by
  norm_num [alpha3,apexAngle,angleAt,directionAngle,vertex,x,p,Nat.factorial,E,Prod.mk_sub_mk]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem alpha5_cosine : alpha5 = arccos (3/5) := by
  norm_num [alpha5,apexAngle,angleAt,directionAngle,vertex,x,p,Nat.factorial,E,Prod.mk_sub_mk]
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem matching : arccos (3/5) = arctan (4/3) := by
  rw [← acute_inverse (by norm_num : (0:ℝ) ≤ 4/3)]
  rw [(Real.sqrt_eq_iff_mul_self_eq (by norm_num : (0:ℝ) ≤ 1+(4/3:ℝ)^2)
    (by norm_num : (0:ℝ) ≤ 5/3)).mpr (by norm_num)]
  norm_num

theorem plouffe : arctan (4/3) = 2*π*pGamma := by
  have h := Real.two_mul_arctan (x:=(1:ℝ)/2) (by norm_num) (by norm_num)
  norm_num at h
  rw [← h,pGamma]
  field_simp [Real.pi_ne_zero]
  ring

end M15.Apex
end

/-! M15, 504-page edition, pp. 100–101. Equation and figure witnesses. -/
noncomputable section
open Filter Topology Real
namespace M15.Apex

/-- The limit is defined from the actual left base angles, before evaluating it. -/
def betaInf : ℝ := limUnder atTop beta

theorem limitValue : betaInf = arctan (4/3) := betaLimit.limUnder_eq

theorem bothLimits : Tendsto beta atTop (𝓝 betaInf) ∧ Tendsto betaRight atTop (𝓝 betaInf) := by
  rw [limitValue, show betaRight = beta from funext isosceles]
  exact ⟨betaLimit,betaLimit⟩

theorem tangentLimit : Tendsto (fun N => tan (beta N)) atTop (𝓝 (4/3 : ℝ)) := by
  apply slopeLimit.congr'
  filter_upwards [eventually_ge_atTop 6] with N hN
  rw [baseAngle hN, Real.tan_arctan]

theorem doubleAngle : alpha3 = 2 * arctan (1/2) := by
  rw [alpha3_cosine, matching, Real.two_mul_arctan (by norm_num) (by norm_num)]
  norm_num

/-- (446b). The three equalities are separate conjuncts, with the same middle terms. -/
theorem eq446b : alpha3 = alpha5 ∧ alpha5 = betaInf ∧ betaInf = 2*π*pGamma := by
  rw [alpha3_cosine, alpha5_cosine, matching, limitValue]
  exact ⟨rfl,rfl,plouffe⟩

/-- Proposition 7.4a. No hypothesis on the row estimates, convex hull or convergence. -/
theorem proposition_7_4a :
    (∀ N : ℕ, 6 ≤ N →
      convexHull ℝ (family N) = convexHull ℝ ({(a N,b N), ((1:ℝ)/2,(2:ℝ)/3),
        (1-a N,b N)} : Set Plane) ∧
      a N < 1/2 ∧ b N < 2/3 ∧ betaRight N = beta N) ∧
    (Tendsto beta atTop (𝓝 betaInf) ∧ Tendsto betaRight atTop (𝓝 betaInf)) ∧
    (alpha3 = alpha5 ∧ alpha5 = betaInf ∧ betaInf = 2*π*pGamma) :=
  ⟨fun N hN => ⟨hull hN, leftWidth hN, height hN, isosceles N⟩, bothLimits, eq446b⟩

/-- (446c) signed differences. Subtraction in ℝ preserves the descending half. -/
def delta (n k : ℕ) : ℝ := (E n k : ℝ) - E n (k-1)

theorem eq446c {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hu : k ≤ n) :
    delta n k = (k:ℝ)*delta (n-1) k + ((n:ℝ)+2-k)*delta (n-1) (k-1) := by
  obtain _ | n := n
  · omega
  simp only [delta, Nat.add_sub_cancel, rec433 (show 1 ≤ n by omega)]
  push_cast
  rw [Nat.cast_sub (by omega : k ≤ n+2), Nat.cast_sub (by omega : k-1 ≤ n+2)]
  push_cast
  rw [Nat.cast_sub hk]
  push_cast
  ring

theorem eq446d {N : ℕ} (hN : 6 ≤ N) (z : ℝ) :
    L N z = (4/3)*(z - (1-2*z)/((N:ℝ)-1)) := by
  have h : 6 ≤ (N:ℝ) := by exact_mod_cast hN
  have : (N:ℝ)-1 ≠ 0 := by linarith
  unfold L
  field_simp
  ring

theorem eq446f {m : ℕ} (hm : 3 ≤ m) :
    p (2*m+1) (m+1) = (2*((m:ℝ)+1)/(2*m+1:ℝ))*p (2*m) m ∧
    p (2*m+1) (m+1) ≤ ((m:ℝ)+1)/(2*m+1:ℝ) ∧ ((m:ℝ)+1)/(2*m+1:ℝ) < 2/3 := by
  have hn : 1 ≤ 2*m := by omega
  have he := reflect (n:=2*m) (k:=m) hn (by omega)
  rw [show 2*m+1-m=m+1 by omega] at he
  have hc : E (2*m+1) (m+1) = 2*(m+1)*E (2*m) m := by
    rw [rec433 hn, he, Nat.add_sub_cancel, show 2*m+2-(m+1)=m+1 by omega]
    ring
  have h := block (n:=2*m) (k:=m) hn (by omega) (by omega)
  rw [show 2*m+2-2*m=2 by omega] at h
  have hh : 2*(E (2*m) m : ℝ) ≤ (2*m).factorial := by exact_mod_cast h
  have half : p (2*m) m ≤ 1/2 := by
    rw [p, div_le_div_iff₀ (facPos _) (by norm_num)]
    linarith
  have eq : p (2*m+1) (m+1) = (2*((m:ℝ)+1)/(2*m+1:ℝ))*p (2*m) m := by
    unfold p
    rw [hc, Nat.factorial_succ]
    push_cast
    rw [mul_div_mul_comm]
  refine ⟨eq, ?_, ?_⟩
  · rw [eq]
    calc
      _ ≤ (2*((m:ℝ)+1)/(2*m+1:ℝ))*(1/2) := mul_le_mul_of_nonneg_left half (by positivity)
      _ = _ := by ring
  · have : 3 ≤ (m:ℝ) := by exact_mod_cast hm
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

def centre : Plane := (1/2, 19/60)
def H (P : Plane) := centre + (2/3:ℝ) • (P - centre)

/-- The three point correspondences drawn in Figure 1a. -/
theorem figure1a :
    H (vertex 3 1) = vertex 5 2 ∧ H (vertex 3 2) = vertex 5 3 ∧
    H (vertex 3 3) = vertex 5 4 := by
  norm_num [H, centre, vertex, x, p, E, Nat.factorial, Prod.ext_iff]

end M15.Apex
end

/-! Second presentation of M15 (24)–(27), (30), (433) and (446a)–(446g).
Use zero-based descents, unbundled coordinates, adjacent segments, and slopes.
There is no dependency here on page order or on the pixels of the PDF. -/
noncomputable section
open Filter Topology Real
namespace M15.Apex.Text

/-- E(n,j) in manuscript notation, counting j descents. -/
def count (n j : ℕ) := E n (j+1)

theorem start : count 1 0 = 1 := rfl

theorem outsideRow {n j : ℕ} (h : n ≤ j) : count n j = 0 := outside n (j+1) (by omega)

theorem firstEntry {n : ℕ} (h : 1 ≤ n) : count n 0 = 1 := edge h

theorem recurrence {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) (hu : j < n) :
    count n j = (j+1)*count (n-1) j + (n-j)*count (n-1) (j-1) := by
  obtain _ | n := n
  · omega
  unfold count
  rw [rec433 (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.sub_add_cancel hj,
      show n+2-(j+1) = n+1-j by omega]

def point (n k : ℕ) : ℝ × ℝ :=
  ((k:ℝ)/(n+1:ℝ), (count n (k-1):ℝ)/n.factorial)

theorem point_eq {n k : ℕ} (hk : 1 ≤ k) : point n k = vertex n k := by
  simp only [point, count, Nat.sub_add_cancel hk, vertex, x, p]

def fullProfiles (N : ℕ) : Set (ℝ × ℝ) :=
  {z | ∃ n : ℕ, 3 ≤ n ∧ n ≤ N ∧ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
      z ∈ segment ℝ (point n k) (point n (k+1))}

theorem profiles_eq (N : ℕ) : fullProfiles N = family N := by
  ext z
  constructor
  · rintro ⟨n,hn,hu,k,hk,ht,hz⟩
    rw [point_eq hk, point_eq (Nat.succ_pos k)] at hz
    exact ⟨n,hn,hu,k,hk,ht,hz⟩
  · rintro ⟨n,hn,hu,k,hk,ht,hz⟩
    refine ⟨n,hn,hu,k,hk,ht,?_⟩
    rwa [point_eq hk, point_eq (Nat.succ_pos k)]

/-- Odd profile of order 2m+1, slope (26), then interior angle (27). -/
def s (m : ℕ) : ℝ :=
  let n := 2*m+1
  ((n:ℝ)+1) / n.factorial * ((count n m:ℝ) - count n (m-1))

def alpha (m : ℕ) := 2*arctan (1 / s m)

theorem slopes : s 1 = 2 ∧ s 2 = 2 := by norm_num [s, count, E, Nat.factorial]

theorem apexAgreement : alpha 1 = alpha3 ∧ alpha 2 = alpha5 := by
  simp only [alpha, slopes.1, slopes.2, ← doubleAngle, eq446b.1, and_self]

/-- Angle defined instead by the height and half-base of (446a). -/
def base (N : ℕ) := arctan ((2/3-1/(N.factorial:ℝ))/(1/2-1/(N+1:ℝ)))

theorem baseAgreement {N : ℕ} (hn : 6 ≤ N) :
    base N = beta N ∧ base N = betaRight N := by
  rw [isosceles, baseAngle hn]
  exact ⟨rfl,rfl⟩

/-- The full text-level assertion, with the explicit three points, real limit,
and the normalization in (30). The two angle definitions are compared above. -/
theorem semantic_7_4a :
    (∀ N : ℕ, 6 ≤ N → convexHull ℝ (fullProfiles N) =
      convexHull ℝ ({(1/(N+1:ℝ), 1/(N.factorial:ℝ)), ((1:ℝ)/2, (2:ℝ)/3),
        (1-1/(N+1:ℝ), 1/(N.factorial:ℝ))} : Set (ℝ × ℝ))) ∧
    (∀ N : ℕ, 6 ≤ N → base N = beta N ∧ base N = betaRight N) ∧
    Tendsto base atTop (𝓝 betaInf) ∧
    alpha 1 = alpha 2 ∧ alpha 2 = betaInf ∧ betaInf = 2*π*(1/π*arctan (1/2)) := by
  obtain ⟨hullAll, ⟨hl,_⟩, he⟩ := proposition_7_4a
  refine ⟨?_,fun _ h => baseAgreement h,?_,?_⟩
  · intro N hN
    rw [profiles_eq]
    exact (hullAll N hN).1
  · apply hl.congr'
    filter_upwards [eventually_ge_atTop 6] with N hN
    exact (baseAgreement hN).1.symm
  · rw [apexAgreement.1,apexAgreement.2]
    exact he

end M15.Apex.Text
end

/-! Explicit statements for (446g) and the dashed triangle. -/
noncomputable section
open Filter Topology Real
namespace M15.Apex

theorem eq446g :
    (∀ N : ℕ, 6 ≤ N → tan (beta N) = (2/3-b N)/(1/2-a N) ∧
      (2/3-b N)/(1/2-a N) = 4/3 * (((N:ℝ)+1)/(N-1:ℝ)) * (1-3/(2*(N.factorial:ℝ)))) ∧
    Tendsto (fun N => tan (beta N)) atTop (𝓝 (4/3 : ℝ)) := by
  refine ⟨?_, tangentLimit⟩
  intro N hN
  have e : tan (beta N) = (2/3-b N)/(1/2-a N) := by
    rw [baseAngle hN, Real.tan_arctan, slope]
  exact ⟨e,e.symm.trans (tanBase hN)⟩

theorem limitCorners : Tendsto (fun N => leftBase N) atTop (𝓝 ((0,0) : Plane)) ∧
    Tendsto (fun N => rightBase N) atTop (𝓝 ((1,0) : Plane)) := by
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hf : Tendsto Nat.factorial atTop atTop := tendsto_atTop_mono Nat.self_le_factorial tendsto_id
  have hb : Tendsto b atTop (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat 1).comp hf
  have hr := (tendsto_const_nhds (x:=(1:ℝ))).sub ha
  rw [sub_zero] at hr
  exact ⟨ha.prodMk_nhds hb,hr.prodMk_nhds hb⟩

theorem limitingTriangle :
    angleAt (1,0) (0,0) apex = betaInf ∧ angleAt (0,0) (1,0) apex = betaInf := by
  have h := rayAngle (w:=1) (d:=1/2) (h:=2/3) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  have r : angleAt (0,0) (1,0) apex = angleAt (1,0) (0,0) apex := by
    norm_num [angleAt, apex, directionAngle,Prod.mk_sub_mk]
  rw [r,limitValue]
  unfold angleAt apex
  norm_num [Prod.mk_sub_mk]
  exact h

end M15.Apex
end
