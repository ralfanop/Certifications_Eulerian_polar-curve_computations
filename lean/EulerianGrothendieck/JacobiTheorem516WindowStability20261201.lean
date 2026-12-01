import EulerianGrothendieck.JacobiAllOrderWeightedCoercivity20261201
import Mathlib

set_option maxHeartbeats 6000000

noncomputable section
open Finset Set
namespace M12Theorem516WindowStability
open M12AllOrderWeightedCoercivity

noncomputable def Dist (L : ℕ) (j k : ℤ) : ℝ := (L:ℝ) + 1 - |(k:ℝ) - j|

/-- Each value of `D_k` is taken at most twice on `W`, hence
`Σ_{k ∈ W} (1+D_k)^{-2} ≤ 2 Z₂`. -/
theorem sum_dist_le (L : ℕ) (j : ℤ) :
    ∑ k ∈ Finset.Icc (j - L) (j + L), ((1 + Dist L j k) ^ 2)⁻¹ ≤ 2 * Z2 := by
  set W := Finset.Icc (j - L) (j + L)
  set g : ℤ → ℝ := fun n => ((1 + 1 * |(n:ℝ)|) ^ 2)⁻¹
  have hg0 : ∀ n, 0 ≤ g n := fun n => inv_nonneg.mpr (pow_nonneg (by positivity) _)
  have hgs : Summable g := summable_profile one_pos le_rfl
  have hφ : ∀ k ∈ W, ((1 + Dist L j k) ^ 2)⁻¹ = g ((L:ℤ) + 1 - |k - j|) := by
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have habs : |k - j| ≤ (L:ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hnn : (0:ℤ) ≤ (L:ℤ) + 1 - |k - j| := by linarith
    simp only [g, Dist]
    have hreal : 0 ≤ (((L:ℤ) + 1 - |k-j| : ℤ):ℝ) := by exact_mod_cast hnn
    rw [abs_of_nonneg hreal]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl hφ, ← Finset.sum_filter_add_sum_filter_not W (fun k => j ≤ k)]
  have h1 : ∑ k ∈ W.filter (fun k => j ≤ k), g ((L:ℤ) + 1 - |k - j|) ≤ Z2 := by
    apply sum_le_tsum_of_injOn (fun k => (L:ℤ) + 1 - |k - j|) _ hg0 hgs
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change (L:ℤ)+1-|x-j| = (L:ℤ)+1-|y-j| at hxy
    rw [abs_of_nonneg (show 0 ≤ x-j by omega), abs_of_nonneg (show 0 ≤ y-j by omega)] at hxy
    linarith
  have h2 : ∑ k ∈ W.filter (fun k => ¬ j ≤ k), g ((L:ℤ) + 1 - |k - j|) ≤ Z2 := by
    apply sum_le_tsum_of_injOn (fun k => (L:ℤ) + 1 - |k - j|) _ hg0 hgs
    intro x hx y hy hxy
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    change (L:ℤ)+1-|x-j| = (L:ℤ)+1-|y-j| at hxy
    rw [abs_of_neg (show x-j < 0 by omega), abs_of_neg (show y-j < 0 by omega)] at hxy
    linarith
  linarith


def weightMass (p : ℕ) (ε : ℝ) : ℝ :=
  ∑' n : ℤ, ((1+ε*|(n:ℝ)|)^(2*p))⁻¹

theorem weightMass_nonneg (p : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    0 ≤ weightMass p ε := by
  unfold weightMass
  exact tsum_nonneg fun n => inv_nonneg.mpr (by positivity)

theorem rootWeight_square (p : ℕ) (ε : ℝ) (j k : ℤ) :
    (rootWeight p ε j k)^2 = ((1+ε*|(k:ℝ)-j|)^(2*p))⁻¹ := by
  unfold rootWeight
  rw [inv_pow,← pow_mul,show p*2=2*p by omega]

theorem sum_weight_le (W : Finset ℤ) (p : ℕ) (hp : 1 ≤ p)
    (ε : ℝ) (hε : 0 < ε) (j : ℤ) :
    ∑ k ∈ W, (rootWeight p ε j k)^2 ≤ weightMass p ε := by
  let g : ℤ → ℝ := fun n => ((1+ε*|(n:ℝ)|)^(2*p))⁻¹
  have he (k : ℤ) : (rootWeight p ε j k)^2 = g (k-j) := by
    rw [rootWeight_square]; simp [g,Int.cast_sub]
  rw [Finset.sum_congr rfl (fun k _ => he k)]
  exact sum_le_tsum_of_injOn (fun k => k-j) (fun x _ y _ h => by omega)
    (fun n => inv_nonneg.mpr (by positivity)) (summable_profile hε (by omega))

/-- At every point of the window the combined center and edge weights
have enough decay. The bound retains a summable second power in the
distance to the edge, rather than costing the window length. -/
theorem weighted_boundary_term (N : ℕ) (hN : 1 ≤ N) (j : ℤ) (L : ℕ)
    (k : ℤ) (hk : k ∈ Finset.Icc (j-L) (j+L))
    (ε c M : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hc : 0 < c) (hM : 0 < M)
    (hLM : c*M ≤ L) :
    (rootWeight (N+1) ε j k)^2*(((1+Dist L j k)^(3*N))⁻¹)^2 ≤
      ((ε*c)^(2*N))⁻¹*((M^(2*N))⁻¹)*((1+Dist L j k)^2)⁻¹ := by
  let a := |(k:ℝ)-j|
  let x := 1+ε*a
  let y := 1+Dist L j k
  let A := ε*c*M
  have ha : 0 ≤ a := abs_nonneg _
  have haL : a ≤ L := by
    have hki := Finset.mem_Icc.mp hk
    have h1 : ((j-L:ℤ):ℝ) ≤ k := by exact_mod_cast hki.1
    have h2 : (k:ℝ) ≤ ((j+L:ℤ):ℝ) := by exact_mod_cast hki.2
    push_cast at h1 h2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hx : 1 ≤ x := by dsimp [x]; nlinarith [mul_nonneg hε.le ha]
  have hy : 1 ≤ y := by dsimp [y,Dist,a] at *; linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hxy : A ≤ x*y := by
    have h1 : ε*c*M ≤ ε*(L:ℝ) := by
      calc
        _ = ε*(c*M) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hLM hε.le
    have h2 : ε*a+ε*(y-1) ≤ x*y := by
      have h3 : 0 ≤ ε*a*(y-1) := by positivity
      have h4 : ε*(y-1) ≤ y-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hε1) (sub_nonneg.mpr hy)]
      dsimp [x]; nlinarith
    have h3 : ε*(L:ℝ) ≤ ε*a+ε*(y-1) := by
      dsimp [y,Dist,a]
      nlinarith
    exact h1.trans (h3.trans h2)
  have hp : A^(2*N) ≤ x^(2*N)*y^(2*N) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hA.le hxy (2*N)
  have hden : A^(2*N)*y^2 ≤ x^(2*(N+1))*y^(3*N*2) := by
    calc
      _ ≤ (x^(2*N)*y^(2*N))*y^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ = x^(2*N)*y^(2*N+2) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hx (by omega))
        (pow_le_pow_right₀ hy (by omega)) (by positivity) (by positivity)
  rw [rootWeight_square]
  change (x^(2*(N+1)))⁻¹*((y^(3*N))⁻¹)^2 ≤ _
  rw [inv_pow,← pow_mul,← mul_inv]
  have h := inv_anti₀ (by positivity : 0 < A^(2*N)*y^2) hden
  calc
    _ ≤ (A^(2*N)*y^2)⁻¹ := h
    _ = _ := by unfold A; rw [mul_pow, mul_inv, mul_inv] <;> ring

/-- The exact weighted residual estimate needed after the last line of
equation (201), with exponent P-2=3N and proportional window width. -/
theorem weighted_residual_all_orders (N : ℕ) (hN : 1 ≤ N) (j : ℤ) (L : ℕ)
    (ε c M Ch : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 < c) (hM : 0 < M) (hCh : 0 ≤ Ch) (hLM : c*M ≤ L)
    (r : ℤ → ℝ)
    (hr : ∀ k ∈ Finset.Icc (j-L) (j+L),
      |r k| ≤ Ch*((M^N)⁻¹+((1+Dist L j k)^(3*N))⁻¹)) :
    ∑ k ∈ Finset.Icc (j-L) (j+L), (rootWeight (N+1) ε j k)^2*(r k)^2 ≤
      2*Ch^2*(weightMass (N+1) ε+2*Z2*((ε*c)^(2*N))⁻¹)*(M^(2*N))⁻¹ := by
  let W := Finset.Icc (j-L) (j+L)
  let w := fun k => (rootWeight (N+1) ε j k)^2
  let g := fun k => ((1+Dist L j k)^(3*N))⁻¹
  let a := (M^N)⁻¹
  let D := ((ε*c)^(2*N))⁻¹*(M^(2*N))⁻¹
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hZ : 0 ≤ Z2 := tsum_nonneg (fun n => inv_nonneg.mpr (by positivity))
  have ha : a^2=(M^(2*N))⁻¹ := by
    unfold a
    rw [inv_pow,← pow_mul,show N*2=2*N by omega]
  have hs (k : ℤ) (hk : k ∈ W) : r k^2 ≤ 2*Ch^2*(a^2+g k^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg (r k)) (hr k hk) 2
    rw [sq_abs] at h
    have hp : (a+g k)^2 ≤ 2*(a^2+g k^2) := by nlinarith [sq_nonneg (a-g k)]
    change r k^2 ≤ _
    calc
      _ ≤ (Ch*(a+g k))^2 := h
      _ = Ch^2*(a+g k)^2 := by ring
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg Ch)]
  have hb : (∑ k ∈ W, w k*g k^2) ≤ D*(2*Z2) := by
    calc
      _ ≤ ∑ k ∈ W, D*((1+Dist L j k)^2)⁻¹ :=
        Finset.sum_le_sum (fun k hk => weighted_boundary_term N hN j L k hk ε c M hε hε1 hc hM hLM)
      _ = D*(∑ k ∈ W, ((1+Dist L j k)^2)⁻¹) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_dist_le L j) hD
  have hw : (∑ k ∈ W, w k) ≤ weightMass (N+1) ε :=
    sum_weight_le W _ (by omega) ε hε j
  change (∑ k ∈ W, w k*r k^2) ≤ _
  calc
    _ ≤ ∑ k ∈ W, w k*(2*Ch^2*(a^2+g k^2)) :=
      Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hs k hk) (sq_nonneg _))
    _ = 2*Ch^2*(a^2*(∑ k ∈ W, w k)+∑ k ∈ W, w k*g k^2) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ ≤ 2*Ch^2*(a^2*weightMass (N+1) ε+D*(2*Z2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) hb) (by positivity)
    _ = _ := by rw [ha]; unfold D; ring

/-- Full finite-window stability conclusion for actual versus approximate
bonds once the residual equations and decay of the averaged kernel have
been established. No coercivity or weighted residual sum is an input. -/
theorem theorem516_window_stability (N : ℕ) (hN : 1 ≤ N) (j : ℤ) (L : ℕ)
    (ε c M Ch C μ₀ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hc : 0 < c) (hM : 0 < M) (hCh : 0 ≤ Ch) (hC : 0 ≤ C)
    (hμ₀ : 0 < μ₀) (hLM : c*M ≤ L)
    (B : ℤ → ℤ → ℝ) (d r μ : ℤ → ℝ)
    (hsym : ∀ k ∈ Finset.Icc (j-L) (j+L), ∀ m ∈ Finset.Icc (j-L) (j+L), B k m=B m k)
    (hpsd : ∀ x : ℤ → ℝ, 0 ≤ ∑ k ∈ Finset.Icc (j-L) (j+L),
      ∑ m ∈ Finset.Icc (j-L) (j+L), B k m*x k*x m)
    (hdec : ∀ k m : ℤ, |B k m| ≤ C*((1+|(k:ℝ)-m|)^(3*N+2))⁻¹)
    (hμ : ∀ k ∈ Finset.Icc (j-L) (j+L), μ₀ ≤ μ k)
    (hr : ∀ k ∈ Finset.Icc (j-L) (j+L), r k=∑ m ∈ Finset.Icc (j-L) (j+L), B k m*d m+μ k*d k)
    (hres : ∀ k ∈ Finset.Icc (j-L) (j+L),
      |r k| ≤ Ch*((M^N)⁻¹+((1+Dist L j k)^(3*N))⁻¹))
    (hsmall : (((N+1:ℕ):ℝ)^2*ε^2)*(C*Z2) ≤ μ₀) :
    |d j| ≤ (2*Real.sqrt (2*Ch^2*(weightMass (N+1) ε+
      2*Z2*((ε*c)^(2*N))⁻¹))/μ₀)*(M^N)⁻¹ := by
  let W := Finset.Icc (j-L) (j+L)
  let w := fun k => (rootWeight (N+1) ε j k)^2
  let K := 2*Ch^2*(weightMass (N+1) ε+2*Z2*((ε*c)^(2*N))⁻¹)
  have hK : 0 ≤ K := by
    have hZ : 0 ≤ Z2 := tsum_nonneg (fun n => inv_nonneg.mpr (by positivity))
    unfold K
    exact mul_nonneg (by positivity) (add_nonneg (weightMass_nonneg _ _ hε.le) (by positivity))
  have hco := theorem516_weighted_coercivity W j N hN ε C μ₀ hε.le hε1 hC B d r μ
    hsym hpsd hdec hμ hr hsmall
  have he := energy_of_coercive W w d r hμ₀ (fun k _ => sq_nonneg _) hco
  have hj : j ∈ W := by
    apply Finset.mem_Icc.mpr
    have : (0:ℤ) ≤ (L:ℤ) := Int.natCast_nonneg L
    constructor <;> omega
  have hcent : d j^2 ≤ ∑ k ∈ W, w k*d k^2 := by
    have hh := Finset.single_le_sum (f:=fun k => w k*d k^2)
      (fun k _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hj
    simpa [w,rootWeight_self] using hh
  have hR := weighted_residual_all_orders N hN j L ε c M Ch hε hε1 hc hM hCh hLM r hres
  have hsq : d j^2 ≤ (4/μ₀^2)*(K*(M^(2*N))⁻¹) :=
    hcent.trans (he.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
  have hid : ((2*Real.sqrt K/μ₀)*(M^N)⁻¹)^2 =
      (4/μ₀^2)*(K*(M^(2*N))⁻¹) := by
    rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hK,inv_pow,← pow_mul,show N*2=2*N by omega]
    ring
  rw [← hid,← sq_abs (d j)] at hsq
  change |d j| ≤ (2*Real.sqrt K/μ₀)*(M^N)⁻¹
  nlinarith [abs_nonneg (d j),show 0 ≤ (2*Real.sqrt K/μ₀)*(M^N)⁻¹ by positivity]

end M12Theorem516WindowStability
#print axioms M12Theorem516WindowStability.sum_dist_le
#print axioms M12Theorem516WindowStability.weightMass_nonneg
#print axioms M12Theorem516WindowStability.rootWeight_square
#print axioms M12Theorem516WindowStability.sum_weight_le
#print axioms M12Theorem516WindowStability.weighted_boundary_term
#print axioms M12Theorem516WindowStability.weighted_residual_all_orders
#print axioms M12Theorem516WindowStability.theorem516_window_stability
