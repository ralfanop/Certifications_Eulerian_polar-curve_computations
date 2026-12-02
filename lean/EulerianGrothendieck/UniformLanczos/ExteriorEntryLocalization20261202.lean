import UniformLanczos.ActualExteriorNeumann20261202
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
open Finset
open UniformLanczos.ActualExteriorNeumann20261202
namespace UniformLanczos.ExteriorEntryLocalization20261202

def kernel (M : ℕ) [Fact (4≤M)] (z : ℂ) (i j : ℕ) : ℂ :=
  ∑' n : ℕ, term M z i j n

theorem series_shift (M : ℕ) [Fact (4≤M)] (z : ℂ) (hz : 1/2 < ‖z‖)
    (i j d : ℕ) (hd : ∀ n<d, n + j < i ∨ n + i < j) :
    kernel M z i j = ∑' n : ℕ, term M z i j (n+d) := by
  have hs : Summable (term M z i j) := (exterior_series_summable M z hz i j).of_norm
  have he := hs.sum_add_tsum_nat_add d
  have hzero : (∑ n ∈ range d, term M z i j n)=0 := by
    apply Finset.sum_eq_zero
    intro n hn
    exact exterior_term_zero M z i j n (hd n (Finset.mem_range.mp hn))
  rw [hzero,zero_add] at he
  exact he.symm

theorem exterior_entry_decay (M : ℕ) [Fact (4≤M)] (z : ℂ) (hz : 1/2 < ‖z‖)
    (i j : ℕ) :
    ‖kernel M z i j‖ ≤
      ‖z‖⁻¹*((1/2:ℝ)*‖z‖⁻¹)^(Nat.dist i j)*
        (1-(1/2:ℝ)*‖z‖⁻¹)⁻¹ := by
  let d := Nat.dist i j
  let r : ℝ := (1/2:ℝ)*‖z‖⁻¹
  have hd : ∀ n<d, n + j < i ∨ n + i < j := by
    intro n hn
    dsimp [d,Nat.dist] at hn
    omega
  rw [series_shift M z hz i j d hd]
  have hg := (hasSum_geometric_of_abs_lt_one (exterior_ratio z hz)).mul_left (‖z‖⁻¹*r^d)
  change ‖∑' n : ℕ, term M z i j (n+d)‖ ≤ ‖z‖⁻¹*r^d*(1-r)⁻¹
  apply tsum_of_norm_bounded hg
  intro n
  calc
    _ ≤ ‖z‖⁻¹*r^(n+d) := term_bound M z i j (n+d)
    _ = _ := by rw [pow_add]; ring

end UniformLanczos.ExteriorEntryLocalization20261202
#print axioms UniformLanczos.ExteriorEntryLocalization20261202.series_shift
#print axioms UniformLanczos.ExteriorEntryLocalization20261202.exterior_entry_decay
