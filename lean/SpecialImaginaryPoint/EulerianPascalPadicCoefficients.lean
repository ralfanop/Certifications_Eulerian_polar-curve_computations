import SpecialImaginaryPoint.EulerianPascalPadicTail

/-! Manuscript 14.130 (30 Nov 2026), Eqs. 255, 267–270.
Exact normalized central-binomial coefficients and finite Pfaff products.
The unconditional terminal valuation (266) still needs uniform bounds
with actual p-power parameters and the polynomial remainder composition. -/
open scoped BigOperators
namespace Manuscript14PascalPadic
variable {p : ℕ} [Fact p.Prime]
noncomputable section

def cCoeff (k : ℕ) : ℚ_[p] := greenCoeff k / 16^k

def ratioA (P : ℚ_[p]) (j : ℕ) : ℚ_[p] :=
  (1-(P/(2*(j:ℚ_[p])+1))^2)/(1-P/((j:ℚ_[p])+1))

def ratioD (P : ℚ_[p]) (j : ℕ) : ℚ_[p] :=
  (1-P/(2*(j:ℚ_[p])+1))*(1-3*P/(2*(j:ℚ_[p])+1))/(1-P/((j:ℚ_[p])+1))

theorem central_choose_step (k : ℕ) :
    Nat.choose (2*(k+1)) (k+1)*(k+1) =
      2*(2*k+1)*Nat.choose (2*k) k := by
  have h := Nat.choose_mul_succ_eq (2*k) k
  have hs : 2*k+1-k=k+1 := by omega
  rw [hs] at h
  have he : Nat.choose (2*(k+1)) (k+1) = 2*Nat.choose (2*k+1) k := by
    rw [show 2*(k+1)=2*k+1+1 by omega, Nat.choose_succ_succ',
      Nat.choose_symm_half k]
    ring
  rw [he]
  calc
    _ = 2*(Nat.choose (2*k+1) k*(k+1)) := by ring
    _ = _ := by rw [← h]; ring

theorem cCoeff_nonzero (k : ℕ) : cCoeff (p := p) k ≠ 0 := by
  unfold cCoeff greenCoeff
  have h : Nat.choose (2*k) k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hc : ((Nat.choose (2*k) k : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast h
  exact div_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ (by norm_num))

theorem cCoeff_step (k : ℕ) :
    cCoeff (p := p) (k+1) =
      cCoeff k * (2*(k:ℚ_[p])+1)^2/(4*((k:ℚ_[p])+1)^2) := by
  have h := congrArg (fun a : ℕ => (a : ℚ_[p])) (central_choose_step k)
  push_cast at h
  have hk : (k:ℚ_[p])+1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero k)
  have hchoose : (Nat.choose (2*(k+1)) (k+1) : ℚ_[p]) =
      2*(2*(k:ℚ_[p])+1)*(Nat.choose (2*k) k : ℚ_[p])/((k:ℚ_[p])+1) := by
    apply (eq_div_iff hk).2
    exact h
  unfold cCoeff greenCoeff
  rw [hchoose,show (16 : ℚ_[p])^(k+1) = 16^k*16 by rw [pow_succ]]
  field_simp [hk] <;> ring

theorem a_factor_exact (P : ℚ_[p]) (j : ℕ)
    (hj : (j:ℚ_[p])+1-P ≠ 0) :
    ((2*(j:ℚ_[p])+1)^2-P^2)/
      (4*((j:ℚ_[p])+1)*((j:ℚ_[p])+1-P)) =
      ((2*(j:ℚ_[p])+1)^2/(4*((j:ℚ_[p])+1)^2))*ratioA P j := by
  have h1 : (j:ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h2 : 2*(j:ℚ_[p])+1 ≠ 0 := by
    exact_mod_cast (show 2*j+1 ≠ 0 by omega)
  have h3 : 1-P/((j:ℚ_[p])+1) ≠ 0 := by
    intro h
    apply hj
    have he := (eq_div_iff h1).1 (sub_eq_zero.mp h)
    exact sub_eq_zero.mpr (by simpa using he)
  unfold ratioA
  field_simp [h1,h2,h3,hj] <;> ring

theorem d_factor_exact (P : ℚ_[p]) (j : ℕ)
    (hj : (j:ℚ_[p])+1-P ≠ 0) :
    ((2*(j:ℚ_[p])+1-P)*(2*(j:ℚ_[p])+1-3*P))/
      (4*((j:ℚ_[p])+1)*((j:ℚ_[p])+1-P)) =
      ((2*(j:ℚ_[p])+1)^2/(4*((j:ℚ_[p])+1)^2))*ratioD P j := by
  have h1 : (j:ℚ_[p])+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have h2 : 2*(j:ℚ_[p])+1 ≠ 0 := by
    exact_mod_cast (show 2*j+1 ≠ 0 by omega)
  have h3 : 1-P/((j:ℚ_[p])+1) ≠ 0 := by
    intro h
    apply hj
    have he := (eq_div_iff h1).1 (sub_eq_zero.mp h)
    exact sub_eq_zero.mpr (by simpa using he)
  unfold ratioD
  field_simp [h1,h2,h3,hj] <;> ring

theorem aCoeff_product (P : ℚ_[p]) (k : ℕ)
    (hP : ∀ j < k, (j:ℚ_[p])+1-P ≠ 0) :
    aCoeff P k = cCoeff k * ∏ j ∈ Finset.range k, ratioA P j := by
  induction k with
  | zero => simp [aCoeff,cCoeff,greenCoeff]
  | succ k ih =>
    rw [aCoeff,Finset.prod_range_succ,← aCoeff,
      ih (fun j hj => hP j (Nat.lt.step hj)), a_factor_exact P k (hP k (Nat.lt_succ_self k)),
      cCoeff_step,Finset.prod_range_succ]
    ring

theorem bCoeff_product (P : ℚ_[p]) (k : ℕ)
    (hP : ∀ j < k, (j:ℚ_[p])+1-P ≠ 0) :
    bCoeff P k = cCoeff k * ∏ j ∈ Finset.range k, ratioD P j := by
  induction k with
  | zero => simp [bCoeff,cCoeff,greenCoeff]
  | succ k ih =>
    rw [bCoeff,Finset.prod_range_succ,← bCoeff,
      ih (fun j hj => hP j (Nat.lt.step hj)), d_factor_exact P k (hP k (Nat.lt_succ_self k)),
      cCoeff_step,Finset.prod_range_succ]
    ring

theorem eq267_coefficient_ratio (P : ℚ_[p]) (k : ℕ)
    (hP : ∀ j < k, (j:ℚ_[p])+1-P ≠ 0) :
    aCoeff P k / cCoeff k = ∏ j ∈ Finset.range k, ratioA P j := by
  rw [aCoeff_product P k hP]
  field_simp [cCoeff_nonzero (p := p) k]

theorem eq268_coefficient_ratio (P : ℚ_[p]) (k : ℕ)
    (hP : ∀ j < k, (j:ℚ_[p])+1-P ≠ 0) :
    bCoeff P k / cCoeff k = ∏ j ∈ Finset.range k, ratioD P j := by
  rw [bCoeff_product P k hP]
  field_simp [cCoeff_nonzero (p := p) k]

end
end Manuscript14PascalPadic

#print axioms Manuscript14PascalPadic.central_choose_step
#print axioms Manuscript14PascalPadic.cCoeff_nonzero
#print axioms Manuscript14PascalPadic.cCoeff_step
#print axioms Manuscript14PascalPadic.a_factor_exact
#print axioms Manuscript14PascalPadic.d_factor_exact
#print axioms Manuscript14PascalPadic.aCoeff_product
#print axioms Manuscript14PascalPadic.bCoeff_product
#print axioms Manuscript14PascalPadic.eq267_coefficient_ratio
#print axioms Manuscript14PascalPadic.eq268_coefficient_ratio
