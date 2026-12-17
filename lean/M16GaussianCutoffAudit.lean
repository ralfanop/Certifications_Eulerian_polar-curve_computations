import M16GaussianResonance

/-! Exact finite specialization audit of the M16 Gaussian resonance model.
The parameter t is symbolic; these are indexed regression declarations,
not independent general theorems. -/
noncomputable section
open M16GaussianResonance Manuscript16.V166L2SpectralInverse
namespace M16GaussianCutoffAudit

theorem level_00 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 0‖ = 2*Real.exp (4*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((0:ℕ):ℝ)+2)^2) = 4*t by push_cast <;> ring]
  ring

theorem level_01 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 1‖ = 2*Real.exp (9*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((1:ℕ):ℝ)+2)^2) = 9*t by push_cast <;> ring]
  ring

theorem level_02 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 2‖ = 2*Real.exp (16*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((2:ℕ):ℝ)+2)^2) = 16*t by push_cast <;> ring]
  ring

theorem level_03 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 3‖ = 2*Real.exp (25*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((3:ℕ):ℝ)+2)^2) = 25*t by push_cast <;> ring]
  ring

theorem level_04 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 4‖ = 2*Real.exp (36*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((4:ℕ):ℝ)+2)^2) = 36*t by push_cast <;> ring]
  ring

theorem level_05 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 5‖ = 2*Real.exp (49*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((5:ℕ):ℝ)+2)^2) = 49*t by push_cast <;> ring]
  ring

theorem level_06 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 6‖ = 2*Real.exp (64*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((6:ℕ):ℝ)+2)^2) = 64*t by push_cast <;> ring]
  ring

theorem level_07 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 7‖ = 2*Real.exp (81*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((7:ℕ):ℝ)+2)^2) = 81*t by push_cast <;> ring]
  ring

theorem level_08 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 8‖ = 2*Real.exp (100*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((8:ℕ):ℝ)+2)^2) = 100*t by push_cast <;> ring]
  ring

theorem level_09 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 9‖ = 2*Real.exp (121*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((9:ℕ):ℝ)+2)^2) = 121*t by push_cast <;> ring]
  ring

theorem level_10 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 10‖ = 2*Real.exp (144*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((10:ℕ):ℝ)+2)^2) = 144*t by push_cast <;> ring]
  ring

theorem level_11 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 11‖ = 2*Real.exp (169*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((11:ℕ):ℝ)+2)^2) = 169*t by push_cast <;> ring]
  ring

theorem level_12 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 12‖ = 2*Real.exp (196*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((12:ℕ):ℝ)+2)^2) = 196*t by push_cast <;> ring]
  ring

theorem level_13 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 13‖ = 2*Real.exp (225*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((13:ℕ):ℝ)+2)^2) = 225*t by push_cast <;> ring]
  ring

theorem level_14 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 14‖ = 2*Real.exp (256*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((14:ℕ):ℝ)+2)^2) = 256*t by push_cast <;> ring]
  ring

theorem level_15 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 15‖ = 2*Real.exp (289*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((15:ℕ):ℝ)+2)^2) = 289*t by push_cast <;> ring]
  ring

theorem level_16 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 16‖ = 2*Real.exp (324*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((16:ℕ):ℝ)+2)^2) = 324*t by push_cast <;> ring]
  ring

theorem level_17 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 17‖ = 2*Real.exp (361*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((17:ℕ):ℝ)+2)^2) = 361*t by push_cast <;> ring]
  ring

theorem level_18 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 18‖ = 2*Real.exp (400*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((18:ℕ):ℝ)+2)^2) = 400*t by push_cast <;> ring]
  ring

theorem level_19 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 19‖ = 2*Real.exp (441*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((19:ℕ):ℝ)+2)^2) = 441*t by push_cast <;> ring]
  ring

theorem level_20 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 20‖ = 2*Real.exp (484*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((20:ℕ):ℝ)+2)^2) = 484*t by push_cast <;> ring]
  ring

theorem level_21 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 21‖ = 2*Real.exp (529*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((21:ℕ):ℝ)+2)^2) = 529*t by push_cast <;> ring]
  ring

theorem level_22 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 22‖ = 2*Real.exp (576*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((22:ℕ):ℝ)+2)^2) = 576*t by push_cast <;> ring]
  ring

theorem level_23 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 23‖ = 2*Real.exp (625*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((23:ℕ):ℝ)+2)^2) = 625*t by push_cast <;> ring]
  ring

theorem level_24 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 24‖ = 2*Real.exp (676*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((24:ℕ):ℝ)+2)^2) = 676*t by push_cast <;> ring]
  ring

theorem level_25 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 25‖ = 2*Real.exp (729*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((25:ℕ):ℝ)+2)^2) = 729*t by push_cast <;> ring]
  ring

theorem level_26 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 26‖ = 2*Real.exp (784*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((26:ℕ):ℝ)+2)^2) = 784*t by push_cast <;> ring]
  ring

theorem level_27 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 27‖ = 2*Real.exp (841*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((27:ℕ):ℝ)+2)^2) = 841*t by push_cast <;> ring]
  ring

theorem level_28 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 28‖ = 2*Real.exp (900*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((28:ℕ):ℝ)+2)^2) = 900*t by push_cast <;> ring]
  ring

theorem level_29 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 29‖ = 2*Real.exp (961*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((29:ℕ):ℝ)+2)^2) = 961*t by push_cast <;> ring]
  ring

theorem level_30 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 30‖ = 2*Real.exp (1024*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((30:ℕ):ℝ)+2)^2) = 1024*t by push_cast <;> ring]
  ring

theorem level_31 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 31‖ = 2*Real.exp (1089*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((31:ℕ):ℝ)+2)^2) = 1089*t by push_cast <;> ring]
  ring

theorem level_32 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 32‖ = 2*Real.exp (1156*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((32:ℕ):ℝ)+2)^2) = 1156*t by push_cast <;> ring]
  ring

theorem level_33 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 33‖ = 2*Real.exp (1225*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((33:ℕ):ℝ)+2)^2) = 1225*t by push_cast <;> ring]
  ring

theorem level_34 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 34‖ = 2*Real.exp (1296*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((34:ℕ):ℝ)+2)^2) = 1296*t by push_cast <;> ring]
  ring

theorem level_35 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 35‖ = 2*Real.exp (1369*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((35:ℕ):ℝ)+2)^2) = 1369*t by push_cast <;> ring]
  ring

theorem level_36 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 36‖ = 2*Real.exp (1444*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((36:ℕ):ℝ)+2)^2) = 1444*t by push_cast <;> ring]
  ring

theorem level_37 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 37‖ = 2*Real.exp (1521*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((37:ℕ):ℝ)+2)^2) = 1521*t by push_cast <;> ring]
  ring

theorem level_38 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 38‖ = 2*Real.exp (1600*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((38:ℕ):ℝ)+2)^2) = 1600*t by push_cast <;> ring]
  ring

theorem level_39 (t : ℝ) (ht : 0 ≤ t) : ‖cutoffInverse t (1/2) ht (by norm_num) 39‖ = 2*Real.exp (1681*t) := by
  rw [cutoff_gain_norm_exact]
  unfold gain
  rw [show t * ((((39:ℕ):ℝ)+2)^2) = 1681*t by push_cast <;> ring]
  ring

#print axioms level_00
#print axioms level_01
#print axioms level_02
#print axioms level_03
#print axioms level_04
#print axioms level_05
#print axioms level_06
#print axioms level_07
#print axioms level_08
#print axioms level_09
#print axioms level_10
#print axioms level_11
#print axioms level_12
#print axioms level_13
#print axioms level_14
#print axioms level_15
#print axioms level_16
#print axioms level_17
#print axioms level_18
#print axioms level_19
#print axioms level_20
#print axioms level_21
#print axioms level_22
#print axioms level_23
#print axioms level_24
#print axioms level_25
#print axioms level_26
#print axioms level_27
#print axioms level_28
#print axioms level_29
#print axioms level_30
#print axioms level_31
#print axioms level_32
#print axioms level_33
#print axioms level_34
#print axioms level_35
#print axioms level_36
#print axioms level_37
#print axioms level_38
#print axioms level_39
end M16GaussianCutoffAudit
