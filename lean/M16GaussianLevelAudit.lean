import M16GaussianResonance

/-! Exact finite specialization audit of the M16 Gaussian resonance model.
The parameter t is symbolic; these are indexed regression declarations,
not independent general theorems. -/
noncomputable section
open M16GaussianResonance Manuscript16.V166L2SpectralInverse
namespace M16GaussianLevelAudit

theorem level_00 (t : ℝ) : gaussian t 1 = gaussian t 0 * Real.exp (-5*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_01 (t : ℝ) : gaussian t 2 = gaussian t 1 * Real.exp (-7*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_02 (t : ℝ) : gaussian t 3 = gaussian t 2 * Real.exp (-9*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_03 (t : ℝ) : gaussian t 4 = gaussian t 3 * Real.exp (-11*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_04 (t : ℝ) : gaussian t 5 = gaussian t 4 * Real.exp (-13*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_05 (t : ℝ) : gaussian t 6 = gaussian t 5 * Real.exp (-15*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_06 (t : ℝ) : gaussian t 7 = gaussian t 6 * Real.exp (-17*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_07 (t : ℝ) : gaussian t 8 = gaussian t 7 * Real.exp (-19*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_08 (t : ℝ) : gaussian t 9 = gaussian t 8 * Real.exp (-21*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_09 (t : ℝ) : gaussian t 10 = gaussian t 9 * Real.exp (-23*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_10 (t : ℝ) : gaussian t 11 = gaussian t 10 * Real.exp (-25*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_11 (t : ℝ) : gaussian t 12 = gaussian t 11 * Real.exp (-27*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_12 (t : ℝ) : gaussian t 13 = gaussian t 12 * Real.exp (-29*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_13 (t : ℝ) : gaussian t 14 = gaussian t 13 * Real.exp (-31*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_14 (t : ℝ) : gaussian t 15 = gaussian t 14 * Real.exp (-33*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_15 (t : ℝ) : gaussian t 16 = gaussian t 15 * Real.exp (-35*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_16 (t : ℝ) : gaussian t 17 = gaussian t 16 * Real.exp (-37*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_17 (t : ℝ) : gaussian t 18 = gaussian t 17 * Real.exp (-39*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_18 (t : ℝ) : gaussian t 19 = gaussian t 18 * Real.exp (-41*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_19 (t : ℝ) : gaussian t 20 = gaussian t 19 * Real.exp (-43*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_20 (t : ℝ) : gaussian t 21 = gaussian t 20 * Real.exp (-45*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_21 (t : ℝ) : gaussian t 22 = gaussian t 21 * Real.exp (-47*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_22 (t : ℝ) : gaussian t 23 = gaussian t 22 * Real.exp (-49*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_23 (t : ℝ) : gaussian t 24 = gaussian t 23 * Real.exp (-51*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_24 (t : ℝ) : gaussian t 25 = gaussian t 24 * Real.exp (-53*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_25 (t : ℝ) : gaussian t 26 = gaussian t 25 * Real.exp (-55*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_26 (t : ℝ) : gaussian t 27 = gaussian t 26 * Real.exp (-57*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_27 (t : ℝ) : gaussian t 28 = gaussian t 27 * Real.exp (-59*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_28 (t : ℝ) : gaussian t 29 = gaussian t 28 * Real.exp (-61*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_29 (t : ℝ) : gaussian t 30 = gaussian t 29 * Real.exp (-63*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_30 (t : ℝ) : gaussian t 31 = gaussian t 30 * Real.exp (-65*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_31 (t : ℝ) : gaussian t 32 = gaussian t 31 * Real.exp (-67*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_32 (t : ℝ) : gaussian t 33 = gaussian t 32 * Real.exp (-69*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_33 (t : ℝ) : gaussian t 34 = gaussian t 33 * Real.exp (-71*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_34 (t : ℝ) : gaussian t 35 = gaussian t 34 * Real.exp (-73*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_35 (t : ℝ) : gaussian t 36 = gaussian t 35 * Real.exp (-75*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_36 (t : ℝ) : gaussian t 37 = gaussian t 36 * Real.exp (-77*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_37 (t : ℝ) : gaussian t 38 = gaussian t 37 * Real.exp (-79*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_38 (t : ℝ) : gaussian t 39 = gaussian t 38 * Real.exp (-81*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem level_39 (t : ℝ) : gaussian t 40 = gaussian t 39 * Real.exp (-83*t) := by
  unfold gaussian
  rw [← Real.exp_add]
  congr 1
  push_cast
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
end M16GaussianLevelAudit
