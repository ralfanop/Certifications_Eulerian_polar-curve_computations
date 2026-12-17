import M16ReactiveTERefinements

/-! Forty exact parameter specializations of the M16 TE fibre identities.
These are regression declarations, not forty independent general results. -/
noncomputable section
open MeasureTheory M16ReactiveTERefinements
namespace M16TENormalProfileAudit

theorem sample_01 (z : ℝ) :
    decay 1 (z+1) = decay 1 z * Real.exp (-2) ∧
    HasDerivAt (decay 1) (-2*decay 1 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 1 z using 1 <;> norm_num

theorem sample_02 (z : ℝ) :
    decay 2 (z+1) = decay 2 z * Real.exp (-4) ∧
    HasDerivAt (decay 2) (-4*decay 2 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 2 z using 1 <;> norm_num

theorem sample_03 (z : ℝ) :
    decay 3 (z+1) = decay 3 z * Real.exp (-6) ∧
    HasDerivAt (decay 3) (-6*decay 3 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 3 z using 1 <;> norm_num

theorem sample_04 (z : ℝ) :
    decay 4 (z+1) = decay 4 z * Real.exp (-8) ∧
    HasDerivAt (decay 4) (-8*decay 4 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 4 z using 1 <;> norm_num

theorem sample_05 (z : ℝ) :
    decay 5 (z+1) = decay 5 z * Real.exp (-10) ∧
    HasDerivAt (decay 5) (-10*decay 5 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 5 z using 1 <;> norm_num

theorem sample_06 (z : ℝ) :
    decay 6 (z+1) = decay 6 z * Real.exp (-12) ∧
    HasDerivAt (decay 6) (-12*decay 6 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 6 z using 1 <;> norm_num

theorem sample_07 (z : ℝ) :
    decay 7 (z+1) = decay 7 z * Real.exp (-14) ∧
    HasDerivAt (decay 7) (-14*decay 7 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 7 z using 1 <;> norm_num

theorem sample_08 (z : ℝ) :
    decay 8 (z+1) = decay 8 z * Real.exp (-16) ∧
    HasDerivAt (decay 8) (-16*decay 8 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 8 z using 1 <;> norm_num

theorem sample_09 (z : ℝ) :
    decay 9 (z+1) = decay 9 z * Real.exp (-18) ∧
    HasDerivAt (decay 9) (-18*decay 9 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 9 z using 1 <;> norm_num

theorem sample_10 (z : ℝ) :
    decay 10 (z+1) = decay 10 z * Real.exp (-20) ∧
    HasDerivAt (decay 10) (-20*decay 10 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 10 z using 1 <;> norm_num

theorem sample_11 (z : ℝ) :
    decay 11 (z+1) = decay 11 z * Real.exp (-22) ∧
    HasDerivAt (decay 11) (-22*decay 11 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 11 z using 1 <;> norm_num

theorem sample_12 (z : ℝ) :
    decay 12 (z+1) = decay 12 z * Real.exp (-24) ∧
    HasDerivAt (decay 12) (-24*decay 12 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 12 z using 1 <;> norm_num

theorem sample_13 (z : ℝ) :
    decay 13 (z+1) = decay 13 z * Real.exp (-26) ∧
    HasDerivAt (decay 13) (-26*decay 13 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 13 z using 1 <;> norm_num

theorem sample_14 (z : ℝ) :
    decay 14 (z+1) = decay 14 z * Real.exp (-28) ∧
    HasDerivAt (decay 14) (-28*decay 14 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 14 z using 1 <;> norm_num

theorem sample_15 (z : ℝ) :
    decay 15 (z+1) = decay 15 z * Real.exp (-30) ∧
    HasDerivAt (decay 15) (-30*decay 15 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 15 z using 1 <;> norm_num

theorem sample_16 (z : ℝ) :
    decay 16 (z+1) = decay 16 z * Real.exp (-32) ∧
    HasDerivAt (decay 16) (-32*decay 16 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 16 z using 1 <;> norm_num

theorem sample_17 (z : ℝ) :
    decay 17 (z+1) = decay 17 z * Real.exp (-34) ∧
    HasDerivAt (decay 17) (-34*decay 17 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 17 z using 1 <;> norm_num

theorem sample_18 (z : ℝ) :
    decay 18 (z+1) = decay 18 z * Real.exp (-36) ∧
    HasDerivAt (decay 18) (-36*decay 18 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 18 z using 1 <;> norm_num

theorem sample_19 (z : ℝ) :
    decay 19 (z+1) = decay 19 z * Real.exp (-38) ∧
    HasDerivAt (decay 19) (-38*decay 19 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 19 z using 1 <;> norm_num

theorem sample_20 (z : ℝ) :
    decay 20 (z+1) = decay 20 z * Real.exp (-40) ∧
    HasDerivAt (decay 20) (-40*decay 20 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 20 z using 1 <;> norm_num

theorem sample_21 (z : ℝ) :
    decay 21 (z+1) = decay 21 z * Real.exp (-42) ∧
    HasDerivAt (decay 21) (-42*decay 21 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 21 z using 1 <;> norm_num

theorem sample_22 (z : ℝ) :
    decay 22 (z+1) = decay 22 z * Real.exp (-44) ∧
    HasDerivAt (decay 22) (-44*decay 22 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 22 z using 1 <;> norm_num

theorem sample_23 (z : ℝ) :
    decay 23 (z+1) = decay 23 z * Real.exp (-46) ∧
    HasDerivAt (decay 23) (-46*decay 23 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 23 z using 1 <;> norm_num

theorem sample_24 (z : ℝ) :
    decay 24 (z+1) = decay 24 z * Real.exp (-48) ∧
    HasDerivAt (decay 24) (-48*decay 24 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 24 z using 1 <;> norm_num

theorem sample_25 (z : ℝ) :
    decay 25 (z+1) = decay 25 z * Real.exp (-50) ∧
    HasDerivAt (decay 25) (-50*decay 25 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 25 z using 1 <;> norm_num

theorem sample_26 (z : ℝ) :
    decay 26 (z+1) = decay 26 z * Real.exp (-52) ∧
    HasDerivAt (decay 26) (-52*decay 26 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 26 z using 1 <;> norm_num

theorem sample_27 (z : ℝ) :
    decay 27 (z+1) = decay 27 z * Real.exp (-54) ∧
    HasDerivAt (decay 27) (-54*decay 27 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 27 z using 1 <;> norm_num

theorem sample_28 (z : ℝ) :
    decay 28 (z+1) = decay 28 z * Real.exp (-56) ∧
    HasDerivAt (decay 28) (-56*decay 28 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 28 z using 1 <;> norm_num

theorem sample_29 (z : ℝ) :
    decay 29 (z+1) = decay 29 z * Real.exp (-58) ∧
    HasDerivAt (decay 29) (-58*decay 29 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 29 z using 1 <;> norm_num

theorem sample_30 (z : ℝ) :
    decay 30 (z+1) = decay 30 z * Real.exp (-60) ∧
    HasDerivAt (decay 30) (-60*decay 30 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 30 z using 1 <;> norm_num

theorem sample_31 (z : ℝ) :
    decay 31 (z+1) = decay 31 z * Real.exp (-62) ∧
    HasDerivAt (decay 31) (-62*decay 31 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 31 z using 1 <;> norm_num

theorem sample_32 (z : ℝ) :
    decay 32 (z+1) = decay 32 z * Real.exp (-64) ∧
    HasDerivAt (decay 32) (-64*decay 32 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 32 z using 1 <;> norm_num

theorem sample_33 (z : ℝ) :
    decay 33 (z+1) = decay 33 z * Real.exp (-66) ∧
    HasDerivAt (decay 33) (-66*decay 33 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 33 z using 1 <;> norm_num

theorem sample_34 (z : ℝ) :
    decay 34 (z+1) = decay 34 z * Real.exp (-68) ∧
    HasDerivAt (decay 34) (-68*decay 34 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 34 z using 1 <;> norm_num

theorem sample_35 (z : ℝ) :
    decay 35 (z+1) = decay 35 z * Real.exp (-70) ∧
    HasDerivAt (decay 35) (-70*decay 35 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 35 z using 1 <;> norm_num

theorem sample_36 (z : ℝ) :
    decay 36 (z+1) = decay 36 z * Real.exp (-72) ∧
    HasDerivAt (decay 36) (-72*decay 36 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 36 z using 1 <;> norm_num

theorem sample_37 (z : ℝ) :
    decay 37 (z+1) = decay 37 z * Real.exp (-74) ∧
    HasDerivAt (decay 37) (-74*decay 37 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 37 z using 1 <;> norm_num

theorem sample_38 (z : ℝ) :
    decay 38 (z+1) = decay 38 z * Real.exp (-76) ∧
    HasDerivAt (decay 38) (-76*decay 38 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 38 z using 1 <;> norm_num

theorem sample_39 (z : ℝ) :
    decay 39 (z+1) = decay 39 z * Real.exp (-78) ∧
    HasDerivAt (decay 39) (-78*decay 39 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 39 z using 1 <;> norm_num

theorem sample_40 (z : ℝ) :
    decay 40 (z+1) = decay 40 z * Real.exp (-80) ∧
    HasDerivAt (decay 40) (-80*decay 40 z) z := by
  constructor
  · rw [decay_shift]
    congr 1
    norm_num [decay]
  · convert decay_derivative 40 z using 1 <;> norm_num

#print axioms sample_01
#print axioms sample_02
#print axioms sample_03
#print axioms sample_04
#print axioms sample_05
#print axioms sample_06
#print axioms sample_07
#print axioms sample_08
#print axioms sample_09
#print axioms sample_10
#print axioms sample_11
#print axioms sample_12
#print axioms sample_13
#print axioms sample_14
#print axioms sample_15
#print axioms sample_16
#print axioms sample_17
#print axioms sample_18
#print axioms sample_19
#print axioms sample_20
#print axioms sample_21
#print axioms sample_22
#print axioms sample_23
#print axioms sample_24
#print axioms sample_25
#print axioms sample_26
#print axioms sample_27
#print axioms sample_28
#print axioms sample_29
#print axioms sample_30
#print axioms sample_31
#print axioms sample_32
#print axioms sample_33
#print axioms sample_34
#print axioms sample_35
#print axioms sample_36
#print axioms sample_37
#print axioms sample_38
#print axioms sample_39
#print axioms sample_40
end M16TENormalProfileAudit
