import M16ReactiveTERefinements

/-! Forty exact parameter specializations of the M16 TE fibre identities.
These are regression declarations, not forty independent general results. -/
noncomputable section
open MeasureTheory M16ReactiveTERefinements
namespace M16TEImpedanceAudit

theorem sample_01 : beta 2 3 1 = (6:ℝ)/1 ∧
    (normalFlux 2 3 (beta 2 3 1) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 1) 5).im = -(5:ℝ)/2 ∧
    excess 2 3 (beta 2 3 1) 5 = (15:ℝ)/2 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_02 : beta 2 3 2 = (6:ℝ)/2 ∧
    (normalFlux 2 3 (beta 2 3 2) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 2) 5).im = -(5:ℝ)/4 ∧
    excess 2 3 (beta 2 3 2) 5 = (15:ℝ)/8 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_03 : beta 2 3 3 = (6:ℝ)/3 ∧
    (normalFlux 2 3 (beta 2 3 3) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 3) 5).im = -(5:ℝ)/6 ∧
    excess 2 3 (beta 2 3 3) 5 = (15:ℝ)/18 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_04 : beta 2 3 4 = (6:ℝ)/4 ∧
    (normalFlux 2 3 (beta 2 3 4) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 4) 5).im = -(5:ℝ)/8 ∧
    excess 2 3 (beta 2 3 4) 5 = (15:ℝ)/32 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_05 : beta 2 3 5 = (6:ℝ)/5 ∧
    (normalFlux 2 3 (beta 2 3 5) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 5) 5).im = -(5:ℝ)/10 ∧
    excess 2 3 (beta 2 3 5) 5 = (15:ℝ)/50 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_06 : beta 2 3 6 = (6:ℝ)/6 ∧
    (normalFlux 2 3 (beta 2 3 6) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 6) 5).im = -(5:ℝ)/12 ∧
    excess 2 3 (beta 2 3 6) 5 = (15:ℝ)/72 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_07 : beta 2 3 7 = (6:ℝ)/7 ∧
    (normalFlux 2 3 (beta 2 3 7) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 7) 5).im = -(5:ℝ)/14 ∧
    excess 2 3 (beta 2 3 7) 5 = (15:ℝ)/98 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_08 : beta 2 3 8 = (6:ℝ)/8 ∧
    (normalFlux 2 3 (beta 2 3 8) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 8) 5).im = -(5:ℝ)/16 ∧
    excess 2 3 (beta 2 3 8) 5 = (15:ℝ)/128 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_09 : beta 2 3 9 = (6:ℝ)/9 ∧
    (normalFlux 2 3 (beta 2 3 9) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 9) 5).im = -(5:ℝ)/18 ∧
    excess 2 3 (beta 2 3 9) 5 = (15:ℝ)/162 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_10 : beta 2 3 10 = (6:ℝ)/10 ∧
    (normalFlux 2 3 (beta 2 3 10) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 10) 5).im = -(5:ℝ)/20 ∧
    excess 2 3 (beta 2 3 10) 5 = (15:ℝ)/200 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_11 : beta 2 3 11 = (6:ℝ)/11 ∧
    (normalFlux 2 3 (beta 2 3 11) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 11) 5).im = -(5:ℝ)/22 ∧
    excess 2 3 (beta 2 3 11) 5 = (15:ℝ)/242 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_12 : beta 2 3 12 = (6:ℝ)/12 ∧
    (normalFlux 2 3 (beta 2 3 12) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 12) 5).im = -(5:ℝ)/24 ∧
    excess 2 3 (beta 2 3 12) 5 = (15:ℝ)/288 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_13 : beta 2 3 13 = (6:ℝ)/13 ∧
    (normalFlux 2 3 (beta 2 3 13) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 13) 5).im = -(5:ℝ)/26 ∧
    excess 2 3 (beta 2 3 13) 5 = (15:ℝ)/338 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_14 : beta 2 3 14 = (6:ℝ)/14 ∧
    (normalFlux 2 3 (beta 2 3 14) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 14) 5).im = -(5:ℝ)/28 ∧
    excess 2 3 (beta 2 3 14) 5 = (15:ℝ)/392 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_15 : beta 2 3 15 = (6:ℝ)/15 ∧
    (normalFlux 2 3 (beta 2 3 15) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 15) 5).im = -(5:ℝ)/30 ∧
    excess 2 3 (beta 2 3 15) 5 = (15:ℝ)/450 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_16 : beta 2 3 16 = (6:ℝ)/16 ∧
    (normalFlux 2 3 (beta 2 3 16) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 16) 5).im = -(5:ℝ)/32 ∧
    excess 2 3 (beta 2 3 16) 5 = (15:ℝ)/512 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_17 : beta 2 3 17 = (6:ℝ)/17 ∧
    (normalFlux 2 3 (beta 2 3 17) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 17) 5).im = -(5:ℝ)/34 ∧
    excess 2 3 (beta 2 3 17) 5 = (15:ℝ)/578 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_18 : beta 2 3 18 = (6:ℝ)/18 ∧
    (normalFlux 2 3 (beta 2 3 18) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 18) 5).im = -(5:ℝ)/36 ∧
    excess 2 3 (beta 2 3 18) 5 = (15:ℝ)/648 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_19 : beta 2 3 19 = (6:ℝ)/19 ∧
    (normalFlux 2 3 (beta 2 3 19) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 19) 5).im = -(5:ℝ)/38 ∧
    excess 2 3 (beta 2 3 19) 5 = (15:ℝ)/722 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_20 : beta 2 3 20 = (6:ℝ)/20 ∧
    (normalFlux 2 3 (beta 2 3 20) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 20) 5).im = -(5:ℝ)/40 ∧
    excess 2 3 (beta 2 3 20) 5 = (15:ℝ)/800 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_21 : beta 2 3 21 = (6:ℝ)/21 ∧
    (normalFlux 2 3 (beta 2 3 21) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 21) 5).im = -(5:ℝ)/42 ∧
    excess 2 3 (beta 2 3 21) 5 = (15:ℝ)/882 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_22 : beta 2 3 22 = (6:ℝ)/22 ∧
    (normalFlux 2 3 (beta 2 3 22) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 22) 5).im = -(5:ℝ)/44 ∧
    excess 2 3 (beta 2 3 22) 5 = (15:ℝ)/968 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_23 : beta 2 3 23 = (6:ℝ)/23 ∧
    (normalFlux 2 3 (beta 2 3 23) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 23) 5).im = -(5:ℝ)/46 ∧
    excess 2 3 (beta 2 3 23) 5 = (15:ℝ)/1058 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_24 : beta 2 3 24 = (6:ℝ)/24 ∧
    (normalFlux 2 3 (beta 2 3 24) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 24) 5).im = -(5:ℝ)/48 ∧
    excess 2 3 (beta 2 3 24) 5 = (15:ℝ)/1152 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_25 : beta 2 3 25 = (6:ℝ)/25 ∧
    (normalFlux 2 3 (beta 2 3 25) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 25) 5).im = -(5:ℝ)/50 ∧
    excess 2 3 (beta 2 3 25) 5 = (15:ℝ)/1250 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_26 : beta 2 3 26 = (6:ℝ)/26 ∧
    (normalFlux 2 3 (beta 2 3 26) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 26) 5).im = -(5:ℝ)/52 ∧
    excess 2 3 (beta 2 3 26) 5 = (15:ℝ)/1352 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_27 : beta 2 3 27 = (6:ℝ)/27 ∧
    (normalFlux 2 3 (beta 2 3 27) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 27) 5).im = -(5:ℝ)/54 ∧
    excess 2 3 (beta 2 3 27) 5 = (15:ℝ)/1458 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_28 : beta 2 3 28 = (6:ℝ)/28 ∧
    (normalFlux 2 3 (beta 2 3 28) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 28) 5).im = -(5:ℝ)/56 ∧
    excess 2 3 (beta 2 3 28) 5 = (15:ℝ)/1568 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_29 : beta 2 3 29 = (6:ℝ)/29 ∧
    (normalFlux 2 3 (beta 2 3 29) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 29) 5).im = -(5:ℝ)/58 ∧
    excess 2 3 (beta 2 3 29) 5 = (15:ℝ)/1682 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_30 : beta 2 3 30 = (6:ℝ)/30 ∧
    (normalFlux 2 3 (beta 2 3 30) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 30) 5).im = -(5:ℝ)/60 ∧
    excess 2 3 (beta 2 3 30) 5 = (15:ℝ)/1800 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_31 : beta 2 3 31 = (6:ℝ)/31 ∧
    (normalFlux 2 3 (beta 2 3 31) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 31) 5).im = -(5:ℝ)/62 ∧
    excess 2 3 (beta 2 3 31) 5 = (15:ℝ)/1922 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_32 : beta 2 3 32 = (6:ℝ)/32 ∧
    (normalFlux 2 3 (beta 2 3 32) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 32) 5).im = -(5:ℝ)/64 ∧
    excess 2 3 (beta 2 3 32) 5 = (15:ℝ)/2048 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_33 : beta 2 3 33 = (6:ℝ)/33 ∧
    (normalFlux 2 3 (beta 2 3 33) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 33) 5).im = -(5:ℝ)/66 ∧
    excess 2 3 (beta 2 3 33) 5 = (15:ℝ)/2178 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_34 : beta 2 3 34 = (6:ℝ)/34 ∧
    (normalFlux 2 3 (beta 2 3 34) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 34) 5).im = -(5:ℝ)/68 ∧
    excess 2 3 (beta 2 3 34) 5 = (15:ℝ)/2312 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_35 : beta 2 3 35 = (6:ℝ)/35 ∧
    (normalFlux 2 3 (beta 2 3 35) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 35) 5).im = -(5:ℝ)/70 ∧
    excess 2 3 (beta 2 3 35) 5 = (15:ℝ)/2450 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_36 : beta 2 3 36 = (6:ℝ)/36 ∧
    (normalFlux 2 3 (beta 2 3 36) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 36) 5).im = -(5:ℝ)/72 ∧
    excess 2 3 (beta 2 3 36) 5 = (15:ℝ)/2592 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_37 : beta 2 3 37 = (6:ℝ)/37 ∧
    (normalFlux 2 3 (beta 2 3 37) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 37) 5).im = -(5:ℝ)/74 ∧
    excess 2 3 (beta 2 3 37) 5 = (15:ℝ)/2738 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_38 : beta 2 3 38 = (6:ℝ)/38 ∧
    (normalFlux 2 3 (beta 2 3 38) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 38) 5).im = -(5:ℝ)/76 ∧
    excess 2 3 (beta 2 3 38) 5 = (15:ℝ)/2888 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_39 : beta 2 3 39 = (6:ℝ)/39 ∧
    (normalFlux 2 3 (beta 2 3 39) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 39) 5).im = -(5:ℝ)/78 ∧
    excess 2 3 (beta 2 3 39) 5 = (15:ℝ)/3042 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

theorem sample_40 : beta 2 3 40 = (6:ℝ)/40 ∧
    (normalFlux 2 3 (beta 2 3 40) 5).re = 0 ∧
    (normalFlux 2 3 (beta 2 3 40) 5).im = -(5:ℝ)/80 ∧
    excess 2 3 (beta 2 3 40) 5 = (15:ℝ)/3200 := by
  norm_num [beta,normalFlux,Complex.mul_re,Complex.mul_im,excess]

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
end M16TEImpedanceAudit
