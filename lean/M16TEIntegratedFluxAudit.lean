import M16ReactiveTERefinements

/-! Forty exact parameter specializations of the M16 TE fibre identities.
These are regression declarations, not forty independent general results. -/
noncomputable section
open MeasureTheory M16ReactiveTERefinements
namespace M16TEIntegratedFluxAudit

theorem sample_01 : (∫ z : ℝ in Set.Ioi 0, excess 2 1 3 6 * decay 3 z) = (9:ℝ)/8 ∧
    (normalFlux 2 1 3 6).im = -(9:ℝ)/2 ∧
    tangentFlux 2 1 5 6 = (15:ℝ)/2 := by
  rw [excess_integrated_closed 2 1 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_02 : (∫ z : ℝ in Set.Ioi 0, excess 2 2 3 6 * decay 3 z) = (9:ℝ)/16 ∧
    (normalFlux 2 2 3 6).im = -(9:ℝ)/4 ∧
    tangentFlux 2 2 5 6 = (15:ℝ)/4 := by
  rw [excess_integrated_closed 2 2 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_03 : (∫ z : ℝ in Set.Ioi 0, excess 2 3 3 6 * decay 3 z) = (9:ℝ)/24 ∧
    (normalFlux 2 3 3 6).im = -(9:ℝ)/6 ∧
    tangentFlux 2 3 5 6 = (15:ℝ)/6 := by
  rw [excess_integrated_closed 2 3 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_04 : (∫ z : ℝ in Set.Ioi 0, excess 2 4 3 6 * decay 3 z) = (9:ℝ)/32 ∧
    (normalFlux 2 4 3 6).im = -(9:ℝ)/8 ∧
    tangentFlux 2 4 5 6 = (15:ℝ)/8 := by
  rw [excess_integrated_closed 2 4 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_05 : (∫ z : ℝ in Set.Ioi 0, excess 2 5 3 6 * decay 3 z) = (9:ℝ)/40 ∧
    (normalFlux 2 5 3 6).im = -(9:ℝ)/10 ∧
    tangentFlux 2 5 5 6 = (15:ℝ)/10 := by
  rw [excess_integrated_closed 2 5 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_06 : (∫ z : ℝ in Set.Ioi 0, excess 2 6 3 6 * decay 3 z) = (9:ℝ)/48 ∧
    (normalFlux 2 6 3 6).im = -(9:ℝ)/12 ∧
    tangentFlux 2 6 5 6 = (15:ℝ)/12 := by
  rw [excess_integrated_closed 2 6 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_07 : (∫ z : ℝ in Set.Ioi 0, excess 2 7 3 6 * decay 3 z) = (9:ℝ)/56 ∧
    (normalFlux 2 7 3 6).im = -(9:ℝ)/14 ∧
    tangentFlux 2 7 5 6 = (15:ℝ)/14 := by
  rw [excess_integrated_closed 2 7 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_08 : (∫ z : ℝ in Set.Ioi 0, excess 2 8 3 6 * decay 3 z) = (9:ℝ)/64 ∧
    (normalFlux 2 8 3 6).im = -(9:ℝ)/16 ∧
    tangentFlux 2 8 5 6 = (15:ℝ)/16 := by
  rw [excess_integrated_closed 2 8 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_09 : (∫ z : ℝ in Set.Ioi 0, excess 2 9 3 6 * decay 3 z) = (9:ℝ)/72 ∧
    (normalFlux 2 9 3 6).im = -(9:ℝ)/18 ∧
    tangentFlux 2 9 5 6 = (15:ℝ)/18 := by
  rw [excess_integrated_closed 2 9 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_10 : (∫ z : ℝ in Set.Ioi 0, excess 2 10 3 6 * decay 3 z) = (9:ℝ)/80 ∧
    (normalFlux 2 10 3 6).im = -(9:ℝ)/20 ∧
    tangentFlux 2 10 5 6 = (15:ℝ)/20 := by
  rw [excess_integrated_closed 2 10 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_11 : (∫ z : ℝ in Set.Ioi 0, excess 2 11 3 6 * decay 3 z) = (9:ℝ)/88 ∧
    (normalFlux 2 11 3 6).im = -(9:ℝ)/22 ∧
    tangentFlux 2 11 5 6 = (15:ℝ)/22 := by
  rw [excess_integrated_closed 2 11 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_12 : (∫ z : ℝ in Set.Ioi 0, excess 2 12 3 6 * decay 3 z) = (9:ℝ)/96 ∧
    (normalFlux 2 12 3 6).im = -(9:ℝ)/24 ∧
    tangentFlux 2 12 5 6 = (15:ℝ)/24 := by
  rw [excess_integrated_closed 2 12 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_13 : (∫ z : ℝ in Set.Ioi 0, excess 2 13 3 6 * decay 3 z) = (9:ℝ)/104 ∧
    (normalFlux 2 13 3 6).im = -(9:ℝ)/26 ∧
    tangentFlux 2 13 5 6 = (15:ℝ)/26 := by
  rw [excess_integrated_closed 2 13 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_14 : (∫ z : ℝ in Set.Ioi 0, excess 2 14 3 6 * decay 3 z) = (9:ℝ)/112 ∧
    (normalFlux 2 14 3 6).im = -(9:ℝ)/28 ∧
    tangentFlux 2 14 5 6 = (15:ℝ)/28 := by
  rw [excess_integrated_closed 2 14 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_15 : (∫ z : ℝ in Set.Ioi 0, excess 2 15 3 6 * decay 3 z) = (9:ℝ)/120 ∧
    (normalFlux 2 15 3 6).im = -(9:ℝ)/30 ∧
    tangentFlux 2 15 5 6 = (15:ℝ)/30 := by
  rw [excess_integrated_closed 2 15 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_16 : (∫ z : ℝ in Set.Ioi 0, excess 2 16 3 6 * decay 3 z) = (9:ℝ)/128 ∧
    (normalFlux 2 16 3 6).im = -(9:ℝ)/32 ∧
    tangentFlux 2 16 5 6 = (15:ℝ)/32 := by
  rw [excess_integrated_closed 2 16 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_17 : (∫ z : ℝ in Set.Ioi 0, excess 2 17 3 6 * decay 3 z) = (9:ℝ)/136 ∧
    (normalFlux 2 17 3 6).im = -(9:ℝ)/34 ∧
    tangentFlux 2 17 5 6 = (15:ℝ)/34 := by
  rw [excess_integrated_closed 2 17 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_18 : (∫ z : ℝ in Set.Ioi 0, excess 2 18 3 6 * decay 3 z) = (9:ℝ)/144 ∧
    (normalFlux 2 18 3 6).im = -(9:ℝ)/36 ∧
    tangentFlux 2 18 5 6 = (15:ℝ)/36 := by
  rw [excess_integrated_closed 2 18 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_19 : (∫ z : ℝ in Set.Ioi 0, excess 2 19 3 6 * decay 3 z) = (9:ℝ)/152 ∧
    (normalFlux 2 19 3 6).im = -(9:ℝ)/38 ∧
    tangentFlux 2 19 5 6 = (15:ℝ)/38 := by
  rw [excess_integrated_closed 2 19 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_20 : (∫ z : ℝ in Set.Ioi 0, excess 2 20 3 6 * decay 3 z) = (9:ℝ)/160 ∧
    (normalFlux 2 20 3 6).im = -(9:ℝ)/40 ∧
    tangentFlux 2 20 5 6 = (15:ℝ)/40 := by
  rw [excess_integrated_closed 2 20 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_21 : (∫ z : ℝ in Set.Ioi 0, excess 2 21 3 6 * decay 3 z) = (9:ℝ)/168 ∧
    (normalFlux 2 21 3 6).im = -(9:ℝ)/42 ∧
    tangentFlux 2 21 5 6 = (15:ℝ)/42 := by
  rw [excess_integrated_closed 2 21 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_22 : (∫ z : ℝ in Set.Ioi 0, excess 2 22 3 6 * decay 3 z) = (9:ℝ)/176 ∧
    (normalFlux 2 22 3 6).im = -(9:ℝ)/44 ∧
    tangentFlux 2 22 5 6 = (15:ℝ)/44 := by
  rw [excess_integrated_closed 2 22 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_23 : (∫ z : ℝ in Set.Ioi 0, excess 2 23 3 6 * decay 3 z) = (9:ℝ)/184 ∧
    (normalFlux 2 23 3 6).im = -(9:ℝ)/46 ∧
    tangentFlux 2 23 5 6 = (15:ℝ)/46 := by
  rw [excess_integrated_closed 2 23 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_24 : (∫ z : ℝ in Set.Ioi 0, excess 2 24 3 6 * decay 3 z) = (9:ℝ)/192 ∧
    (normalFlux 2 24 3 6).im = -(9:ℝ)/48 ∧
    tangentFlux 2 24 5 6 = (15:ℝ)/48 := by
  rw [excess_integrated_closed 2 24 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_25 : (∫ z : ℝ in Set.Ioi 0, excess 2 25 3 6 * decay 3 z) = (9:ℝ)/200 ∧
    (normalFlux 2 25 3 6).im = -(9:ℝ)/50 ∧
    tangentFlux 2 25 5 6 = (15:ℝ)/50 := by
  rw [excess_integrated_closed 2 25 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_26 : (∫ z : ℝ in Set.Ioi 0, excess 2 26 3 6 * decay 3 z) = (9:ℝ)/208 ∧
    (normalFlux 2 26 3 6).im = -(9:ℝ)/52 ∧
    tangentFlux 2 26 5 6 = (15:ℝ)/52 := by
  rw [excess_integrated_closed 2 26 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_27 : (∫ z : ℝ in Set.Ioi 0, excess 2 27 3 6 * decay 3 z) = (9:ℝ)/216 ∧
    (normalFlux 2 27 3 6).im = -(9:ℝ)/54 ∧
    tangentFlux 2 27 5 6 = (15:ℝ)/54 := by
  rw [excess_integrated_closed 2 27 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_28 : (∫ z : ℝ in Set.Ioi 0, excess 2 28 3 6 * decay 3 z) = (9:ℝ)/224 ∧
    (normalFlux 2 28 3 6).im = -(9:ℝ)/56 ∧
    tangentFlux 2 28 5 6 = (15:ℝ)/56 := by
  rw [excess_integrated_closed 2 28 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_29 : (∫ z : ℝ in Set.Ioi 0, excess 2 29 3 6 * decay 3 z) = (9:ℝ)/232 ∧
    (normalFlux 2 29 3 6).im = -(9:ℝ)/58 ∧
    tangentFlux 2 29 5 6 = (15:ℝ)/58 := by
  rw [excess_integrated_closed 2 29 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_30 : (∫ z : ℝ in Set.Ioi 0, excess 2 30 3 6 * decay 3 z) = (9:ℝ)/240 ∧
    (normalFlux 2 30 3 6).im = -(9:ℝ)/60 ∧
    tangentFlux 2 30 5 6 = (15:ℝ)/60 := by
  rw [excess_integrated_closed 2 30 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_31 : (∫ z : ℝ in Set.Ioi 0, excess 2 31 3 6 * decay 3 z) = (9:ℝ)/248 ∧
    (normalFlux 2 31 3 6).im = -(9:ℝ)/62 ∧
    tangentFlux 2 31 5 6 = (15:ℝ)/62 := by
  rw [excess_integrated_closed 2 31 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_32 : (∫ z : ℝ in Set.Ioi 0, excess 2 32 3 6 * decay 3 z) = (9:ℝ)/256 ∧
    (normalFlux 2 32 3 6).im = -(9:ℝ)/64 ∧
    tangentFlux 2 32 5 6 = (15:ℝ)/64 := by
  rw [excess_integrated_closed 2 32 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_33 : (∫ z : ℝ in Set.Ioi 0, excess 2 33 3 6 * decay 3 z) = (9:ℝ)/264 ∧
    (normalFlux 2 33 3 6).im = -(9:ℝ)/66 ∧
    tangentFlux 2 33 5 6 = (15:ℝ)/66 := by
  rw [excess_integrated_closed 2 33 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_34 : (∫ z : ℝ in Set.Ioi 0, excess 2 34 3 6 * decay 3 z) = (9:ℝ)/272 ∧
    (normalFlux 2 34 3 6).im = -(9:ℝ)/68 ∧
    tangentFlux 2 34 5 6 = (15:ℝ)/68 := by
  rw [excess_integrated_closed 2 34 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_35 : (∫ z : ℝ in Set.Ioi 0, excess 2 35 3 6 * decay 3 z) = (9:ℝ)/280 ∧
    (normalFlux 2 35 3 6).im = -(9:ℝ)/70 ∧
    tangentFlux 2 35 5 6 = (15:ℝ)/70 := by
  rw [excess_integrated_closed 2 35 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_36 : (∫ z : ℝ in Set.Ioi 0, excess 2 36 3 6 * decay 3 z) = (9:ℝ)/288 ∧
    (normalFlux 2 36 3 6).im = -(9:ℝ)/72 ∧
    tangentFlux 2 36 5 6 = (15:ℝ)/72 := by
  rw [excess_integrated_closed 2 36 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_37 : (∫ z : ℝ in Set.Ioi 0, excess 2 37 3 6 * decay 3 z) = (9:ℝ)/296 ∧
    (normalFlux 2 37 3 6).im = -(9:ℝ)/74 ∧
    tangentFlux 2 37 5 6 = (15:ℝ)/74 := by
  rw [excess_integrated_closed 2 37 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_38 : (∫ z : ℝ in Set.Ioi 0, excess 2 38 3 6 * decay 3 z) = (9:ℝ)/304 ∧
    (normalFlux 2 38 3 6).im = -(9:ℝ)/76 ∧
    tangentFlux 2 38 5 6 = (15:ℝ)/76 := by
  rw [excess_integrated_closed 2 38 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_39 : (∫ z : ℝ in Set.Ioi 0, excess 2 39 3 6 * decay 3 z) = (9:ℝ)/312 ∧
    (normalFlux 2 39 3 6).im = -(9:ℝ)/78 ∧
    tangentFlux 2 39 5 6 = (15:ℝ)/78 := by
  rw [excess_integrated_closed 2 39 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

theorem sample_40 : (∫ z : ℝ in Set.Ioi 0, excess 2 40 3 6 * decay 3 z) = (9:ℝ)/320 ∧
    (normalFlux 2 40 3 6).im = -(9:ℝ)/80 ∧
    tangentFlux 2 40 5 6 = (15:ℝ)/80 := by
  rw [excess_integrated_closed 2 40 3 6 (by norm_num) (by norm_num) (by norm_num),normalFlux_imaginary]
  norm_num [tangentFlux]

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
end M16TEIntegratedFluxAudit
