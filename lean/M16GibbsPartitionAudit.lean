import M16GibbsHolonomyRefinements

/-! Exact rational regression certificates for the partition formulas.
These are finite parameter checks, not independent general spectral theorems. -/
noncomputable section
open Manuscript16.V165 Manuscript16.MaxwellGibbsTail20261125 Manuscript16.MaxwellGibbsW1_20261125 Manuscript16.V166HolonomyPair
namespace M16GibbsPartitionAudit

theorem sample_01 : maxwellNorm ((1:ℝ)/2) = 80 ∧
    meanGap ((1:ℝ)/2) = (9:ℝ) / 5 ∧
    maxwellLaw ((1:ℝ)/2) 0 = (3:ℝ) / 20 ∧
    maxwellTailClosed ((1:ℝ)/2) 2 = (13:ℝ) / 20 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_02 : maxwellNorm ((2:ℝ)/3) = 252 ∧
    meanGap ((2:ℝ)/3) = (26:ℝ) / 7 ∧
    maxwellLaw ((2:ℝ)/3) 0 = (1:ℝ) / 21 ∧
    maxwellTailClosed ((2:ℝ)/3) 2 = (164:ℝ) / 189 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_03 : maxwellNorm ((3:ℝ)/4) = 576 ∧
    meanGap ((3:ℝ)/4) = (17:ℝ) / 3 ∧
    maxwellLaw ((3:ℝ)/4) 0 = (1:ℝ) / 48 ∧
    maxwellTailClosed ((3:ℝ)/4) 2 = (15:ℝ) / 16 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_04 : maxwellNorm ((4:ℝ)/5) = 1100 ∧
    meanGap ((4:ℝ)/5) = (84:ℝ) / 11 ∧
    maxwellLaw ((4:ℝ)/5) 0 = (3:ℝ) / 275 ∧
    maxwellTailClosed ((4:ℝ)/5) 2 = (1328:ℝ) / 1375 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_05 : maxwellNorm ((5:ℝ)/6) = 1872 ∧
    meanGap ((5:ℝ)/6) = (125:ℝ) / 13 ∧
    maxwellLaw ((5:ℝ)/6) 0 = (1:ℝ) / 156 ∧
    maxwellTailClosed ((5:ℝ)/6) 2 = (1375:ℝ) / 1404 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_06 : maxwellNorm ((6:ℝ)/7) = 2940 ∧
    meanGap ((6:ℝ)/7) = (58:ℝ) / 5 ∧
    maxwellLaw ((6:ℝ)/7) 0 = (1:ℝ) / 245 ∧
    maxwellTailClosed ((6:ℝ)/7) 2 = (1692:ℝ) / 1715 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_07 : maxwellNorm ((7:ℝ)/8) = 4352 ∧
    meanGap ((7:ℝ)/8) = (231:ℝ) / 17 ∧
    maxwellLaw ((7:ℝ)/8) 0 = (3:ℝ) / 1088 ∧
    maxwellTailClosed ((7:ℝ)/8) 2 = (539:ℝ) / 544 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_08 : maxwellNorm ((8:ℝ)/9) = 6156 ∧
    meanGap ((8:ℝ)/9) = (296:ℝ) / 19 ∧
    maxwellLaw ((8:ℝ)/9) 0 = (1:ℝ) / 513 ∧
    maxwellTailClosed ((8:ℝ)/9) 2 = (13760:ℝ) / 13851 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_09 : maxwellNorm ((9:ℝ)/10) = 8400 ∧
    meanGap ((9:ℝ)/10) = (123:ℝ) / 7 ∧
    maxwellLaw ((9:ℝ)/10) 0 = (1:ℝ) / 700 ∧
    maxwellTailClosed ((9:ℝ)/10) 2 = (3483:ℝ) / 3500 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_10 : maxwellNorm ((10:ℝ)/11) = 11132 ∧
    meanGap ((10:ℝ)/11) = (450:ℝ) / 23 ∧
    maxwellLaw ((10:ℝ)/11) 0 = (3:ℝ) / 2783 ∧
    maxwellTailClosed ((10:ℝ)/11) 2 = (30500:ℝ) / 30613 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_11 : maxwellNorm ((11:ℝ)/12) = 14400 ∧
    meanGap ((11:ℝ)/12) = (539:ℝ) / 25 ∧
    maxwellLaw ((11:ℝ)/12) 0 = (1:ℝ) / 1200 ∧
    maxwellTailClosed ((11:ℝ)/12) 2 = (10769:ℝ) / 10800 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_12 : maxwellNorm ((12:ℝ)/13) = 18252 ∧
    meanGap ((12:ℝ)/13) = (212:ℝ) / 9 ∧
    maxwellLaw ((12:ℝ)/13) 0 = (1:ℝ) / 1521 ∧
    maxwellTailClosed ((12:ℝ)/13) 2 = (2192:ℝ) / 2197 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_13 : maxwellNorm ((13:ℝ)/14) = 22736 ∧
    meanGap ((13:ℝ)/14) = (741:ℝ) / 29 ∧
    maxwellLaw ((13:ℝ)/14) 0 = (3:ℝ) / 5684 ∧
    maxwellTailClosed ((13:ℝ)/14) 2 = (39715:ℝ) / 39788 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_14 : maxwellNorm ((14:ℝ)/15) = 27900 ∧
    meanGap ((14:ℝ)/15) = (854:ℝ) / 31 ∧
    maxwellLaw ((14:ℝ)/15) 0 = (1:ℝ) / 2325 ∧
    maxwellTailClosed ((14:ℝ)/15) 2 = (104468:ℝ) / 104625 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_15 : maxwellNorm ((15:ℝ)/16) = 33792 ∧
    meanGap ((15:ℝ)/16) = (325:ℝ) / 11 ∧
    maxwellLaw ((15:ℝ)/16) 0 = (1:ℝ) / 2816 ∧
    maxwellTailClosed ((15:ℝ)/16) 2 = (5625:ℝ) / 5632 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_16 : maxwellNorm ((16:ℝ)/17) = 40460 ∧
    meanGap ((16:ℝ)/17) = (1104:ℝ) / 35 ∧
    maxwellLaw ((16:ℝ)/17) 0 = (3:ℝ) / 10115 ∧
    maxwellTailClosed ((16:ℝ)/17) 2 = (171776:ℝ) / 171955 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_17 : maxwellNorm ((17:ℝ)/18) = 47952 ∧
    meanGap ((17:ℝ)/18) = (1241:ℝ) / 37 ∧
    maxwellLaw ((17:ℝ)/18) 0 = (1:ℝ) / 3996 ∧
    maxwellTailClosed ((17:ℝ)/18) 2 = (107797:ℝ) / 107892 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_18 : maxwellNorm ((18:ℝ)/19) = 56316 ∧
    meanGap ((18:ℝ)/19) = (462:ℝ) / 13 ∧
    maxwellLaw ((18:ℝ)/19) 0 = (1:ℝ) / 4693 ∧
    maxwellTailClosed ((18:ℝ)/19) 2 = (89100:ℝ) / 89167 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_19 : maxwellNorm ((19:ℝ)/20) = 65600 ∧
    meanGap ((19:ℝ)/20) = (1539:ℝ) / 41 ∧
    maxwellLaw ((19:ℝ)/20) 0 = (3:ℝ) / 16400 ∧
    maxwellTailClosed ((19:ℝ)/20) 2 = (81947:ℝ) / 82000 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_20 : maxwellNorm ((20:ℝ)/21) = 75852 ∧
    meanGap ((20:ℝ)/21) = (1700:ℝ) / 43 ∧
    maxwellLaw ((20:ℝ)/21) 0 = (1:ℝ) / 6321 ∧
    maxwellTailClosed ((20:ℝ)/21) 2 = (398000:ℝ) / 398223 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_21 : maxwellNorm ((21:ℝ)/22) = 87120 ∧
    meanGap ((21:ℝ)/22) = (623:ℝ) / 15 ∧
    maxwellLaw ((21:ℝ)/22) 0 = (1:ℝ) / 7260 ∧
    maxwellTailClosed ((21:ℝ)/22) 2 = (26607:ℝ) / 26620 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_22 : maxwellNorm ((22:ℝ)/23) = 99452 ∧
    meanGap ((22:ℝ)/23) = (2046:ℝ) / 47 ∧
    maxwellLaw ((22:ℝ)/23) 0 = (3:ℝ) / 24863 ∧
    maxwellTailClosed ((22:ℝ)/23) 2 = (571604:ℝ) / 571849 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_23 : maxwellNorm ((23:ℝ)/24) = 112896 ∧
    meanGap ((23:ℝ)/24) = (2231:ℝ) / 49 ∧
    maxwellLaw ((23:ℝ)/24) 0 = (1:ℝ) / 9408 ∧
    maxwellTailClosed ((23:ℝ)/24) 2 = (2645:ℝ) / 2646 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_24 : maxwellNorm ((24:ℝ)/25) = 127500 ∧
    meanGap ((24:ℝ)/25) = (808:ℝ) / 17 ∧
    maxwellLaw ((24:ℝ)/25) 0 = (1:ℝ) / 10625 ∧
    maxwellTailClosed ((24:ℝ)/25) 2 = (265536:ℝ) / 265625 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_25 : maxwellNorm ((25:ℝ)/26) = 143312 ∧
    meanGap ((25:ℝ)/26) = (2625:ℝ) / 53 ∧
    maxwellLaw ((25:ℝ)/26) 0 = (3:ℝ) / 35828 ∧
    maxwellTailClosed ((25:ℝ)/26) 2 = (465625:ℝ) / 465764 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_26 : maxwellNorm ((26:ℝ)/27) = 160380 ∧
    meanGap ((26:ℝ)/27) = (2834:ℝ) / 55 ∧
    maxwellLaw ((26:ℝ)/27) 0 = (1:ℝ) / 13365 ∧
    maxwellTailClosed ((26:ℝ)/27) 2 = (1082276:ℝ) / 1082565 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_27 : maxwellNorm ((27:ℝ)/28) = 178752 ∧
    meanGap ((27:ℝ)/28) = (1017:ℝ) / 19 ∧
    maxwellLaw ((27:ℝ)/28) 0 = (1:ℝ) / 14896 ∧
    maxwellTailClosed ((27:ℝ)/28) 2 = (104247:ℝ) / 104272 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_28 : maxwellNorm ((28:ℝ)/29) = 198476 ∧
    meanGap ((28:ℝ)/29) = (3276:ℝ) / 59 ∧
    maxwellLaw ((28:ℝ)/29) 0 = (3:ℝ) / 49619 ∧
    maxwellTailClosed ((28:ℝ)/29) 2 = (1438640:ℝ) / 1438951 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_29 : maxwellNorm ((29:ℝ)/30) = 219600 ∧
    meanGap ((29:ℝ)/30) = (3509:ℝ) / 61 ∧
    maxwellLaw ((29:ℝ)/30) 0 = (1:ℝ) / 18300 ∧
    maxwellTailClosed ((29:ℝ)/30) 2 = (823339:ℝ) / 823500 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_30 : maxwellNorm ((30:ℝ)/31) = 242172 ∧
    meanGap ((30:ℝ)/31) = (1250:ℝ) / 21 ∧
    maxwellLaw ((30:ℝ)/31) 0 = (1:ℝ) / 20181 ∧
    maxwellTailClosed ((30:ℝ)/31) 2 = (208500:ℝ) / 208537 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_31 : maxwellNorm ((31:ℝ)/32) = 266240 ∧
    meanGap ((31:ℝ)/32) = (3999:ℝ) / 65 ∧
    maxwellLaw ((31:ℝ)/32) 0 = (3:ℝ) / 66560 ∧
    maxwellTailClosed ((31:ℝ)/32) 2 = (266197:ℝ) / 266240 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_32 : maxwellNorm ((32:ℝ)/33) = 291852 ∧
    meanGap ((32:ℝ)/33) = (4256:ℝ) / 67 ∧
    maxwellLaw ((32:ℝ)/33) 0 = (1:ℝ) / 24321 ∧
    maxwellTailClosed ((32:ℝ)/33) 2 = (2407424:ℝ) / 2407779 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_33 : maxwellNorm ((33:ℝ)/34) = 319056 ∧
    meanGap ((33:ℝ)/34) = (1507:ℝ) / 23 ∧
    maxwellLaw ((33:ℝ)/34) 0 = (1:ℝ) / 26588 ∧
    maxwellTailClosed ((33:ℝ)/34) 2 = (451935:ℝ) / 451996 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_34 : maxwellNorm ((34:ℝ)/35) = 347900 ∧
    meanGap ((34:ℝ)/35) = (4794:ℝ) / 71 ∧
    maxwellLaw ((34:ℝ)/35) 0 = (3:ℝ) / 86975 ∧
    maxwellTailClosed ((34:ℝ)/35) 2 = (3043748:ℝ) / 3044125 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_35 : maxwellNorm ((35:ℝ)/36) = 378432 ∧
    meanGap ((35:ℝ)/36) = (5075:ℝ) / 73 ∧
    maxwellLaw ((35:ℝ)/36) 0 = (1:ℝ) / 31536 ∧
    maxwellTailClosed ((35:ℝ)/36) 2 = (851375:ℝ) / 851472 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_36 : maxwellNorm ((36:ℝ)/37) = 410700 ∧
    meanGap ((36:ℝ)/37) = (1788:ℝ) / 25 ∧
    maxwellLaw ((36:ℝ)/37) 0 = (1:ℝ) / 34225 ∧
    maxwellTailClosed ((36:ℝ)/37) 2 = (1266192:ℝ) / 1266325 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_37 : maxwellNorm ((37:ℝ)/38) = 444752 ∧
    meanGap ((37:ℝ)/38) = (5661:ℝ) / 77 ∧
    maxwellLaw ((37:ℝ)/38) 0 = (3:ℝ) / 111188 ∧
    maxwellTailClosed ((37:ℝ)/38) 2 = (2112367:ℝ) / 2112572 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_38 : maxwellNorm ((38:ℝ)/39) = 480636 ∧
    meanGap ((38:ℝ)/39) = (5966:ℝ) / 79 ∧
    maxwellLaw ((38:ℝ)/39) 0 = (1:ℝ) / 40053 ∧
    maxwellTailClosed ((38:ℝ)/39) 2 = (4685780:ℝ) / 4686201 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_39 : maxwellNorm ((39:ℝ)/40) = 518400 ∧
    meanGap ((39:ℝ)/40) = (2093:ℝ) / 27 ∧
    maxwellLaw ((39:ℝ)/40) 0 = (1:ℝ) / 43200 ∧
    maxwellTailClosed ((39:ℝ)/40) 2 = (11999:ℝ) / 12000 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

theorem sample_40 : maxwellNorm ((40:ℝ)/41) = 558092 ∧
    meanGap ((40:ℝ)/41) = (6600:ℝ) / 83 ∧
    maxwellLaw ((40:ℝ)/41) 0 = (3:ℝ) / 139523 ∧
    maxwellTailClosed ((40:ℝ)/41) 2 = (5720000:ℝ) / 5720443 := by
  norm_num [maxwellNorm,meanGap,maxwellLaw,resonanceWeight,maxwellTailClosed]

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
end M16GibbsPartitionAudit
