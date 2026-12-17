import M16GibbsHolonomyRefinements

/-! Exact rational regression certificates for the coupling formulas.
These are finite parameter checks, not independent general spectral theorems. -/
noncomputable section
open Manuscript16.V165 Manuscript16.MaxwellGibbsTail20261125 Manuscript16.MaxwellGibbsW1_20261125 Manuscript16.V166HolonomyPair
namespace M16GibbsCouplingAudit

theorem sample_01 : optMass ((1:ℝ)/2) 2 5 = (9:ℝ) / 640 ∧
    optMass ((1:ℝ)/2) 3 5 = (7:ℝ) / 640 ∧
    optMass ((1:ℝ)/2) 2 2 = (3:ℝ) / 80 ∧
    optMass ((1:ℝ)/2) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_02 : optMass ((1:ℝ)/3) 2 5 = (1:ℝ) / 243 ∧
    optMass ((1:ℝ)/3) 3 5 = (7:ℝ) / 2187 ∧
    optMass ((1:ℝ)/3) 2 2 = (1:ℝ) / 27 ∧
    optMass ((1:ℝ)/3) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_03 : optMass ((1:ℝ)/4) 2 5 = (243:ℝ) / 180224 ∧
    optMass ((1:ℝ)/4) 3 5 = (189:ℝ) / 180224 ∧
    optMass ((1:ℝ)/4) 2 2 = (81:ℝ) / 2816 ∧
    optMass ((1:ℝ)/4) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_04 : optMass ((1:ℝ)/5) 2 5 = (288:ℝ) / 546875 ∧
    optMass ((1:ℝ)/5) 3 5 = (32:ℝ) / 78125 ∧
    optMass ((1:ℝ)/5) 2 2 = (96:ℝ) / 4375 ∧
    optMass ((1:ℝ)/5) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_05 : optMass ((1:ℝ)/6) 2 5 = (125:ℝ) / 528768 ∧
    optMass ((1:ℝ)/6) 3 5 = (875:ℝ) / 4758912 ∧
    optMass ((1:ℝ)/6) 2 2 = (125:ℝ) / 7344 ∧
    optMass ((1:ℝ)/6) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_06 : optMass ((1:ℝ)/7) 2 5 = (486:ℝ) / 4117715 ∧
    optMass ((1:ℝ)/7) 3 5 = (54:ℝ) / 588245 ∧
    optMass ((1:ℝ)/7) 2 2 = (162:ℝ) / 12005 ∧
    optMass ((1:ℝ)/7) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_07 : optMass ((1:ℝ)/8) 2 5 = (3087:ℝ) / 48234496 ∧
    optMass ((1:ℝ)/8) 3 5 = (2401:ℝ) / 48234496 ∧
    optMass ((1:ℝ)/8) 2 2 = (1029:ℝ) / 94208 ∧
    optMass ((1:ℝ)/8) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_08 : optMass ((1:ℝ)/9) 2 5 = (256:ℝ) / 6908733 ∧
    optMass ((1:ℝ)/9) 3 5 = (1792:ℝ) / 62178597 ∧
    optMass ((1:ℝ)/9) 2 2 = (256:ℝ) / 28431 ∧
    optMass ((1:ℝ)/9) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_09 : optMass ((1:ℝ)/10) 2 5 = (6561:ℝ) / 290000000 ∧
    optMass ((1:ℝ)/10) 3 5 = (5103:ℝ) / 290000000 ∧
    optMass ((1:ℝ)/10) 2 2 = (2187:ℝ) / 290000 ∧
    optMass ((1:ℝ)/10) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_10 : optMass ((1:ℝ)/11) 2 5 = (1125:ℝ) / 77948684 ∧
    optMass ((1:ℝ)/11) 3 5 = (875:ℝ) / 77948684 ∧
    optMass ((1:ℝ)/11) 2 2 = (375:ℝ) / 58564 ∧
    optMass ((1:ℝ)/11) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_11 : optMass ((1:ℝ)/12) 2 5 = (1331:ℝ) / 139345920 ∧
    optMass ((1:ℝ)/12) 3 5 = (1331:ℝ) / 179159040 ∧
    optMass ((1:ℝ)/12) 2 2 = (1331:ℝ) / 241920 ∧
    optMass ((1:ℝ)/12) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_12 : optMass ((1:ℝ)/13) 2 5 = (7776:ℝ) / 1192221823 ∧
    optMass ((1:ℝ)/13) 3 5 = (6048:ℝ) / 1192221823 ∧
    optMass ((1:ℝ)/13) 2 2 = (2592:ℝ) / 542659 ∧
    optMass ((1:ℝ)/13) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_13 : optMass ((1:ℝ)/14) 2 5 = (19773:ℝ) / 4321953664 ∧
    optMass ((1:ℝ)/14) 3 5 = (2197:ℝ) / 617421952 ∧
    optMass ((1:ℝ)/14) 2 2 = (6591:ℝ) / 1575056 ∧
    optMass ((1:ℝ)/14) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_14 : optMass ((1:ℝ)/15) 2 5 = (686:ℝ) / 208828125 ∧
    optMass ((1:ℝ)/15) 3 5 = (4802:ℝ) / 1879453125 ∧
    optMass ((1:ℝ)/15) 2 2 = (686:ℝ) / 185625 ∧
    optMass ((1:ℝ)/15) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_15 : optMass ((1:ℝ)/16) 2 5 = (30375:ℝ) / 12616466432 ∧
    optMass ((1:ℝ)/16) 3 5 = (23625:ℝ) / 12616466432 ∧
    optMass ((1:ℝ)/16) 2 2 = (10125:ℝ) / 3080192 ∧
    optMass ((1:ℝ)/16) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_16 : optMass ((1:ℝ)/17) 2 5 = (18432:ℝ) / 10258466825 ∧
    optMass ((1:ℝ)/17) 3 5 = (14336:ℝ) / 10258466825 ∧
    optMass ((1:ℝ)/17) 2 2 = (6144:ℝ) / 2088025 ∧
    optMass ((1:ℝ)/17) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_17 : optMass ((1:ℝ)/18) 2 5 = (4913:ℝ) / 3605295744 ∧
    optMass ((1:ℝ)/18) 3 5 = (34391:ℝ) / 32447661696 ∧
    optMass ((1:ℝ)/18) 2 2 = (4913:ℝ) / 1854576 ∧
    optMass ((1:ℝ)/18) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_18 : optMass ((1:ℝ)/19) 2 5 = (6561:ℝ) / 6257102173 ∧
    optMass ((1:ℝ)/19) 3 5 = (729:ℝ) / 893871739 ∧
    optMass ((1:ℝ)/19) 2 2 = (2187:ℝ) / 912247 ∧
    optMass ((1:ℝ)/19) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_19 : optMass ((1:ℝ)/20) 2 5 = (61731:ℝ) / 75520000000 ∧
    optMass ((1:ℝ)/20) 3 5 = (48013:ℝ) / 75520000000 ∧
    optMass ((1:ℝ)/20) 2 2 = (20577:ℝ) / 9440000 ∧
    optMass ((1:ℝ)/20) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_20 : optMass ((1:ℝ)/21) 2 5 = (4000:ℝ) / 6203749419 ∧
    optMass ((1:ℝ)/21) 3 5 = (4000:ℝ) / 7976249253 ∧
    optMass ((1:ℝ)/21) 2 2 = (4000:ℝ) / 2009637 ∧
    optMass ((1:ℝ)/21) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_21 : optMass ((1:ℝ)/22) 2 5 = (83349:ℝ) / 162133262720 ∧
    optMass ((1:ℝ)/22) 3 5 = (64827:ℝ) / 162133262720 ∧
    optMass ((1:ℝ)/22) 2 2 = (27783:ℝ) / 15226640 ∧
    optMass ((1:ℝ)/22) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_22 : optMass ((1:ℝ)/23) 2 5 = (23958:ℝ) / 57882032599 ∧
    optMass ((1:ℝ)/23) 3 5 = (18634:ℝ) / 57882032599 ∧
    optMass ((1:ℝ)/23) 2 2 = (7986:ℝ) / 4757297 ∧
    optMass ((1:ℝ)/23) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_23 : optMass ((1:ℝ)/24) 2 5 = (12167:ℝ) / 36182163456 ∧
    optMass ((1:ℝ)/24) 3 5 = (85169:ℝ) / 325639471104 ∧
    optMass ((1:ℝ)/24) 2 2 = (12167:ℝ) / 7852032 ∧
    optMass ((1:ℝ)/24) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_24 : optMass ((1:ℝ)/25) 2 5 = (62208:ℝ) / 225830078125 ∧
    optMass ((1:ℝ)/25) 3 5 = (48384:ℝ) / 225830078125 ∧
    optMass ((1:ℝ)/25) 2 2 = (20736:ℝ) / 14453125 ∧
    optMass ((1:ℝ)/25) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_25 : optMass ((1:ℝ)/26) 2 5 = (140625:ℝ) / 618449383552 ∧
    optMass ((1:ℝ)/26) 3 5 = (15625:ℝ) / 88349911936 ∧
    optMass ((1:ℝ)/26) 2 2 = (46875:ℝ) / 35187152 ∧
    optMass ((1:ℝ)/26) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_26 : optMass ((1:ℝ)/27) 2 5 = (2197:ℝ) / 11622614670 ∧
    optMass ((1:ℝ)/27) 3 5 = (15379:ℝ) / 104603532030 ∧
    optMass ((1:ℝ)/27) 2 2 = (2197:ℝ) / 1771470 ∧
    optMass ((1:ℝ)/27) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_27 : optMass ((1:ℝ)/28) 2 5 = (177147:ℝ) / 1119913066496 ∧
    optMass ((1:ℝ)/28) 3 5 = (19683:ℝ) / 159987580928 ∧
    optMass ((1:ℝ)/28) 2 2 = (59049:ℝ) / 51016448 ∧
    optMass ((1:ℝ)/28) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_28 : optMass ((1:ℝ)/29) 2 5 = (98784:ℝ) / 741744681287 ∧
    optMass ((1:ℝ)/29) 3 5 = (76832:ℝ) / 741744681287 ∧
    optMass ((1:ℝ)/29) 2 2 = (32928:ℝ) / 30413083 ∧
    optMass ((1:ℝ)/29) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_29 : optMass ((1:ℝ)/30) 2 5 = (24389:ℝ) / 216270000000 ∧
    optMass ((1:ℝ)/30) 3 5 = (170723:ℝ) / 1946430000000 ∧
    optMass ((1:ℝ)/30) 2 2 = (24389:ℝ) / 24030000 ∧
    optMass ((1:ℝ)/30) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_30 : optMass ((1:ℝ)/31) 2 5 = (60750:ℝ) / 632790124553 ∧
    optMass ((1:ℝ)/31) 3 5 = (47250:ℝ) / 632790124553 ∧
    optMass ((1:ℝ)/31) 2 2 = (20250:ℝ) / 21240983 ∧
    optMass ((1:ℝ)/31) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_31 : optMass ((1:ℝ)/32) 2 5 = (268119:ℝ) / 3264175144960 ∧
    optMass ((1:ℝ)/32) 3 5 = (208537:ℝ) / 3264175144960 ∧
    optMass ((1:ℝ)/32) 2 2 = (89373:ℝ) / 99614720 ∧
    optMass ((1:ℝ)/32) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_32 : optMass ((1:ℝ)/33) 2 5 = (16384:ℝ) / 232033745097 ∧
    optMass ((1:ℝ)/33) 3 5 = (16384:ℝ) / 298329100839 ∧
    optMass ((1:ℝ)/33) 2 2 = (16384:ℝ) / 19370043 ∧
    optMass ((1:ℝ)/33) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_33 : optMass ((1:ℝ)/34) 2 5 = (323433:ℝ) / 5304858364544 ∧
    optMass ((1:ℝ)/34) 3 5 = (251559:ℝ) / 5304858364544 ∧
    optMass ((1:ℝ)/34) 2 2 = (107811:ℝ) / 134969936 ∧
    optMass ((1:ℝ)/34) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_34 : optMass ((1:ℝ)/35) 2 5 = (44217:ℝ) / 836410859375 ∧
    optMass ((1:ℝ)/35) 3 5 = (4913:ℝ) / 119487265625 ∧
    optMass ((1:ℝ)/35) 2 2 = (14739:ℝ) / 19508125 ∧
    optMass ((1:ℝ)/35) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_35 : optMass ((1:ℝ)/36) 2 5 = (42875:ℝ) / 931662839808 ∧
    optMass ((1:ℝ)/36) 3 5 = (300125:ℝ) / 8384965558272 ∧
    optMass ((1:ℝ)/36) 2 2 = (42875:ℝ) / 59906304 ∧
    optMass ((1:ℝ)/36) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_36 : optMass ((1:ℝ)/37) 2 5 = (209952:ℝ) / 5221253242315 ∧
    optMass ((1:ℝ)/37) 3 5 = (163296:ℝ) / 5221253242315 ∧
    optMass ((1:ℝ)/37) 2 2 = (69984:ℝ) / 103078855 ∧
    optMass ((1:ℝ)/37) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_37 : optMass ((1:ℝ)/38) 2 5 = (455877:ℝ) / 12928960832896 ∧
    optMass ((1:ℝ)/38) 3 5 = (354571:ℝ) / 12928960832896 ∧
    optMass ((1:ℝ)/38) 2 2 = (151959:ℝ) / 235620368 ∧
    optMass ((1:ℝ)/38) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_38 : optMass ((1:ℝ)/39) 2 5 = (13718:ℝ) / 442188799299 ∧
    optMass ((1:ℝ)/39) 3 5 = (96026:ℝ) / 3979699193691 ∧
    optMass ((1:ℝ)/39) 2 2 = (13718:ℝ) / 22363263 ∧
    optMass ((1:ℝ)/39) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_39 : optMass ((1:ℝ)/40) 2 5 = (533871:ℝ) / 19496960000000 ∧
    optMass ((1:ℝ)/40) 3 5 = (59319:ℝ) / 2785280000000 ∧
    optMass ((1:ℝ)/40) 2 2 = (177957:ℝ) / 304640000 ∧
    optMass ((1:ℝ)/40) 5 2 = 0 := by
  norm_num [optMass]

theorem sample_40 : optMass ((1:ℝ)/41) 2 5 = (288000:ℝ) / 11880010706741 ∧
    optMass ((1:ℝ)/41) 3 5 = (224000:ℝ) / 11880010706741 ∧
    optMass ((1:ℝ)/41) 2 2 = (96000:ℝ) / 172371421 ∧
    optMass ((1:ℝ)/41) 5 2 = 0 := by
  norm_num [optMass]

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
end M16GibbsCouplingAudit
