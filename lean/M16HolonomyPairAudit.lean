import M16GibbsHolonomyRefinements

/-! Exact rational regression certificates for the holonomy formulas.
These are finite parameter checks, not independent general spectral theorems. -/
noncomputable section
open Manuscript16.V165 Manuscript16.MaxwellGibbsTail20261125 Manuscript16.MaxwellGibbsW1_20261125 Manuscript16.V166HolonomyPair
namespace M16HolonomyPairAudit

theorem sample_01 : pairRatio ((1:ℝ)/4) (1/2) 1 = (185:ℝ) / 289 ∧
    pairRatio ((1:ℝ)/4) (1/2) 2 = (3737:ℝ) / 4225 ∧
    pairRatio ((1:ℝ)/4) (1/2) 3 = (19897:ℝ) / 21025 := by
  norm_num [pairRatio]

theorem sample_02 : pairRatio ((2:ℝ)/4) (1/2) 1 = (4:ℝ) / 5 ∧
    pairRatio ((2:ℝ)/4) (1/2) 2 = (260:ℝ) / 289 ∧
    pairRatio ((2:ℝ)/4) (1/2) 3 = (1300:ℝ) / 1369 := by
  norm_num [pairRatio]

theorem sample_03 : pairRatio ((3:ℝ)/4) (1/2) 1 = (117:ℝ) / 125 ∧
    pairRatio ((3:ℝ)/4) (1/2) 2 = (4905:ℝ) / 5329 ∧
    pairRatio ((3:ℝ)/4) (1/2) 3 = (22345:ℝ) / 23409 := by
  norm_num [pairRatio]

theorem sample_04 : pairRatio ((4:ℝ)/4) (1/2) 1 = (65:ℝ) / 64 ∧
    pairRatio ((4:ℝ)/4) (1/2) 2 = (377:ℝ) / 400 ∧
    pairRatio ((4:ℝ)/4) (1/2) 3 = (1537:ℝ) / 1600 := by
  norm_num [pairRatio]

theorem sample_05 : pairRatio ((5:ℝ)/4) (1/2) 1 = (1769:ℝ) / 1681 ∧
    pairRatio ((5:ℝ)/4) (1/2) 2 = (7625:ℝ) / 7921 ∧
    pairRatio ((5:ℝ)/4) (1/2) 3 = (2125:ℝ) / 2197 := by
  norm_num [pairRatio]

theorem sample_06 : pairRatio ((6:ℝ)/4) (1/2) 1 = (180:ℝ) / 169 ∧
    pairRatio ((6:ℝ)/4) (1/2) 2 = (612:ℝ) / 625 ∧
    pairRatio ((6:ℝ)/4) (1/2) 3 = (1972:ℝ) / 2025 := by
  norm_num [pairRatio]

theorem sample_07 : pairRatio ((7:ℝ)/4) (1/2) 1 = (901:ℝ) / 845 ∧
    pairRatio ((7:ℝ)/4) (1/2) 2 = (12665:ℝ) / 12769 ∧
    pairRatio ((7:ℝ)/4) (1/2) 3 = (36505:ℝ) / 37249 := by
  norm_num [pairRatio]

theorem sample_08 : pairRatio ((8:ℝ)/4) (1/2) 1 = (17:ℝ) / 16 ∧
    pairRatio ((8:ℝ)/4) (1/2) 2 = (1025:ℝ) / 1024 ∧
    pairRatio ((8:ℝ)/4) (1/2) 3 = (205:ℝ) / 208 := by
  norm_num [pairRatio]

theorem sample_09 : pairRatio ((9:ℝ)/4) (1/2) 1 = (9945:ℝ) / 9409 ∧
    pairRatio ((9:ℝ)/4) (1/2) 2 = (21177:ℝ) / 21025 ∧
    pairRatio ((9:ℝ)/4) (1/2) 3 = (50137:ℝ) / 50625 := by
  norm_num [pairRatio]

theorem sample_10 : pairRatio ((10:ℝ)/4) (1/2) 1 = (884:ℝ) / 841 ∧
    pairRatio ((10:ℝ)/4) (1/2) 2 = (1700:ℝ) / 1681 ∧
    pairRatio ((10:ℝ)/4) (1/2) 3 = (3700:ℝ) / 3721 := by
  norm_num [pairRatio]

theorem sample_11 : pairRatio ((11:ℝ)/4) (1/2) 1 = (19625:ℝ) / 18769 ∧
    pairRatio ((11:ℝ)/4) (1/2) 2 = (34697:ℝ) / 34225 ∧
    pairRatio ((11:ℝ)/4) (1/2) 3 = (70057:ℝ) / 70225 := by
  norm_num [pairRatio]

theorem sample_12 : pairRatio ((12:ℝ)/4) (1/2) 1 = (333:ℝ) / 320 ∧
    pairRatio ((12:ℝ)/4) (1/2) 2 = (2745:ℝ) / 2704 ∧
    pairRatio ((12:ℝ)/4) (1/2) 3 = (5185:ℝ) / 5184 := by
  norm_num [pairRatio]

theorem sample_13 : pairRatio ((13:ℝ)/4) (1/2) 1 = (7093:ℝ) / 6845 ∧
    pairRatio ((13:ℝ)/4) (1/2) 2 = (55145:ℝ) / 54289 ∧
    pairRatio ((13:ℝ)/4) (1/2) 3 = (98185:ℝ) / 97969 := by
  norm_num [pairRatio]

theorem sample_14 : pairRatio ((14:ℝ)/4) (1/2) 1 = (2900:ℝ) / 2809 ∧
    pairRatio ((14:ℝ)/4) (1/2) 2 = (4292:ℝ) / 4225 ∧
    pairRatio ((14:ℝ)/4) (1/2) 3 = (7252:ℝ) / 7225 := by
  norm_num [pairRatio]

theorem sample_15 : pairRatio ((15:ℝ)/4) (1/2) 1 = (59769:ℝ) / 58081 ∧
    pairRatio ((15:ℝ)/4) (1/2) 2 = (84825:ℝ) / 83521 ∧
    pairRatio ((15:ℝ)/4) (1/2) 3 = (136825:ℝ) / 136161 := by
  norm_num [pairRatio]

theorem sample_16 : pairRatio ((16:ℝ)/4) (1/2) 1 = (4745:ℝ) / 4624 ∧
    pairRatio ((16:ℝ)/4) (1/2) 2 = (6497:ℝ) / 6400 ∧
    pairRatio ((16:ℝ)/4) (1/2) 3 = (10057:ℝ) / 10000 := by
  norm_num [pairRatio]

theorem sample_17 : pairRatio ((17:ℝ)/4) (1/2) 1 = (3809:ℝ) / 3721 ∧
    pairRatio ((17:ℝ)/4) (1/2) 2 = (126425:ℝ) / 124609 ∧
    pairRatio ((17:ℝ)/4) (1/2) 3 = (188665:ℝ) / 187489 := by
  norm_num [pairRatio]

theorem sample_18 : pairRatio ((18:ℝ)/4) (1/2) 1 = (1476:ℝ) / 1445 ∧
    pairRatio ((18:ℝ)/4) (1/2) 2 = (9540:ℝ) / 9409 ∧
    pairRatio ((18:ℝ)/4) (1/2) 3 = (1060:ℝ) / 1053 := by
  norm_num [pairRatio]

theorem sample_19 : pairRatio ((19:ℝ)/4) (1/2) 1 = (144905:ℝ) / 142129 ∧
    pairRatio ((19:ℝ)/4) (1/2) 2 = (183017:ℝ) / 180625 ∧
    pairRatio ((19:ℝ)/4) (1/2) 3 = (256777:ℝ) / 255025 := by
  norm_num [pairRatio]

theorem sample_20 : pairRatio ((20:ℝ)/4) (1/2) 1 = (11009:ℝ) / 10816 ∧
    pairRatio ((20:ℝ)/4) (1/2) 2 = (13625:ℝ) / 13456 ∧
    pairRatio ((20:ℝ)/4) (1/2) 3 = (18625:ℝ) / 18496 := by
  norm_num [pairRatio]

theorem sample_21 : pairRatio ((21:ℝ)/4) (1/2) 1 = (212265:ℝ) / 208849 ∧
    pairRatio ((21:ℝ)/4) (1/2) 2 = (258057:ℝ) / 255025 ∧
    pairRatio ((21:ℝ)/4) (1/2) 3 = (26509:ℝ) / 26325 := by
  norm_num [pairRatio]

theorem sample_22 : pairRatio ((22:ℝ)/4) (1/2) 1 = (3172:ℝ) / 3125 ∧
    pairRatio ((22:ℝ)/4) (1/2) 2 = (18980:ℝ) / 18769 ∧
    pairRatio ((22:ℝ)/4) (1/2) 3 = (24820:ℝ) / 24649 := by
  norm_num [pairRatio]

theorem sample_23 : pairRatio ((23:ℝ)/4) (1/2) 1 = (60229:ℝ) / 59405 ∧
    pairRatio ((23:ℝ)/4) (1/2) 2 = (355385:ℝ) / 351649 ∧
    pairRatio ((23:ℝ)/4) (1/2) 3 = (456025:ℝ) / 452929 := by
  norm_num [pairRatio]

theorem sample_24 : pairRatio ((24:ℝ)/4) (1/2) 1 = (22185:ℝ) / 21904 ∧
    pairRatio ((24:ℝ)/4) (1/2) 2 = (25857:ℝ) / 25600 ∧
    pairRatio ((24:ℝ)/4) (1/2) 3 = (32617:ℝ) / 32400 := by
  norm_num [pairRatio]

theorem sample_25 : pairRatio ((25:ℝ)/4) (1/2) 1 = (415769:ℝ) / 410881 ∧
    pairRatio ((25:ℝ)/4) (1/2) 2 = (479225:ℝ) / 474721 ∧
    pairRatio ((25:ℝ)/4) (1/2) 3 = (595225:ℝ) / 591361 := by
  norm_num [pairRatio]

theorem sample_26 : pairRatio ((26:ℝ)/4) (1/2) 1 = (30260:ℝ) / 29929 ∧
    pairRatio ((26:ℝ)/4) (1/2) 2 = (34532:ℝ) / 34225 ∧
    pairRatio ((26:ℝ)/4) (1/2) 3 = (42292:ℝ) / 42025 := by
  norm_num [pairRatio]

theorem sample_27 : pairRatio ((27:ℝ)/4) (1/2) 1 = (112149:ℝ) / 111005 ∧
    pairRatio ((27:ℝ)/4) (1/2) 2 = (634185:ℝ) / 628849 ∧
    pairRatio ((27:ℝ)/4) (1/2) 3 = (766825:ℝ) / 762129 := by
  norm_num [pairRatio]

theorem sample_28 : pairRatio ((28:ℝ)/4) (1/2) 1 = (8077:ℝ) / 8000 ∧
    pairRatio ((28:ℝ)/4) (1/2) 2 = (45305:ℝ) / 44944 ∧
    pairRatio ((28:ℝ)/4) (1/2) 3 = (54145:ℝ) / 53824 := by
  norm_num [pairRatio]

theorem sample_29 : pairRatio ((29:ℝ)/4) (1/2) 1 = (741065:ℝ) / 734449 ∧
    pairRatio ((29:ℝ)/4) (1/2) 2 = (825257:ℝ) / 819025 ∧
    pairRatio ((29:ℝ)/4) (1/2) 3 = (975817:ℝ) / 970225 := by
  norm_num [pairRatio]

theorem sample_30 : pairRatio ((30:ℝ)/4) (1/2) 1 = (52884:ℝ) / 52441 ∧
    pairRatio ((30:ℝ)/4) (1/2) 2 = (58500:ℝ) / 58081 ∧
    pairRatio ((30:ℝ)/4) (1/2) 3 = (68500:ℝ) / 68121 := by
  norm_num [pairRatio]

theorem sample_31 : pairRatio ((31:ℝ)/4) (1/2) 1 = (962105:ℝ) / 954529 ∧
    pairRatio ((31:ℝ)/4) (1/2) 2 = (1057817:ℝ) / 1050625 ∧
    pairRatio ((31:ℝ)/4) (1/2) 3 = (94429:ℝ) / 93925 := by
  norm_num [pairRatio]

theorem sample_32 : pairRatio ((32:ℝ)/4) (1/2) 1 = (13621:ℝ) / 13520 ∧
    pairRatio ((32:ℝ)/4) (1/2) 2 = (74465:ℝ) / 73984 ∧
    pairRatio ((32:ℝ)/4) (1/2) 3 = (85705:ℝ) / 85264 := by
  norm_num [pairRatio]

theorem sample_33 : pairRatio ((33:ℝ)/4) (1/2) 1 = (49185:ℝ) / 48841 ∧
    pairRatio ((33:ℝ)/4) (1/2) 2 = (1337625:ℝ) / 1329409 ∧
    pairRatio ((33:ℝ)/4) (1/2) 3 = (1527865:ℝ) / 1520289 := by
  norm_num [pairRatio]

theorem sample_34 : pairRatio ((34:ℝ)/4) (1/2) 1 = (86420:ℝ) / 85849 ∧
    pairRatio ((34:ℝ)/4) (1/2) 2 = (93572:ℝ) / 93025 ∧
    pairRatio ((34:ℝ)/4) (1/2) 3 = (628:ℝ) / 625 := by
  norm_num [pairRatio]

theorem sample_35 : pairRatio ((35:ℝ)/4) (1/2) 1 = (1549769:ℝ) / 1540081 ∧
    pairRatio ((35:ℝ)/4) (1/2) 2 = (1670825:ℝ) / 1661521 ∧
    pairRatio ((35:ℝ)/4) (1/2) 3 = (1882825:ℝ) / 1874161 := by
  norm_num [pairRatio]

theorem sample_36 : pairRatio ((36:ℝ)/4) (1/2) 1 = (108225:ℝ) / 107584 ∧
    pairRatio ((36:ℝ)/4) (1/2) 2 = (116217:ℝ) / 115600 ∧
    pairRatio ((36:ℝ)/4) (1/2) 3 = (130177:ℝ) / 129600 := by
  norm_num [pairRatio]

theorem sample_37 : pairRatio ((37:ℝ)/4) (1/2) 1 = (385813:ℝ) / 383645 ∧
    pairRatio ((37:ℝ)/4) (1/2) 2 = (2063945:ℝ) / 2053489 ∧
    pairRatio ((37:ℝ)/4) (1/2) 3 = (2298985:ℝ) / 2289169 := by
  norm_num [pairRatio]

theorem sample_38 : pairRatio ((38:ℝ)/4) (1/2) 1 = (26788:ℝ) / 26645 ∧
    pairRatio ((38:ℝ)/4) (1/2) 2 = (142820:ℝ) / 142129 ∧
    pairRatio ((38:ℝ)/4) (1/2) 3 = (158260:ℝ) / 157609 := by
  norm_num [pairRatio]

theorem sample_39 : pairRatio ((39:ℝ)/4) (1/2) 1 = (2374425:ℝ) / 2362369 ∧
    pairRatio ((39:ℝ)/4) (1/2) 2 = (2523897:ℝ) / 2512225 ∧
    pairRatio ((39:ℝ)/4) (1/2) 3 = (2783257:ℝ) / 2772225 := by
  norm_num [pairRatio]

theorem sample_40 : pairRatio ((40:ℝ)/4) (1/2) 1 = (164009:ℝ) / 163216 ∧
    pairRatio ((40:ℝ)/4) (1/2) 2 = (173825:ℝ) / 173056 ∧
    pairRatio ((40:ℝ)/4) (1/2) 3 = (190825:ℝ) / 190096 := by
  norm_num [pairRatio]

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
end M16HolonomyPairAudit
