import M16RobinQuantitative

/-! Exact finite parameter certificates for the quantitative Robin identities. -/
noncomputable section
open InnerProductSpace Manuscript16.RobinDirichletRankOne Manuscript16.RobinDirichletPole M16RobinQuantitative
namespace M16RobinDistanceAudit

theorem sample_01 : ‖vvec 2-vvec 1‖^2 = (1:ℝ)/12 ∧
    ‖vvec 2‖^2 = (1:ℝ)/4 ∧ ‖vvec 1‖^2 = (1:ℝ)/2 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ)<1),norm_vvec_sq (by norm_num : (0:ℝ)<2),norm_vvec_sq (by norm_num : (0:ℝ)<1)]
  norm_num

theorem sample_02 : ‖vvec 3-vvec 2‖^2 = (1:ℝ)/60 ∧
    ‖vvec 3‖^2 = (1:ℝ)/6 ∧ ‖vvec 2‖^2 = (1:ℝ)/4 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<3) (by norm_num : (0:ℝ)<2),norm_vvec_sq (by norm_num : (0:ℝ)<3),norm_vvec_sq (by norm_num : (0:ℝ)<2)]
  norm_num

theorem sample_03 : ‖vvec 4-vvec 3‖^2 = (1:ℝ)/168 ∧
    ‖vvec 4‖^2 = (1:ℝ)/8 ∧ ‖vvec 3‖^2 = (1:ℝ)/6 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<4) (by norm_num : (0:ℝ)<3),norm_vvec_sq (by norm_num : (0:ℝ)<4),norm_vvec_sq (by norm_num : (0:ℝ)<3)]
  norm_num

theorem sample_04 : ‖vvec 5-vvec 4‖^2 = (1:ℝ)/360 ∧
    ‖vvec 5‖^2 = (1:ℝ)/10 ∧ ‖vvec 4‖^2 = (1:ℝ)/8 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<5) (by norm_num : (0:ℝ)<4),norm_vvec_sq (by norm_num : (0:ℝ)<5),norm_vvec_sq (by norm_num : (0:ℝ)<4)]
  norm_num

theorem sample_05 : ‖vvec 6-vvec 5‖^2 = (1:ℝ)/660 ∧
    ‖vvec 6‖^2 = (1:ℝ)/12 ∧ ‖vvec 5‖^2 = (1:ℝ)/10 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<6) (by norm_num : (0:ℝ)<5),norm_vvec_sq (by norm_num : (0:ℝ)<6),norm_vvec_sq (by norm_num : (0:ℝ)<5)]
  norm_num

theorem sample_06 : ‖vvec 7-vvec 6‖^2 = (1:ℝ)/1092 ∧
    ‖vvec 7‖^2 = (1:ℝ)/14 ∧ ‖vvec 6‖^2 = (1:ℝ)/12 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<7) (by norm_num : (0:ℝ)<6),norm_vvec_sq (by norm_num : (0:ℝ)<7),norm_vvec_sq (by norm_num : (0:ℝ)<6)]
  norm_num

theorem sample_07 : ‖vvec 8-vvec 7‖^2 = (1:ℝ)/1680 ∧
    ‖vvec 8‖^2 = (1:ℝ)/16 ∧ ‖vvec 7‖^2 = (1:ℝ)/14 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<8) (by norm_num : (0:ℝ)<7),norm_vvec_sq (by norm_num : (0:ℝ)<8),norm_vvec_sq (by norm_num : (0:ℝ)<7)]
  norm_num

theorem sample_08 : ‖vvec 9-vvec 8‖^2 = (1:ℝ)/2448 ∧
    ‖vvec 9‖^2 = (1:ℝ)/18 ∧ ‖vvec 8‖^2 = (1:ℝ)/16 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<9) (by norm_num : (0:ℝ)<8),norm_vvec_sq (by norm_num : (0:ℝ)<9),norm_vvec_sq (by norm_num : (0:ℝ)<8)]
  norm_num

theorem sample_09 : ‖vvec 10-vvec 9‖^2 = (1:ℝ)/3420 ∧
    ‖vvec 10‖^2 = (1:ℝ)/20 ∧ ‖vvec 9‖^2 = (1:ℝ)/18 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<10) (by norm_num : (0:ℝ)<9),norm_vvec_sq (by norm_num : (0:ℝ)<10),norm_vvec_sq (by norm_num : (0:ℝ)<9)]
  norm_num

theorem sample_10 : ‖vvec 11-vvec 10‖^2 = (1:ℝ)/4620 ∧
    ‖vvec 11‖^2 = (1:ℝ)/22 ∧ ‖vvec 10‖^2 = (1:ℝ)/20 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<11) (by norm_num : (0:ℝ)<10),norm_vvec_sq (by norm_num : (0:ℝ)<11),norm_vvec_sq (by norm_num : (0:ℝ)<10)]
  norm_num

theorem sample_11 : ‖vvec 12-vvec 11‖^2 = (1:ℝ)/6072 ∧
    ‖vvec 12‖^2 = (1:ℝ)/24 ∧ ‖vvec 11‖^2 = (1:ℝ)/22 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<12) (by norm_num : (0:ℝ)<11),norm_vvec_sq (by norm_num : (0:ℝ)<12),norm_vvec_sq (by norm_num : (0:ℝ)<11)]
  norm_num

theorem sample_12 : ‖vvec 13-vvec 12‖^2 = (1:ℝ)/7800 ∧
    ‖vvec 13‖^2 = (1:ℝ)/26 ∧ ‖vvec 12‖^2 = (1:ℝ)/24 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<13) (by norm_num : (0:ℝ)<12),norm_vvec_sq (by norm_num : (0:ℝ)<13),norm_vvec_sq (by norm_num : (0:ℝ)<12)]
  norm_num

theorem sample_13 : ‖vvec 14-vvec 13‖^2 = (1:ℝ)/9828 ∧
    ‖vvec 14‖^2 = (1:ℝ)/28 ∧ ‖vvec 13‖^2 = (1:ℝ)/26 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<14) (by norm_num : (0:ℝ)<13),norm_vvec_sq (by norm_num : (0:ℝ)<14),norm_vvec_sq (by norm_num : (0:ℝ)<13)]
  norm_num

theorem sample_14 : ‖vvec 15-vvec 14‖^2 = (1:ℝ)/12180 ∧
    ‖vvec 15‖^2 = (1:ℝ)/30 ∧ ‖vvec 14‖^2 = (1:ℝ)/28 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<15) (by norm_num : (0:ℝ)<14),norm_vvec_sq (by norm_num : (0:ℝ)<15),norm_vvec_sq (by norm_num : (0:ℝ)<14)]
  norm_num

theorem sample_15 : ‖vvec 16-vvec 15‖^2 = (1:ℝ)/14880 ∧
    ‖vvec 16‖^2 = (1:ℝ)/32 ∧ ‖vvec 15‖^2 = (1:ℝ)/30 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<16) (by norm_num : (0:ℝ)<15),norm_vvec_sq (by norm_num : (0:ℝ)<16),norm_vvec_sq (by norm_num : (0:ℝ)<15)]
  norm_num

theorem sample_16 : ‖vvec 17-vvec 16‖^2 = (1:ℝ)/17952 ∧
    ‖vvec 17‖^2 = (1:ℝ)/34 ∧ ‖vvec 16‖^2 = (1:ℝ)/32 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<17) (by norm_num : (0:ℝ)<16),norm_vvec_sq (by norm_num : (0:ℝ)<17),norm_vvec_sq (by norm_num : (0:ℝ)<16)]
  norm_num

theorem sample_17 : ‖vvec 18-vvec 17‖^2 = (1:ℝ)/21420 ∧
    ‖vvec 18‖^2 = (1:ℝ)/36 ∧ ‖vvec 17‖^2 = (1:ℝ)/34 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<18) (by norm_num : (0:ℝ)<17),norm_vvec_sq (by norm_num : (0:ℝ)<18),norm_vvec_sq (by norm_num : (0:ℝ)<17)]
  norm_num

theorem sample_18 : ‖vvec 19-vvec 18‖^2 = (1:ℝ)/25308 ∧
    ‖vvec 19‖^2 = (1:ℝ)/38 ∧ ‖vvec 18‖^2 = (1:ℝ)/36 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<19) (by norm_num : (0:ℝ)<18),norm_vvec_sq (by norm_num : (0:ℝ)<19),norm_vvec_sq (by norm_num : (0:ℝ)<18)]
  norm_num

theorem sample_19 : ‖vvec 20-vvec 19‖^2 = (1:ℝ)/29640 ∧
    ‖vvec 20‖^2 = (1:ℝ)/40 ∧ ‖vvec 19‖^2 = (1:ℝ)/38 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<20) (by norm_num : (0:ℝ)<19),norm_vvec_sq (by norm_num : (0:ℝ)<20),norm_vvec_sq (by norm_num : (0:ℝ)<19)]
  norm_num

theorem sample_20 : ‖vvec 21-vvec 20‖^2 = (1:ℝ)/34440 ∧
    ‖vvec 21‖^2 = (1:ℝ)/42 ∧ ‖vvec 20‖^2 = (1:ℝ)/40 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<21) (by norm_num : (0:ℝ)<20),norm_vvec_sq (by norm_num : (0:ℝ)<21),norm_vvec_sq (by norm_num : (0:ℝ)<20)]
  norm_num

theorem sample_21 : ‖vvec 22-vvec 21‖^2 = (1:ℝ)/39732 ∧
    ‖vvec 22‖^2 = (1:ℝ)/44 ∧ ‖vvec 21‖^2 = (1:ℝ)/42 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<22) (by norm_num : (0:ℝ)<21),norm_vvec_sq (by norm_num : (0:ℝ)<22),norm_vvec_sq (by norm_num : (0:ℝ)<21)]
  norm_num

theorem sample_22 : ‖vvec 23-vvec 22‖^2 = (1:ℝ)/45540 ∧
    ‖vvec 23‖^2 = (1:ℝ)/46 ∧ ‖vvec 22‖^2 = (1:ℝ)/44 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<23) (by norm_num : (0:ℝ)<22),norm_vvec_sq (by norm_num : (0:ℝ)<23),norm_vvec_sq (by norm_num : (0:ℝ)<22)]
  norm_num

theorem sample_23 : ‖vvec 24-vvec 23‖^2 = (1:ℝ)/51888 ∧
    ‖vvec 24‖^2 = (1:ℝ)/48 ∧ ‖vvec 23‖^2 = (1:ℝ)/46 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<24) (by norm_num : (0:ℝ)<23),norm_vvec_sq (by norm_num : (0:ℝ)<24),norm_vvec_sq (by norm_num : (0:ℝ)<23)]
  norm_num

theorem sample_24 : ‖vvec 25-vvec 24‖^2 = (1:ℝ)/58800 ∧
    ‖vvec 25‖^2 = (1:ℝ)/50 ∧ ‖vvec 24‖^2 = (1:ℝ)/48 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<25) (by norm_num : (0:ℝ)<24),norm_vvec_sq (by norm_num : (0:ℝ)<25),norm_vvec_sq (by norm_num : (0:ℝ)<24)]
  norm_num

theorem sample_25 : ‖vvec 26-vvec 25‖^2 = (1:ℝ)/66300 ∧
    ‖vvec 26‖^2 = (1:ℝ)/52 ∧ ‖vvec 25‖^2 = (1:ℝ)/50 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<26) (by norm_num : (0:ℝ)<25),norm_vvec_sq (by norm_num : (0:ℝ)<26),norm_vvec_sq (by norm_num : (0:ℝ)<25)]
  norm_num

theorem sample_26 : ‖vvec 27-vvec 26‖^2 = (1:ℝ)/74412 ∧
    ‖vvec 27‖^2 = (1:ℝ)/54 ∧ ‖vvec 26‖^2 = (1:ℝ)/52 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<27) (by norm_num : (0:ℝ)<26),norm_vvec_sq (by norm_num : (0:ℝ)<27),norm_vvec_sq (by norm_num : (0:ℝ)<26)]
  norm_num

theorem sample_27 : ‖vvec 28-vvec 27‖^2 = (1:ℝ)/83160 ∧
    ‖vvec 28‖^2 = (1:ℝ)/56 ∧ ‖vvec 27‖^2 = (1:ℝ)/54 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<28) (by norm_num : (0:ℝ)<27),norm_vvec_sq (by norm_num : (0:ℝ)<28),norm_vvec_sq (by norm_num : (0:ℝ)<27)]
  norm_num

theorem sample_28 : ‖vvec 29-vvec 28‖^2 = (1:ℝ)/92568 ∧
    ‖vvec 29‖^2 = (1:ℝ)/58 ∧ ‖vvec 28‖^2 = (1:ℝ)/56 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<29) (by norm_num : (0:ℝ)<28),norm_vvec_sq (by norm_num : (0:ℝ)<29),norm_vvec_sq (by norm_num : (0:ℝ)<28)]
  norm_num

theorem sample_29 : ‖vvec 30-vvec 29‖^2 = (1:ℝ)/102660 ∧
    ‖vvec 30‖^2 = (1:ℝ)/60 ∧ ‖vvec 29‖^2 = (1:ℝ)/58 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<30) (by norm_num : (0:ℝ)<29),norm_vvec_sq (by norm_num : (0:ℝ)<30),norm_vvec_sq (by norm_num : (0:ℝ)<29)]
  norm_num

theorem sample_30 : ‖vvec 31-vvec 30‖^2 = (1:ℝ)/113460 ∧
    ‖vvec 31‖^2 = (1:ℝ)/62 ∧ ‖vvec 30‖^2 = (1:ℝ)/60 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<31) (by norm_num : (0:ℝ)<30),norm_vvec_sq (by norm_num : (0:ℝ)<31),norm_vvec_sq (by norm_num : (0:ℝ)<30)]
  norm_num

theorem sample_31 : ‖vvec 32-vvec 31‖^2 = (1:ℝ)/124992 ∧
    ‖vvec 32‖^2 = (1:ℝ)/64 ∧ ‖vvec 31‖^2 = (1:ℝ)/62 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<32) (by norm_num : (0:ℝ)<31),norm_vvec_sq (by norm_num : (0:ℝ)<32),norm_vvec_sq (by norm_num : (0:ℝ)<31)]
  norm_num

theorem sample_32 : ‖vvec 33-vvec 32‖^2 = (1:ℝ)/137280 ∧
    ‖vvec 33‖^2 = (1:ℝ)/66 ∧ ‖vvec 32‖^2 = (1:ℝ)/64 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<33) (by norm_num : (0:ℝ)<32),norm_vvec_sq (by norm_num : (0:ℝ)<33),norm_vvec_sq (by norm_num : (0:ℝ)<32)]
  norm_num

theorem sample_33 : ‖vvec 34-vvec 33‖^2 = (1:ℝ)/150348 ∧
    ‖vvec 34‖^2 = (1:ℝ)/68 ∧ ‖vvec 33‖^2 = (1:ℝ)/66 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<34) (by norm_num : (0:ℝ)<33),norm_vvec_sq (by norm_num : (0:ℝ)<34),norm_vvec_sq (by norm_num : (0:ℝ)<33)]
  norm_num

theorem sample_34 : ‖vvec 35-vvec 34‖^2 = (1:ℝ)/164220 ∧
    ‖vvec 35‖^2 = (1:ℝ)/70 ∧ ‖vvec 34‖^2 = (1:ℝ)/68 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<35) (by norm_num : (0:ℝ)<34),norm_vvec_sq (by norm_num : (0:ℝ)<35),norm_vvec_sq (by norm_num : (0:ℝ)<34)]
  norm_num

theorem sample_35 : ‖vvec 36-vvec 35‖^2 = (1:ℝ)/178920 ∧
    ‖vvec 36‖^2 = (1:ℝ)/72 ∧ ‖vvec 35‖^2 = (1:ℝ)/70 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<36) (by norm_num : (0:ℝ)<35),norm_vvec_sq (by norm_num : (0:ℝ)<36),norm_vvec_sq (by norm_num : (0:ℝ)<35)]
  norm_num

theorem sample_36 : ‖vvec 37-vvec 36‖^2 = (1:ℝ)/194472 ∧
    ‖vvec 37‖^2 = (1:ℝ)/74 ∧ ‖vvec 36‖^2 = (1:ℝ)/72 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<37) (by norm_num : (0:ℝ)<36),norm_vvec_sq (by norm_num : (0:ℝ)<37),norm_vvec_sq (by norm_num : (0:ℝ)<36)]
  norm_num

theorem sample_37 : ‖vvec 38-vvec 37‖^2 = (1:ℝ)/210900 ∧
    ‖vvec 38‖^2 = (1:ℝ)/76 ∧ ‖vvec 37‖^2 = (1:ℝ)/74 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<38) (by norm_num : (0:ℝ)<37),norm_vvec_sq (by norm_num : (0:ℝ)<38),norm_vvec_sq (by norm_num : (0:ℝ)<37)]
  norm_num

theorem sample_38 : ‖vvec 39-vvec 38‖^2 = (1:ℝ)/228228 ∧
    ‖vvec 39‖^2 = (1:ℝ)/78 ∧ ‖vvec 38‖^2 = (1:ℝ)/76 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<39) (by norm_num : (0:ℝ)<38),norm_vvec_sq (by norm_num : (0:ℝ)<39),norm_vvec_sq (by norm_num : (0:ℝ)<38)]
  norm_num

theorem sample_39 : ‖vvec 40-vvec 39‖^2 = (1:ℝ)/246480 ∧
    ‖vvec 40‖^2 = (1:ℝ)/80 ∧ ‖vvec 39‖^2 = (1:ℝ)/78 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<40) (by norm_num : (0:ℝ)<39),norm_vvec_sq (by norm_num : (0:ℝ)<40),norm_vvec_sq (by norm_num : (0:ℝ)<39)]
  norm_num

theorem sample_40 : ‖vvec 41-vvec 40‖^2 = (1:ℝ)/265680 ∧
    ‖vvec 41‖^2 = (1:ℝ)/82 ∧ ‖vvec 40‖^2 = (1:ℝ)/80 := by
  rw [norm_vvec_sub_sq (by norm_num : (0:ℝ)<41) (by norm_num : (0:ℝ)<40),norm_vvec_sq (by norm_num : (0:ℝ)<41),norm_vvec_sq (by norm_num : (0:ℝ)<40)]
  norm_num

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
end M16RobinDistanceAudit
