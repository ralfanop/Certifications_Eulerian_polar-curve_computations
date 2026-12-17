import M16QuarticMomentRecurrence

/-! Exact indexed consequences of the actual normalized quartic moment recurrence. -/
noncomputable section
open M16QuarticMomentRecurrence
namespace M16QuarticOddAudit

theorem level_01 : evenMoment 3 0 = (30:ℝ)*evenMoment 1 0 := by
  rw [show (3:ℕ) = 2*(0+1)+1 by decide,zero_odd_step]
  change (40*(0:ℝ)+30)*evenMoment 1 0 = _
  ring

theorem level_02 : evenMoment 5 0 = (2100:ℝ)*evenMoment 1 0 := by
  rw [show (5:ℕ) = 2*(1+1)+1 by decide,zero_odd_step]
  rw [level_01]
  ring

theorem level_03 : evenMoment 7 0 = (231000:ℝ)*evenMoment 1 0 := by
  rw [show (7:ℕ) = 2*(2+1)+1 by decide,zero_odd_step]
  rw [level_02]
  ring

theorem level_04 : evenMoment 9 0 = (34650000:ℝ)*evenMoment 1 0 := by
  rw [show (9:ℕ) = 2*(3+1)+1 by decide,zero_odd_step]
  rw [level_03]
  ring

theorem level_05 : evenMoment 11 0 = (6583500000:ℝ)*evenMoment 1 0 := by
  rw [show (11:ℕ) = 2*(4+1)+1 by decide,zero_odd_step]
  rw [level_04]
  ring

theorem level_06 : evenMoment 13 0 = (1514205000000:ℝ)*evenMoment 1 0 := by
  rw [show (13:ℕ) = 2*(5+1)+1 by decide,zero_odd_step]
  rw [level_05]
  ring

theorem level_07 : evenMoment 15 0 = (408835350000000:ℝ)*evenMoment 1 0 := by
  rw [show (15:ℕ) = 2*(6+1)+1 by decide,zero_odd_step]
  rw [level_06]
  ring

theorem level_08 : evenMoment 17 0 = (126738958500000000:ℝ)*evenMoment 1 0 := by
  rw [show (17:ℕ) = 2*(7+1)+1 by decide,zero_odd_step]
  rw [level_07]
  ring

theorem level_09 : evenMoment 19 0 = (44358635475000000000:ℝ)*evenMoment 1 0 := by
  rw [show (19:ℕ) = 2*(8+1)+1 by decide,zero_odd_step]
  rw [level_08]
  ring

theorem level_10 : evenMoment 21 0 = (17299867835250000000000:ℝ)*evenMoment 1 0 := by
  rw [show (21:ℕ) = 2*(9+1)+1 by decide,zero_odd_step]
  rw [level_09]
  ring

theorem level_11 : evenMoment 23 0 = (7438943169157500000000000:ℝ)*evenMoment 1 0 := by
  rw [show (23:ℕ) = 2*(10+1)+1 by decide,zero_odd_step]
  rw [level_10]
  ring

theorem level_12 : evenMoment 25 0 = (3496303289504025000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (25:ℕ) = 2*(11+1)+1 by decide,zero_odd_step]
  rw [level_11]
  ring

theorem level_13 : evenMoment 27 0 = (1783114677647052750000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (27:ℕ) = 2*(12+1)+1 by decide,zero_odd_step]
  rw [level_12]
  ring

theorem level_14 : evenMoment 29 0 = (980713072705879012500000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (29:ℕ) = 2*(13+1)+1 by decide,zero_odd_step]
  rw [level_13]
  ring

theorem level_15 : evenMoment 31 0 = (578620712896468617375000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (31:ℕ) = 2*(14+1)+1 by decide,zero_odd_step]
  rw [level_14]
  ring

theorem level_16 : evenMoment 33 0 = (364531049124775228946250000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (33:ℕ) = 2*(15+1)+1 by decide,zero_odd_step]
  rw [level_15]
  ring

theorem level_17 : evenMoment 35 0 = (244235802913599403393987500000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (35:ℕ) = 2*(16+1)+1 by decide,zero_odd_step]
  rw [level_16]
  ring

theorem level_18 : evenMoment 37 0 = (173407420068655576409731125000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (37:ℕ) = 2*(17+1)+1 by decide,zero_odd_step]
  rw [level_17]
  ring

theorem level_19 : evenMoment 39 0 = (130055565051491682307298343750000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (39:ℕ) = 2*(18+1)+1 by decide,zero_odd_step]
  rw [level_18]
  ring

theorem level_20 : evenMoment 41 0 = (102743896390678429022765691562500000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (41:ℕ) = 2*(19+1)+1 by decide,zero_odd_step]
  rw [level_19]
  ring

theorem level_21 : evenMoment 43 0 = (85277434004263096088895523996875000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (43:ℕ) = 2*(20+1)+1 by decide,zero_odd_step]
  rw [level_20]
  ring

theorem level_22 : evenMoment 45 0 = (74191367583708893597339105877281250000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (45:ℕ) = 2*(21+1)+1 by decide,zero_odd_step]
  rw [level_21]
  ring

theorem level_23 : evenMoment 47 0 = (67514144501175093173578586348325937500000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (47:ℕ) = 2*(22+1)+1 by decide,zero_odd_step]
  rw [level_22]
  ring

theorem level_24 : evenMoment 49 0 = (64138437276116338514899657030909640625000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (49:ℕ) = 2*(23+1)+1 by decide,zero_odd_step]
  rw [level_23]
  ring

theorem level_25 : evenMoment 51 0 = (63497052903355175129750660460600544218750000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (51:ℕ) = 2*(24+1)+1 by decide,zero_odd_step]
  rw [level_24]
  ring

theorem level_26 : evenMoment 53 0 = (65401964490455830383643180274418560545312500000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (53:ℕ) = 2*(25+1)+1 by decide,zero_odd_step]
  rw [level_25]
  ring

theorem level_27 : evenMoment 55 0 = (69980102004787738510498202893627859783484375000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (55:ℕ) = 2*(26+1)+1 by decide,zero_odd_step]
  rw [level_26]
  ring

theorem level_28 : evenMoment 57 0 = (77677913225314389746653005211926924359667656250000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (57:ℕ) = 2*(27+1)+1 by decide,zero_odd_step]
  rw [level_27]
  ring

theorem level_29 : evenMoment 59 0 = (89329600209111548208650955993715963013617804687500000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (59:ℕ) = 2*(28+1)+1 by decide,zero_odd_step]
  rw [level_28]
  ring

theorem level_30 : evenMoment 61 0 = (106302224248842742368294637632521995986205187578125000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (61:ℕ) = 2*(29+1)+1 by decide,zero_odd_step]
  rw [level_29]
  ring

theorem level_31 : evenMoment 63 0 = (130751735826076573113002404288002055063032380721093750000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (63:ℕ) = 2*(30+1)+1 by decide,zero_odd_step]
  rw [level_30]
  ring

theorem level_32 : evenMoment 65 0 = (166054704499117247853513053445762609930051123515789062500000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (65:ℕ) = 2*(31+1)+1 by decide,zero_odd_step]
  rw [level_31]
  ring

theorem level_33 : evenMoment 67 0 = (217531662893843594688102100013949019008366971805683671875000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (67:ℕ) = 2*(32+1)+1 by decide,zero_odd_step]
  rw [level_32]
  ring

theorem level_34 : evenMoment 69 0 = (293667744906688852828937835018831175661295411937672957031250000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (69:ℕ) = 2*(33+1)+1 by decide,zero_odd_step]
  rw [level_33]
  ring

theorem level_35 : evenMoment 71 0 = (408198165420297505432223590676175334169200622593365410273437500000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (71:ℕ) = 2*(34+1)+1 by decide,zero_odd_step]
  rw [level_34]
  ring

theorem level_36 : evenMoment 73 0 = (583723376551025432768079734666930727861956890308512536691015625000000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (73:ℕ) = 2*(35+1)+1 by decide,zero_odd_step]
  rw [level_35]
  ring

theorem level_37 : evenMoment 75 0 = (858073363530007386169077209960388169957076628753513428935792968750000000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (75:ℕ) = 2*(36+1)+1 by decide,zero_odd_step]
  rw [level_36]
  ring

theorem level_38 : evenMoment 77 0 = (1295690778930311153115306587040186136635185709417805277693047382812500000000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (77:ℕ) = 2*(37+1)+1 by decide,zero_odd_step]
  rw [level_37]
  ring

theorem level_39 : evenMoment 79 0 = (2008320707341982287328725209912288511784537849597598180424223443359375000000000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (79:ℕ) = 2*(38+1)+1 by decide,zero_odd_step]
  rw [level_38]
  ring

theorem level_40 : evenMoment 81 0 = (3193229924673751836852673083760538733737415180860181106874515274941406250000000000000000000000000000000000000000:ℝ)*evenMoment 1 0 := by
  rw [show (81:ℕ) = 2*(39+1)+1 by decide,zero_odd_step]
  rw [level_39]
  ring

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
#print axioms level_40
end M16QuarticOddAudit
