import Mathlib

noncomputable section
namespace Manuscript15.ReviewV4

-- independent-proof potential-v2
-- M15v4|eq|1483|327|eq:grav-pot20-v2|-|eq1483|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1483 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^0 =
      90*x*z^1 - 144*z^1 + 252*z^2 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1483
-- end-independent-proof

-- independent-proof potential-v4
-- M15v4|eq|1484|327|eq:grav-pot20-v4|-|eq1484|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1484 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^1 +
      1*972*z^2*(1-x-z)*(4-9*z)^0 =
      360*x*z^1 - 576*z^1 - 1782*x*z^2 + 3276*z^2 - 3240*z^3 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1484
-- end-independent-proof

-- independent-proof potential-v6
-- M15v4|eq|1485|327|eq:grav-pot20-v6|-|eq1485|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1485 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^2 +
      2*972*z^2*(1-x-z)*(4-9*z)^1 =
      1440*x*z^1 - 2304*z^1 - 14256*x*z^2 + 22176*z^2 + 24786*x*z^3 - 55080*z^3 + 37908*z^4 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1485
-- end-independent-proof

-- independent-proof potential-v8
-- M15v4|eq|1486|327|eq:grav-pot20-v8|-|eq1486|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1486 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^3 +
      3*972*z^2*(1-x-z)*(4-9*z)^2 =
      5760*x*z^1 - 9216*z^1 - 85536*x*z^2 + 124992*z^2 + 297432*x*z^3 - 505440*z^3 - 301806*x*z^4 + 796068*z^4 - 419904*z^5 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1486
-- end-independent-proof

-- independent-proof potential-v10
-- M15v4|eq|1487|327|eq:grav-pot20-v10|-|eq1487|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1487 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^4 +
      4*972*z^2*(1-x-z)*(4-9*z)^3 =
      23040*x*z^1 - 36864*z^1 - 456192*x*z^2 + 645120*z^2 + 2379456*x*z^3 - 3628800*z^3 - 4828896*x*z^4 + 9097920*z^4 + 3424842*x*z^5 - 10497600*z^5 + 4487724*z^6 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1487
-- end-independent-proof

-- independent-proof potential-v12
-- M15v4|eq|1488|327|eq:grav-pot20-v12|-|eq1488|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1488 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^5 +
      5*972*z^2*(1-x-z)*(4-9*z)^4 =
      92160*x*z^1 - 147456*z^1 - 2280960*x*z^2 + 3161088*z^2 + 15863040*x*z^3 - 22809600*z^3 - 48288960*x*z^4 + 78848640*z^4 + 68496840*x*z^5 - 142767360*z^5 - 37200870*x*z^6 + 130143996*z^6 - 46766808*z^7 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1488
-- end-independent-proof

-- independent-proof potential-v14
-- M15v4|eq|1489|327|eq:grav-pot20-v14|-|eq1489|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1489 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^6 +
      6*972*z^2*(1-x-z)*(4-9*z)^5 =
      368640*x*z^1 - 589824*z^1 - 10948608*x*z^2 + 14966784*z^2 + 95178240*x*z^3 - 131880960*z^3 - 386311680*x*z^4 + 582266880*z^4 + 821962080*x*z^5 - 1444469760*z^5 - 892820880*x*z^6 + 2046402144*z^6 + 392203458*x*z^7 - 1543304664*z^7 + 478296900*z^8 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1489
-- end-independent-proof

-- independent-proof potential-v16
-- M15v4|eq|1490|328|eq:grav-pot20-v16|-|eq1490|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1490 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^7 +
      7*972*z^2*(1-x-z)*(4-9*z)^6 =
      1474560*x*z^1 - 2359296*z^1 - 51093504*x*z^2 + 69156864*z^2 + 532998144*x*z^3 - 719953920*z^3 - 2704181760*x*z^4 + 3872074752*z^4 + 7671646080*x*z^5 - 12227604480*z^5 - 12499492320*x*z^6 + 23623379136*z^6 + 10981696824*x*z^7 - 27498883104*z^7 - 4046391774*x*z^8 + 17696985300*z^8 - 4821232752*z^9 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1490
-- end-independent-proof

-- independent-proof potential-v18
-- M15v4|eq|1491|328|eq:grav-pot20-v18|-|eq1491|Compare the rational expansion coefficient against the explicit polynomial.
theorem eq1491 (x z : ℝ) :
    (90*x*z+252*z^2-144*z)*(4-9*z)^8 +
      8*972*z^2*(1-x-z)*(4-9*z)^7 =
      5898240*x*z^1 - 9437184*z^1 - 233570304*x*z^2 + 313786368*z^2 + 2842656768*x*z^3 - 3768975360*z^3 - 17306763264*x*z^4 + 23911759872*z^4 + 61373168640*x*z^5 - 91801092096*z^5 - 133327918080*x*z^6 + 225176039424*z^6 + 175707149184*x*z^7 - 356176009728*z^7 - 129484536768*x*z^8 + 352026518400*z^8 + 41066571834*x*z^9 - 197670542832*z^9 + 48040140636*z^10 := by
  ring

#print axioms Manuscript15.ReviewV4.eq1491
-- end-independent-proof

-- independent-proof remainder-order-4
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v2.
theorem remainderThroughV2 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      t^2*(A*q^1*(1-q*t)+B*q^0*(1-0*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV2
-- end-independent-proof

-- independent-proof remainder-order-6
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v4.
theorem remainderThroughV4 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      t^3*(A*q^2*(1-q*t)+B*q^1*(2-1*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV4
-- end-independent-proof

-- independent-proof remainder-order-8
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v6.
theorem remainderThroughV6 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      t^4*(A*q^3*(1-q*t)+B*q^2*(3-2*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV6
-- end-independent-proof

-- independent-proof remainder-order-10
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v8.
theorem remainderThroughV8 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      (A*q^3+3*B*q^2)*t^4 +
      t^5*(A*q^4*(1-q*t)+B*q^3*(4-3*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV8
-- end-independent-proof

-- independent-proof remainder-order-12
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v10.
theorem remainderThroughV10 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      (A*q^3+3*B*q^2)*t^4 +
      (A*q^4+4*B*q^3)*t^5 +
      t^6*(A*q^5*(1-q*t)+B*q^4*(5-4*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV10
-- end-independent-proof

-- independent-proof remainder-order-14
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v12.
theorem remainderThroughV12 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      (A*q^3+3*B*q^2)*t^4 +
      (A*q^4+4*B*q^3)*t^5 +
      (A*q^5+5*B*q^4)*t^6 +
      t^7*(A*q^6*(1-q*t)+B*q^5*(6-5*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV12
-- end-independent-proof

-- independent-proof remainder-order-16
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v14.
theorem remainderThroughV14 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      (A*q^3+3*B*q^2)*t^4 +
      (A*q^4+4*B*q^3)*t^5 +
      (A*q^5+5*B*q^4)*t^6 +
      (A*q^6+6*B*q^5)*t^7 +
      t^8*(A*q^7*(1-q*t)+B*q^6*(7-6*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV14
-- end-independent-proof

-- independent-proof remainder-order-18
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v16.
theorem remainderThroughV16 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      (A*q^3+3*B*q^2)*t^4 +
      (A*q^4+4*B*q^3)*t^5 +
      (A*q^5+5*B*q^4)*t^6 +
      (A*q^6+6*B*q^5)*t^7 +
      (A*q^7+7*B*q^6)*t^8 +
      t^9*(A*q^8*(1-q*t)+B*q^7*(8-7*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV16
-- end-independent-proof

-- independent-proof remainder-order-20
-- Eq. 1468. t = 1/n², q = 4-9z. Exact rational remainder through v18.
theorem remainderThroughV18 (A B q t : ℝ) (h : 1-q*t ≠ 0) :
    A*t/(1-q*t)+B*t^2/(1-q*t)^2 =
      A*t +
      (A*q^1+1*B*q^0)*t^2 +
      (A*q^2+2*B*q^1)*t^3 +
      (A*q^3+3*B*q^2)*t^4 +
      (A*q^4+4*B*q^3)*t^5 +
      (A*q^5+5*B*q^4)*t^6 +
      (A*q^6+6*B*q^5)*t^7 +
      (A*q^7+7*B*q^6)*t^8 +
      (A*q^8+8*B*q^7)*t^9 +
      t^10*(A*q^9*(1-q*t)+B*q^8*(9-8*q*t))/(1-q*t)^2 := by
  apply mul_right_cancel₀ (pow_ne_zero 2 h)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h), div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  rw [show A*t/(1-q*t)*(1-q*t)^2 = A*t*(1-q*t) by rw [sq, ← mul_assoc, div_mul_cancel₀ _ h]]
  ring

#print axioms Manuscript15.ReviewV4.remainderThroughV18
-- end-independent-proof

-- independent-proof moment-x1-z1
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX1Z1 (M : ℕ → ℕ → ℝ)
    (h1_1 : (-3:ℝ)*M 1 1=(-4:ℝ)*M 0 1+(6:ℝ)*M 0 2) :
    M 1 1 = (4/3)*M 0 1 + (-2/1)*M 0 2 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX1Z1
-- end-independent-proof

-- independent-proof moment-x1-z2
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX1Z2 (M : ℕ → ℕ → ℝ)
    (h1_2 : (-7:ℝ)*M 1 2=(-8:ℝ)*M 0 2+(10:ℝ)*M 0 3) :
    M 1 2 = (8/7)*M 0 2 + (-10/7)*M 0 3 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX1Z2
-- end-independent-proof

-- independent-proof moment-x1-z3
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX1Z3 (M : ℕ → ℕ → ℝ)
    (h1_3 : (-11:ℝ)*M 1 3=(-12:ℝ)*M 0 3+(14:ℝ)*M 0 4) :
    M 1 3 = (12/11)*M 0 3 + (-14/11)*M 0 4 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX1Z3
-- end-independent-proof

-- independent-proof moment-x1-z4
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX1Z4 (M : ℕ → ℕ → ℝ)
    (h1_4 : (-15:ℝ)*M 1 4=(-16:ℝ)*M 0 4+(18:ℝ)*M 0 5) :
    M 1 4 = (16/15)*M 0 4 + (-6/5)*M 0 5 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX1Z4
-- end-independent-proof

-- independent-proof moment-x2-z1
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX2Z1 (M : ℕ → ℕ → ℝ)
    (h2_1 : (-1:ℝ)*M 2 1=(-2:ℝ)*M 1 1+(4:ℝ)*M 1 2)
    (h1_1 : (-3:ℝ)*M 1 1=(-4:ℝ)*M 0 1+(6:ℝ)*M 0 2)
    (h1_2 : (-7:ℝ)*M 1 2=(-8:ℝ)*M 0 2+(10:ℝ)*M 0 3) :
    M 2 1 = (8/3)*M 0 1 + (-60/7)*M 0 2 + (40/7)*M 0 3 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX2Z1
-- end-independent-proof

-- independent-proof moment-x2-z2
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX2Z2 (M : ℕ → ℕ → ℝ)
    (h2_2 : (-5:ℝ)*M 2 2=(-6:ℝ)*M 1 2+(8:ℝ)*M 1 3)
    (h1_2 : (-7:ℝ)*M 1 2=(-8:ℝ)*M 0 2+(10:ℝ)*M 0 3)
    (h1_3 : (-11:ℝ)*M 1 3=(-12:ℝ)*M 0 3+(14:ℝ)*M 0 4) :
    M 2 2 = (48/35)*M 0 2 + (-1332/385)*M 0 3 + (112/55)*M 0 4 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX2Z2
-- end-independent-proof

-- independent-proof moment-x2-z3
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX2Z3 (M : ℕ → ℕ → ℝ)
    (h2_3 : (-9:ℝ)*M 2 3=(-10:ℝ)*M 1 3+(12:ℝ)*M 1 4)
    (h1_3 : (-11:ℝ)*M 1 3=(-12:ℝ)*M 0 3+(14:ℝ)*M 0 4)
    (h1_4 : (-15:ℝ)*M 1 4=(-16:ℝ)*M 0 4+(18:ℝ)*M 0 5) :
    M 2 3 = (40/33)*M 0 3 + (-156/55)*M 0 4 + (8/5)*M 0 5 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX2Z3
-- end-independent-proof

-- independent-proof moment-x3-z1
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX3Z1 (M : ℕ → ℕ → ℝ)
    (h3_1 : (1:ℝ)*M 3 1=(0:ℝ)*M 2 1+(2:ℝ)*M 2 2)
    (h2_2 : (-5:ℝ)*M 2 2=(-6:ℝ)*M 1 2+(8:ℝ)*M 1 3)
    (h1_2 : (-7:ℝ)*M 1 2=(-8:ℝ)*M 0 2+(10:ℝ)*M 0 3)
    (h1_3 : (-11:ℝ)*M 1 3=(-12:ℝ)*M 0 3+(14:ℝ)*M 0 4) :
    M 3 1 = (96/35)*M 0 2 + (-2664/385)*M 0 3 + (224/55)*M 0 4 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX3Z1
-- end-independent-proof

-- independent-proof moment-x3-z2
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX3Z2 (M : ℕ → ℕ → ℝ)
    (h3_2 : (-3:ℝ)*M 3 2=(-4:ℝ)*M 2 2+(6:ℝ)*M 2 3)
    (h2_2 : (-5:ℝ)*M 2 2=(-6:ℝ)*M 1 2+(8:ℝ)*M 1 3)
    (h2_3 : (-9:ℝ)*M 2 3=(-10:ℝ)*M 1 3+(12:ℝ)*M 1 4)
    (h1_2 : (-7:ℝ)*M 1 2=(-8:ℝ)*M 0 2+(10:ℝ)*M 0 3)
    (h1_3 : (-11:ℝ)*M 1 3=(-12:ℝ)*M 0 3+(14:ℝ)*M 0 4)
    (h1_4 : (-15:ℝ)*M 1 4=(-16:ℝ)*M 0 4+(18:ℝ)*M 0 5) :
    M 3 2 = (64/35)*M 0 2 + (-8128/1155)*M 0 3 + (1384/165)*M 0 4 + (-16/5)*M 0 5 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX3Z2
-- end-independent-proof

-- independent-proof moment-x4-z1
-- Eq. 1482. Eliminate all positive x powers using only the displayed periodic moment relations.
theorem reduceX4Z1 (M : ℕ → ℕ → ℝ)
    (h4_1 : (3:ℝ)*M 4 1=(2:ℝ)*M 3 1+(0:ℝ)*M 3 2)
    (h3_1 : (1:ℝ)*M 3 1=(0:ℝ)*M 2 1+(2:ℝ)*M 2 2)
    (h2_2 : (-5:ℝ)*M 2 2=(-6:ℝ)*M 1 2+(8:ℝ)*M 1 3)
    (h1_2 : (-7:ℝ)*M 1 2=(-8:ℝ)*M 0 2+(10:ℝ)*M 0 3)
    (h1_3 : (-11:ℝ)*M 1 3=(-12:ℝ)*M 0 3+(14:ℝ)*M 0 4) :
    M 4 1 = (64/35)*M 0 2 + (-1776/385)*M 0 3 + (448/165)*M 0 4 := by
  linarith

#print axioms Manuscript15.ReviewV4.reduceX4Z1
-- end-independent-proof

-- independent-proof chebyshev-difference
-- M15v4|eq|1461|323|eq:grav-cheb-determinant|-|eq1461|Derive the second-kind determinant expression from the two recurrences.
theorem eq1461 (t : ℝ) (S A : ℕ → ℝ) (s : S 0=1) (u : S 1=t) (a : A 0=2) (b : A 1=t)
    (r : ∀ i, S (i+2)=t*S (i+1)-S i) (q : ∀ i, A (i+2)=t*A (i+1)-A i) (n : ℕ) :
    A (n+2)-2=S (n+2)-S n-2 := by
  have h : A (n+2)=S (n+2)-S n ∧ A (n+3)=S (n+3)-S (n+1) := by
    induction n with
    | zero =>
      constructor
      · rw [q 0,r 0,a,b,s,u]; ring
      · rw [q 1,r 1,q 0,r 0,a,b,s,u]; ring
    | succ i ih =>
      refine ⟨ih.2,?_⟩
      change A (i+4)=S (i+4)-S (i+2)
      rw [q (i+2),r (i+2),ih.1,ih.2]
      linarith only [r i]
  rw [h.1]

#print axioms Manuscript15.ReviewV4.eq1461
-- end-independent-proof

-- independent-proof chebyshev-square
-- M15v4|eq|1462|323|eq:grav-cheb-ratio|-|eq1462|Recover the square ratio at t=x²-2 from the two monic recurrences.
theorem eq1462 (x : ℝ) (S A : ℕ → ℝ) (s : S 0=1) (u : S 1=x) (a : A 0=2) (b : A 1=x^2-2)
    (r : ∀ i, S (i+2)=x*S (i+1)-S i) (q : ∀ i, A (i+2)=(x^2-2)*A (i+1)-A i)
    (hx : x^2-4 ≠ 0) (n : ℕ) : (A (n+1)-2)/(x^2-4)=S n^2 := by
  have h : A (n+1)-2=(x^2-4)*S n^2 ∧ A (n+2)-2=(x^2-4)*S (n+1)^2 ∧
      S (n+1)^2+S n^2-x*S n*S (n+1)=1 := by
    induction n with
    | zero =>
      rw [q 0,a,b,u,s]
      constructor
      · ring
      · constructor <;> ring
    | succ i ih =>
      refine ⟨ih.2.1,?_,?_⟩
      · change A (i+3)-2=(x^2-4)*S (i+2)^2
        rw [q (i+1),r i]
        linear_combination (x^2-2)*ih.2.1 - ih.1 - 2*(x^2-4)*ih.2.2
      · change S (i+2)^2+S (i+1)^2-x*S (i+1)*S (i+2)=1
        rw [r i]
        linear_combination ih.2.2
  rw [div_eq_iff hx,h.1,mul_comm]

#print axioms Manuscript15.ReviewV4.eq1462
-- end-independent-proof

-- independent-proof log-weight
-- M15v4|eq|1479|325|eq:grav-nonstatic-W|-|eq1479|Logarithmic derivative using the first jets of the scale and z.
theorem eq1479 (a H z d : ℝ) (ha : 0<a) (hd : 0<d+9*z) :
    (-(2*(a*H)/a)-9*(-4*H*z)/(d+9*z))/2 = -H+18*H*z/(d+9*z) := by
  field_simp <;> ring

#print axioms Manuscript15.ReviewV4.eq1479
-- end-independent-proof

-- independent-proof exact-potential
-- M15v4|eq|1467|324|eq:grav-nonstatic-exact-pot|-|eq1467|Expand W derivative plus W squared plus R using the background relation.
theorem eq1467 (x z H N : ℝ) (hh : H^2=1-x-z) (hd : N-4+9*z ≠ 0) :
    let D := N-4+9*z
    let W := -H+18*H*z/D
    let Wp := x-2*z+18*((-x+2*z)*z-4*H^2*z)/D+648*H^2*z^2/D^2
    Wp+W^2+(N-1)*(N-4-3*z)/D = N-15*z+(90*x*z+252*z^2-144*z)/D+972*z^2*(1-x-z)/D^2 := by
  dsimp only
  rw [show (-H+18*H*z/(N-4+9*z))^2 = H^2*(1-18*z/(N-4+9*z))^2 by ring, hh]
  generalize he : N-4+9*z = d at hd ⊢
  field_simp [hd] <;> rw [← he] <;> ring

#print axioms Manuscript15.ReviewV4.eq1467
-- end-independent-proof

-- independent-proof moment-denominator
theorem momentOddDenominator (a b : ℤ) : 2*a-2-4*b+1 ≠ 0 := by
  omega

#print axioms Manuscript15.ReviewV4.momentOddDenominator
-- end-independent-proof

-- independent-proof moment-recurrence
-- M15v4|eq|1482|326|eq:grav-nonstatic-moment-rec|-|eq1482|Solve the integral relation from the periodic derivative.
theorem eq1482 (t X Y Z : ℝ) (hn : t+1 ≠ 0) (h : -X+2*Z+t*(Y-X-Z)=0) :
    X=1/(t+1)*(t*Y+(2-t)*Z) := by
  field_simp <;> linarith

#print axioms Manuscript15.ReviewV4.eq1482
-- end-independent-proof

-- independent-proof floquet-cubic
-- M15v4|eq|1478|325|eq:grav-nonstatic-c3|-|eq1478|Integrate the cubic Riccati coefficient given the mixed moment and periodic boundary cancellation.
theorem eq1478 (I J X C : ℝ) (hm : -3*X= -4*I+6*J)
    (hc : 2*C=90*X+252*J-144*I-225/4*J) : C=63/8*J-12*I := by
  linarith

#print axioms Manuscript15.ReviewV4.eq1478
-- end-independent-proof

-- independent-proof first-column
theorem floquetFirstColumn (j : ℕ) (I J X : ℝ) (hm : -3*X= -4*I+6*J) :
    (4:ℝ)^j*(90*X-144*I)/2 = -12*4^j*I-90*4^j*J := by
  linear_combination -15*(4:ℝ)^j*hm

#print axioms Manuscript15.ReviewV4.floquetFirstColumn
-- end-independent-proof

-- independent-proof riccati-quadratic
theorem riccatiQuadratic (H z p : ℝ) (h : 2*p+(-15/2)*(-4*H*z)=0) :
    p= -15*H*z := by linarith

#print axioms Manuscript15.ReviewV4.riccatiQuadratic
-- end-independent-proof

-- independent-proof spectral-gap
theorem staticGap (n k P : ℝ) (hn : 3 ≤ n) (hp : 0<P) :
    4 ≤ 4*Real.pi^2*k^2/P^2+n^2-5 ∧ 5/n^2 ≤ 5/9 := by
  have h : 9 ≤ n^2 := by nlinarith
  constructor
  · linarith [show 0 ≤ 4*Real.pi^2*k^2/P^2 by positivity]
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h

#print axioms Manuscript15.ReviewV4.staticGap
-- end-independent-proof

-- independent-proof riccati-lipschitz
theorem riccatiLipschitz (a b r : ℝ) (ha : |a| ≤ r) (hb : |b| ≤ r) :
    |a^2-b^2| ≤ 2*r*|a-b| := by
  rw [sq_sub_sq, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith [abs_add_le a b]

#print axioms Manuscript15.ReviewV4.riccatiLipschitz
-- end-independent-proof

-- independent-proof riccati-ball
theorem riccatiBall (n r e u : ℝ) (hn : 0<n) (hu : |u| ≤ r)
    (he : |e| ≤ n*r/2) (hr : r ≤ n/2) : |e+u^2|/n ≤ r := by
  rw [div_le_iff₀ hn]
  have h : 0 ≤ r := le_trans (abs_nonneg _) hu
  have h2 : |u^2| ≤ r*r := by rw [abs_pow,pow_two]; exact mul_self_le_mul_self (abs_nonneg _) hu
  linarith [abs_add_le e (u^2),mul_le_mul_of_nonneg_left hr h]

#print axioms Manuscript15.ReviewV4.riccatiBall
-- end-independent-proof

end Manuscript15.ReviewV4
