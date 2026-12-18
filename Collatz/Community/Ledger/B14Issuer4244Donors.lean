/- B14 issuer 4244 whole-line donor contacts + price wrapper (mali n-be96846afa; board kolpakovalexander; following n-a1d816bd1a).
Standalone shortcut arithmetic only: no ledger import, no Paid/Residual claim. Floor/trit coupons not formalized.
-/
namespace B14Issuer4244Donors

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => step (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = step (iter k n) := rfl

def ownerS (t : Nat) : Nat := 833545882162 + 1174136684544 * t
def donorD61 (t : Nat) : Nat := 14732725529436770098 + 20752587082923245568 * t
def donorD67 (t : Nat) : Nat := 942894433882340020018 + 1328165573307087716352 * t

theorem owner29 (t : Nat) : iter 29 (833545882162 + 1174136684544 * t) = 
    7426038599 + 10460353203 * t := by
  have h0 : iter 0 (833545882162 + 1174136684544 * t) = 833545882162 + 1174136684544 * t := rfl
  have h1 : iter 1 (833545882162 + 1174136684544 * t) = 416772941081 + 587068342272 * t := by
    rw [iter_succ, h0]
    have hp : (833545882162 + 1174136684544 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (833545882162 + 1174136684544 * t) = 625159411622 + 880602513408 * t := by
    rw [iter_succ, h1]
    have hp : (416772941081 + 587068342272 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (833545882162 + 1174136684544 * t) = 312579705811 + 440301256704 * t := by
    rw [iter_succ, h2]
    have hp : (625159411622 + 880602513408 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (833545882162 + 1174136684544 * t) = 468869558717 + 660451885056 * t := by
    rw [iter_succ, h3]
    have hp : (312579705811 + 440301256704 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (833545882162 + 1174136684544 * t) = 703304338076 + 990677827584 * t := by
    rw [iter_succ, h4]
    have hp : (468869558717 + 660451885056 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (833545882162 + 1174136684544 * t) = 351652169038 + 495338913792 * t := by
    rw [iter_succ, h5]
    have hp : (703304338076 + 990677827584 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (833545882162 + 1174136684544 * t) = 175826084519 + 247669456896 * t := by
    rw [iter_succ, h6]
    have hp : (351652169038 + 495338913792 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (833545882162 + 1174136684544 * t) = 263739126779 + 371504185344 * t := by
    rw [iter_succ, h7]
    have hp : (175826084519 + 247669456896 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (833545882162 + 1174136684544 * t) = 395608690169 + 557256278016 * t := by
    rw [iter_succ, h8]
    have hp : (263739126779 + 371504185344 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (833545882162 + 1174136684544 * t) = 593413035254 + 835884417024 * t := by
    rw [iter_succ, h9]
    have hp : (395608690169 + 557256278016 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (833545882162 + 1174136684544 * t) = 296706517627 + 417942208512 * t := by
    rw [iter_succ, h10]
    have hp : (593413035254 + 835884417024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (833545882162 + 1174136684544 * t) = 445059776441 + 626913312768 * t := by
    rw [iter_succ, h11]
    have hp : (296706517627 + 417942208512 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (833545882162 + 1174136684544 * t) = 667589664662 + 940369969152 * t := by
    rw [iter_succ, h12]
    have hp : (445059776441 + 626913312768 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (833545882162 + 1174136684544 * t) = 333794832331 + 470184984576 * t := by
    rw [iter_succ, h13]
    have hp : (667589664662 + 940369969152 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (833545882162 + 1174136684544 * t) = 500692248497 + 705277476864 * t := by
    rw [iter_succ, h14]
    have hp : (333794832331 + 470184984576 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (833545882162 + 1174136684544 * t) = 751038372746 + 1057916215296 * t := by
    rw [iter_succ, h15]
    have hp : (500692248497 + 705277476864 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (833545882162 + 1174136684544 * t) = 375519186373 + 528958107648 * t := by
    rw [iter_succ, h16]
    have hp : (751038372746 + 1057916215296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (833545882162 + 1174136684544 * t) = 563278779560 + 793437161472 * t := by
    rw [iter_succ, h17]
    have hp : (375519186373 + 528958107648 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (833545882162 + 1174136684544 * t) = 281639389780 + 396718580736 * t := by
    rw [iter_succ, h18]
    have hp : (563278779560 + 793437161472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (833545882162 + 1174136684544 * t) = 140819694890 + 198359290368 * t := by
    rw [iter_succ, h19]
    have hp : (281639389780 + 396718580736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (833545882162 + 1174136684544 * t) = 70409847445 + 99179645184 * t := by
    rw [iter_succ, h20]
    have hp : (140819694890 + 198359290368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (833545882162 + 1174136684544 * t) = 105614771168 + 148769467776 * t := by
    rw [iter_succ, h21]
    have hp : (70409847445 + 99179645184 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (833545882162 + 1174136684544 * t) = 52807385584 + 74384733888 * t := by
    rw [iter_succ, h22]
    have hp : (105614771168 + 148769467776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (833545882162 + 1174136684544 * t) = 26403692792 + 37192366944 * t := by
    rw [iter_succ, h23]
    have hp : (52807385584 + 74384733888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (833545882162 + 1174136684544 * t) = 13201846396 + 18596183472 * t := by
    rw [iter_succ, h24]
    have hp : (26403692792 + 37192366944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (833545882162 + 1174136684544 * t) = 6600923198 + 9298091736 * t := by
    rw [iter_succ, h25]
    have hp : (13201846396 + 18596183472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (833545882162 + 1174136684544 * t) = 3300461599 + 4649045868 * t := by
    rw [iter_succ, h26]
    have hp : (6600923198 + 9298091736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (833545882162 + 1174136684544 * t) = 4950692399 + 6973568802 * t := by
    rw [iter_succ, h27]
    have hp : (3300461599 + 4649045868 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (833545882162 + 1174136684544 * t) = 7426038599 + 10460353203 * t := by
    rw [iter_succ, h28]
    have hp : (4950692399 + 6973568802 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h29

theorem owner29_companion (t : Nat) : iter 29 (7501912939457 + 10567230160896 * t) = 
    200503042139 + 282429536481 * t := by
  have h0 : iter 0 (7501912939457 + 10567230160896 * t) = 7501912939457 + 10567230160896 * t := rfl
  have h1 : iter 1 (7501912939457 + 10567230160896 * t) = 11252869409186 + 15850845241344 * t := by
    rw [iter_succ, h0]
    have hp : (7501912939457 + 10567230160896 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (7501912939457 + 10567230160896 * t) = 5626434704593 + 7925422620672 * t := by
    rw [iter_succ, h1]
    have hp : (11252869409186 + 15850845241344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (7501912939457 + 10567230160896 * t) = 8439652056890 + 11888133931008 * t := by
    rw [iter_succ, h2]
    have hp : (5626434704593 + 7925422620672 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (7501912939457 + 10567230160896 * t) = 4219826028445 + 5944066965504 * t := by
    rw [iter_succ, h3]
    have hp : (8439652056890 + 11888133931008 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (7501912939457 + 10567230160896 * t) = 6329739042668 + 8916100448256 * t := by
    rw [iter_succ, h4]
    have hp : (4219826028445 + 5944066965504 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (7501912939457 + 10567230160896 * t) = 3164869521334 + 4458050224128 * t := by
    rw [iter_succ, h5]
    have hp : (6329739042668 + 8916100448256 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (7501912939457 + 10567230160896 * t) = 1582434760667 + 2229025112064 * t := by
    rw [iter_succ, h6]
    have hp : (3164869521334 + 4458050224128 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (7501912939457 + 10567230160896 * t) = 2373652141001 + 3343537668096 * t := by
    rw [iter_succ, h7]
    have hp : (1582434760667 + 2229025112064 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (7501912939457 + 10567230160896 * t) = 3560478211502 + 5015306502144 * t := by
    rw [iter_succ, h8]
    have hp : (2373652141001 + 3343537668096 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (7501912939457 + 10567230160896 * t) = 1780239105751 + 2507653251072 * t := by
    rw [iter_succ, h9]
    have hp : (3560478211502 + 5015306502144 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (7501912939457 + 10567230160896 * t) = 2670358658627 + 3761479876608 * t := by
    rw [iter_succ, h10]
    have hp : (1780239105751 + 2507653251072 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (7501912939457 + 10567230160896 * t) = 4005537987941 + 5642219814912 * t := by
    rw [iter_succ, h11]
    have hp : (2670358658627 + 3761479876608 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (7501912939457 + 10567230160896 * t) = 6008306981912 + 8463329722368 * t := by
    rw [iter_succ, h12]
    have hp : (4005537987941 + 5642219814912 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (7501912939457 + 10567230160896 * t) = 3004153490956 + 4231664861184 * t := by
    rw [iter_succ, h13]
    have hp : (6008306981912 + 8463329722368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (7501912939457 + 10567230160896 * t) = 1502076745478 + 2115832430592 * t := by
    rw [iter_succ, h14]
    have hp : (3004153490956 + 4231664861184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (7501912939457 + 10567230160896 * t) = 751038372739 + 1057916215296 * t := by
    rw [iter_succ, h15]
    have hp : (1502076745478 + 2115832430592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (7501912939457 + 10567230160896 * t) = 1126557559109 + 1586874322944 * t := by
    rw [iter_succ, h16]
    have hp : (751038372739 + 1057916215296 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (7501912939457 + 10567230160896 * t) = 1689836338664 + 2380311484416 * t := by
    rw [iter_succ, h17]
    have hp : (1126557559109 + 1586874322944 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (7501912939457 + 10567230160896 * t) = 844918169332 + 1190155742208 * t := by
    rw [iter_succ, h18]
    have hp : (1689836338664 + 2380311484416 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (7501912939457 + 10567230160896 * t) = 422459084666 + 595077871104 * t := by
    rw [iter_succ, h19]
    have hp : (844918169332 + 1190155742208 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (7501912939457 + 10567230160896 * t) = 211229542333 + 297538935552 * t := by
    rw [iter_succ, h20]
    have hp : (422459084666 + 595077871104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (7501912939457 + 10567230160896 * t) = 316844313500 + 446308403328 * t := by
    rw [iter_succ, h21]
    have hp : (211229542333 + 297538935552 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (7501912939457 + 10567230160896 * t) = 158422156750 + 223154201664 * t := by
    rw [iter_succ, h22]
    have hp : (316844313500 + 446308403328 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (7501912939457 + 10567230160896 * t) = 79211078375 + 111577100832 * t := by
    rw [iter_succ, h23]
    have hp : (158422156750 + 223154201664 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (7501912939457 + 10567230160896 * t) = 118816617563 + 167365651248 * t := by
    rw [iter_succ, h24]
    have hp : (79211078375 + 111577100832 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (7501912939457 + 10567230160896 * t) = 178224926345 + 251048476872 * t := by
    rw [iter_succ, h25]
    have hp : (118816617563 + 167365651248 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (7501912939457 + 10567230160896 * t) = 267337389518 + 376572715308 * t := by
    rw [iter_succ, h26]
    have hp : (178224926345 + 251048476872 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (7501912939457 + 10567230160896 * t) = 133668694759 + 188286357654 * t := by
    rw [iter_succ, h27]
    have hp : (267337389518 + 376572715308 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (7501912939457 + 10567230160896 * t) = 200503042139 + 282429536481 * t := by
    rw [iter_succ, h28]
    have hp : (133668694759 + 188286357654 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h29

theorem d61 (t : Nat) : iter 61 (14732725529436770098 + 20752587082923245568 * t) = 
    7426038599 + 10460353203 * t := by
  have h0 : iter 0 (14732725529436770098 + 20752587082923245568 * t) = 14732725529436770098 + 20752587082923245568 * t := rfl
  have h1 : iter 1 (14732725529436770098 + 20752587082923245568 * t) = 7366362764718385049 + 10376293541461622784 * t := by
    rw [iter_succ, h0]
    have hp : (14732725529436770098 + 20752587082923245568 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (14732725529436770098 + 20752587082923245568 * t) = 11049544147077577574 + 15564440312192434176 * t := by
    rw [iter_succ, h1]
    have hp : (7366362764718385049 + 10376293541461622784 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (14732725529436770098 + 20752587082923245568 * t) = 5524772073538788787 + 7782220156096217088 * t := by
    rw [iter_succ, h2]
    have hp : (11049544147077577574 + 15564440312192434176 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (14732725529436770098 + 20752587082923245568 * t) = 8287158110308183181 + 11673330234144325632 * t := by
    rw [iter_succ, h3]
    have hp : (5524772073538788787 + 7782220156096217088 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (14732725529436770098 + 20752587082923245568 * t) = 12430737165462274772 + 17509995351216488448 * t := by
    rw [iter_succ, h4]
    have hp : (8287158110308183181 + 11673330234144325632 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (14732725529436770098 + 20752587082923245568 * t) = 6215368582731137386 + 8754997675608244224 * t := by
    rw [iter_succ, h5]
    have hp : (12430737165462274772 + 17509995351216488448 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (14732725529436770098 + 20752587082923245568 * t) = 3107684291365568693 + 4377498837804122112 * t := by
    rw [iter_succ, h6]
    have hp : (6215368582731137386 + 8754997675608244224 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (14732725529436770098 + 20752587082923245568 * t) = 4661526437048353040 + 6566248256706183168 * t := by
    rw [iter_succ, h7]
    have hp : (3107684291365568693 + 4377498837804122112 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (14732725529436770098 + 20752587082923245568 * t) = 2330763218524176520 + 3283124128353091584 * t := by
    rw [iter_succ, h8]
    have hp : (4661526437048353040 + 6566248256706183168 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (14732725529436770098 + 20752587082923245568 * t) = 1165381609262088260 + 1641562064176545792 * t := by
    rw [iter_succ, h9]
    have hp : (2330763218524176520 + 3283124128353091584 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (14732725529436770098 + 20752587082923245568 * t) = 582690804631044130 + 820781032088272896 * t := by
    rw [iter_succ, h10]
    have hp : (1165381609262088260 + 1641562064176545792 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (14732725529436770098 + 20752587082923245568 * t) = 291345402315522065 + 410390516044136448 * t := by
    rw [iter_succ, h11]
    have hp : (582690804631044130 + 820781032088272896 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (14732725529436770098 + 20752587082923245568 * t) = 437018103473283098 + 615585774066204672 * t := by
    rw [iter_succ, h12]
    have hp : (291345402315522065 + 410390516044136448 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (14732725529436770098 + 20752587082923245568 * t) = 218509051736641549 + 307792887033102336 * t := by
    rw [iter_succ, h13]
    have hp : (437018103473283098 + 615585774066204672 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (14732725529436770098 + 20752587082923245568 * t) = 327763577604962324 + 461689330549653504 * t := by
    rw [iter_succ, h14]
    have hp : (218509051736641549 + 307792887033102336 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (14732725529436770098 + 20752587082923245568 * t) = 163881788802481162 + 230844665274826752 * t := by
    rw [iter_succ, h15]
    have hp : (327763577604962324 + 461689330549653504 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (14732725529436770098 + 20752587082923245568 * t) = 81940894401240581 + 115422332637413376 * t := by
    rw [iter_succ, h16]
    have hp : (163881788802481162 + 230844665274826752 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (14732725529436770098 + 20752587082923245568 * t) = 122911341601860872 + 173133498956120064 * t := by
    rw [iter_succ, h17]
    have hp : (81940894401240581 + 115422332637413376 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (14732725529436770098 + 20752587082923245568 * t) = 61455670800930436 + 86566749478060032 * t := by
    rw [iter_succ, h18]
    have hp : (122911341601860872 + 173133498956120064 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (14732725529436770098 + 20752587082923245568 * t) = 30727835400465218 + 43283374739030016 * t := by
    rw [iter_succ, h19]
    have hp : (61455670800930436 + 86566749478060032 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (14732725529436770098 + 20752587082923245568 * t) = 15363917700232609 + 21641687369515008 * t := by
    rw [iter_succ, h20]
    have hp : (30727835400465218 + 43283374739030016 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (14732725529436770098 + 20752587082923245568 * t) = 23045876550348914 + 32462531054272512 * t := by
    rw [iter_succ, h21]
    have hp : (15363917700232609 + 21641687369515008 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (14732725529436770098 + 20752587082923245568 * t) = 11522938275174457 + 16231265527136256 * t := by
    rw [iter_succ, h22]
    have hp : (23045876550348914 + 32462531054272512 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (14732725529436770098 + 20752587082923245568 * t) = 17284407412761686 + 24346898290704384 * t := by
    rw [iter_succ, h23]
    have hp : (11522938275174457 + 16231265527136256 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (14732725529436770098 + 20752587082923245568 * t) = 8642203706380843 + 12173449145352192 * t := by
    rw [iter_succ, h24]
    have hp : (17284407412761686 + 24346898290704384 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (14732725529436770098 + 20752587082923245568 * t) = 12963305559571265 + 18260173718028288 * t := by
    rw [iter_succ, h25]
    have hp : (8642203706380843 + 12173449145352192 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (14732725529436770098 + 20752587082923245568 * t) = 19444958339356898 + 27390260577042432 * t := by
    rw [iter_succ, h26]
    have hp : (12963305559571265 + 18260173718028288 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (14732725529436770098 + 20752587082923245568 * t) = 9722479169678449 + 13695130288521216 * t := by
    rw [iter_succ, h27]
    have hp : (19444958339356898 + 27390260577042432 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (14732725529436770098 + 20752587082923245568 * t) = 14583718754517674 + 20542695432781824 * t := by
    rw [iter_succ, h28]
    have hp : (9722479169678449 + 13695130288521216 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (14732725529436770098 + 20752587082923245568 * t) = 7291859377258837 + 10271347716390912 * t := by
    rw [iter_succ, h29]
    have hp : (14583718754517674 + 20542695432781824 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (14732725529436770098 + 20752587082923245568 * t) = 10937789065888256 + 15407021574586368 * t := by
    rw [iter_succ, h30]
    have hp : (7291859377258837 + 10271347716390912 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (14732725529436770098 + 20752587082923245568 * t) = 5468894532944128 + 7703510787293184 * t := by
    rw [iter_succ, h31]
    have hp : (10937789065888256 + 15407021574586368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (14732725529436770098 + 20752587082923245568 * t) = 2734447266472064 + 3851755393646592 * t := by
    rw [iter_succ, h32]
    have hp : (5468894532944128 + 7703510787293184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (14732725529436770098 + 20752587082923245568 * t) = 1367223633236032 + 1925877696823296 * t := by
    rw [iter_succ, h33]
    have hp : (2734447266472064 + 3851755393646592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (14732725529436770098 + 20752587082923245568 * t) = 683611816618016 + 962938848411648 * t := by
    rw [iter_succ, h34]
    have hp : (1367223633236032 + 1925877696823296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (14732725529436770098 + 20752587082923245568 * t) = 341805908309008 + 481469424205824 * t := by
    rw [iter_succ, h35]
    have hp : (683611816618016 + 962938848411648 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (14732725529436770098 + 20752587082923245568 * t) = 170902954154504 + 240734712102912 * t := by
    rw [iter_succ, h36]
    have hp : (341805908309008 + 481469424205824 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (14732725529436770098 + 20752587082923245568 * t) = 85451477077252 + 120367356051456 * t := by
    rw [iter_succ, h37]
    have hp : (170902954154504 + 240734712102912 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (14732725529436770098 + 20752587082923245568 * t) = 42725738538626 + 60183678025728 * t := by
    rw [iter_succ, h38]
    have hp : (85451477077252 + 120367356051456 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (14732725529436770098 + 20752587082923245568 * t) = 21362869269313 + 30091839012864 * t := by
    rw [iter_succ, h39]
    have hp : (42725738538626 + 60183678025728 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (14732725529436770098 + 20752587082923245568 * t) = 32044303903970 + 45137758519296 * t := by
    rw [iter_succ, h40]
    have hp : (21362869269313 + 30091839012864 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (14732725529436770098 + 20752587082923245568 * t) = 16022151951985 + 22568879259648 * t := by
    rw [iter_succ, h41]
    have hp : (32044303903970 + 45137758519296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (14732725529436770098 + 20752587082923245568 * t) = 24033227927978 + 33853318889472 * t := by
    rw [iter_succ, h42]
    have hp : (16022151951985 + 22568879259648 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (14732725529436770098 + 20752587082923245568 * t) = 12016613963989 + 16926659444736 * t := by
    rw [iter_succ, h43]
    have hp : (24033227927978 + 33853318889472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (14732725529436770098 + 20752587082923245568 * t) = 18024920945984 + 25389989167104 * t := by
    rw [iter_succ, h44]
    have hp : (12016613963989 + 16926659444736 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (14732725529436770098 + 20752587082923245568 * t) = 9012460472992 + 12694994583552 * t := by
    rw [iter_succ, h45]
    have hp : (18024920945984 + 25389989167104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (14732725529436770098 + 20752587082923245568 * t) = 4506230236496 + 6347497291776 * t := by
    rw [iter_succ, h46]
    have hp : (9012460472992 + 12694994583552 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (14732725529436770098 + 20752587082923245568 * t) = 2253115118248 + 3173748645888 * t := by
    rw [iter_succ, h47]
    have hp : (4506230236496 + 6347497291776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h49 : iter 49 (14732725529436770098 + 20752587082923245568 * t) = 1126557559124 + 1586874322944 * t := by
    rw [iter_succ, h48]
    have hp : (2253115118248 + 3173748645888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h50 : iter 50 (14732725529436770098 + 20752587082923245568 * t) = 563278779562 + 793437161472 * t := by
    rw [iter_succ, h49]
    have hp : (1126557559124 + 1586874322944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h51 : iter 51 (14732725529436770098 + 20752587082923245568 * t) = 281639389781 + 396718580736 * t := by
    rw [iter_succ, h50]
    have hp : (563278779562 + 793437161472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h52 : iter 52 (14732725529436770098 + 20752587082923245568 * t) = 422459084672 + 595077871104 * t := by
    rw [iter_succ, h51]
    have hp : (281639389781 + 396718580736 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h53 : iter 53 (14732725529436770098 + 20752587082923245568 * t) = 211229542336 + 297538935552 * t := by
    rw [iter_succ, h52]
    have hp : (422459084672 + 595077871104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h54 : iter 54 (14732725529436770098 + 20752587082923245568 * t) = 105614771168 + 148769467776 * t := by
    rw [iter_succ, h53]
    have hp : (211229542336 + 297538935552 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h55 : iter 55 (14732725529436770098 + 20752587082923245568 * t) = 52807385584 + 74384733888 * t := by
    rw [iter_succ, h54]
    have hp : (105614771168 + 148769467776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h56 : iter 56 (14732725529436770098 + 20752587082923245568 * t) = 26403692792 + 37192366944 * t := by
    rw [iter_succ, h55]
    have hp : (52807385584 + 74384733888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h57 : iter 57 (14732725529436770098 + 20752587082923245568 * t) = 13201846396 + 18596183472 * t := by
    rw [iter_succ, h56]
    have hp : (26403692792 + 37192366944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h58 : iter 58 (14732725529436770098 + 20752587082923245568 * t) = 6600923198 + 9298091736 * t := by
    rw [iter_succ, h57]
    have hp : (13201846396 + 18596183472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h59 : iter 59 (14732725529436770098 + 20752587082923245568 * t) = 3300461599 + 4649045868 * t := by
    rw [iter_succ, h58]
    have hp : (6600923198 + 9298091736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h60 : iter 60 (14732725529436770098 + 20752587082923245568 * t) = 4950692399 + 6973568802 * t := by
    rw [iter_succ, h59]
    have hp : (3300461599 + 4649045868 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h61 : iter 61 (14732725529436770098 + 20752587082923245568 * t) = 7426038599 + 10460353203 * t := by
    rw [iter_succ, h60]
    have hp : (4950692399 + 6973568802 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h61

theorem d61_companion (t : Nat) : iter 61 (132594529764930930881 + 186773283746309210112 * t) = 
    200503042139 + 282429536481 * t := by
  have h0 : iter 0 (132594529764930930881 + 186773283746309210112 * t) = 132594529764930930881 + 186773283746309210112 * t := rfl
  have h1 : iter 1 (132594529764930930881 + 186773283746309210112 * t) = 198891794647396396322 + 280159925619463815168 * t := by
    rw [iter_succ, h0]
    have hp : (132594529764930930881 + 186773283746309210112 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (132594529764930930881 + 186773283746309210112 * t) = 99445897323698198161 + 140079962809731907584 * t := by
    rw [iter_succ, h1]
    have hp : (198891794647396396322 + 280159925619463815168 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (132594529764930930881 + 186773283746309210112 * t) = 149168845985547297242 + 210119944214597861376 * t := by
    rw [iter_succ, h2]
    have hp : (99445897323698198161 + 140079962809731907584 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (132594529764930930881 + 186773283746309210112 * t) = 74584422992773648621 + 105059972107298930688 * t := by
    rw [iter_succ, h3]
    have hp : (149168845985547297242 + 210119944214597861376 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (132594529764930930881 + 186773283746309210112 * t) = 111876634489160472932 + 157589958160948396032 * t := by
    rw [iter_succ, h4]
    have hp : (74584422992773648621 + 105059972107298930688 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (132594529764930930881 + 186773283746309210112 * t) = 55938317244580236466 + 78794979080474198016 * t := by
    rw [iter_succ, h5]
    have hp : (111876634489160472932 + 157589958160948396032 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (132594529764930930881 + 186773283746309210112 * t) = 27969158622290118233 + 39397489540237099008 * t := by
    rw [iter_succ, h6]
    have hp : (55938317244580236466 + 78794979080474198016 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (132594529764930930881 + 186773283746309210112 * t) = 41953737933435177350 + 59096234310355648512 * t := by
    rw [iter_succ, h7]
    have hp : (27969158622290118233 + 39397489540237099008 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (132594529764930930881 + 186773283746309210112 * t) = 20976868966717588675 + 29548117155177824256 * t := by
    rw [iter_succ, h8]
    have hp : (41953737933435177350 + 59096234310355648512 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (132594529764930930881 + 186773283746309210112 * t) = 31465303450076383013 + 44322175732766736384 * t := by
    rw [iter_succ, h9]
    have hp : (20976868966717588675 + 29548117155177824256 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (132594529764930930881 + 186773283746309210112 * t) = 47197955175114574520 + 66483263599150104576 * t := by
    rw [iter_succ, h10]
    have hp : (31465303450076383013 + 44322175732766736384 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (132594529764930930881 + 186773283746309210112 * t) = 23598977587557287260 + 33241631799575052288 * t := by
    rw [iter_succ, h11]
    have hp : (47197955175114574520 + 66483263599150104576 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (132594529764930930881 + 186773283746309210112 * t) = 11799488793778643630 + 16620815899787526144 * t := by
    rw [iter_succ, h12]
    have hp : (23598977587557287260 + 33241631799575052288 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (132594529764930930881 + 186773283746309210112 * t) = 5899744396889321815 + 8310407949893763072 * t := by
    rw [iter_succ, h13]
    have hp : (11799488793778643630 + 16620815899787526144 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (132594529764930930881 + 186773283746309210112 * t) = 8849616595333982723 + 12465611924840644608 * t := by
    rw [iter_succ, h14]
    have hp : (5899744396889321815 + 8310407949893763072 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (132594529764930930881 + 186773283746309210112 * t) = 13274424893000974085 + 18698417887260966912 * t := by
    rw [iter_succ, h15]
    have hp : (8849616595333982723 + 12465611924840644608 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (132594529764930930881 + 186773283746309210112 * t) = 19911637339501461128 + 28047626830891450368 * t := by
    rw [iter_succ, h16]
    have hp : (13274424893000974085 + 18698417887260966912 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (132594529764930930881 + 186773283746309210112 * t) = 9955818669750730564 + 14023813415445725184 * t := by
    rw [iter_succ, h17]
    have hp : (19911637339501461128 + 28047626830891450368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (132594529764930930881 + 186773283746309210112 * t) = 4977909334875365282 + 7011906707722862592 * t := by
    rw [iter_succ, h18]
    have hp : (9955818669750730564 + 14023813415445725184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (132594529764930930881 + 186773283746309210112 * t) = 2488954667437682641 + 3505953353861431296 * t := by
    rw [iter_succ, h19]
    have hp : (4977909334875365282 + 7011906707722862592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (132594529764930930881 + 186773283746309210112 * t) = 3733432001156523962 + 5258930030792146944 * t := by
    rw [iter_succ, h20]
    have hp : (2488954667437682641 + 3505953353861431296 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (132594529764930930881 + 186773283746309210112 * t) = 1866716000578261981 + 2629465015396073472 * t := by
    rw [iter_succ, h21]
    have hp : (3733432001156523962 + 5258930030792146944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (132594529764930930881 + 186773283746309210112 * t) = 2800074000867392972 + 3944197523094110208 * t := by
    rw [iter_succ, h22]
    have hp : (1866716000578261981 + 2629465015396073472 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (132594529764930930881 + 186773283746309210112 * t) = 1400037000433696486 + 1972098761547055104 * t := by
    rw [iter_succ, h23]
    have hp : (2800074000867392972 + 3944197523094110208 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (132594529764930930881 + 186773283746309210112 * t) = 700018500216848243 + 986049380773527552 * t := by
    rw [iter_succ, h24]
    have hp : (1400037000433696486 + 1972098761547055104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (132594529764930930881 + 186773283746309210112 * t) = 1050027750325272365 + 1479074071160291328 * t := by
    rw [iter_succ, h25]
    have hp : (700018500216848243 + 986049380773527552 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (132594529764930930881 + 186773283746309210112 * t) = 1575041625487908548 + 2218611106740436992 * t := by
    rw [iter_succ, h26]
    have hp : (1050027750325272365 + 1479074071160291328 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (132594529764930930881 + 186773283746309210112 * t) = 787520812743954274 + 1109305553370218496 * t := by
    rw [iter_succ, h27]
    have hp : (1575041625487908548 + 2218611106740436992 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (132594529764930930881 + 186773283746309210112 * t) = 393760406371977137 + 554652776685109248 * t := by
    rw [iter_succ, h28]
    have hp : (787520812743954274 + 1109305553370218496 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (132594529764930930881 + 186773283746309210112 * t) = 590640609557965706 + 831979165027663872 * t := by
    rw [iter_succ, h29]
    have hp : (393760406371977137 + 554652776685109248 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (132594529764930930881 + 186773283746309210112 * t) = 295320304778982853 + 415989582513831936 * t := by
    rw [iter_succ, h30]
    have hp : (590640609557965706 + 831979165027663872 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (132594529764930930881 + 186773283746309210112 * t) = 442980457168474280 + 623984373770747904 * t := by
    rw [iter_succ, h31]
    have hp : (295320304778982853 + 415989582513831936 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (132594529764930930881 + 186773283746309210112 * t) = 221490228584237140 + 311992186885373952 * t := by
    rw [iter_succ, h32]
    have hp : (442980457168474280 + 623984373770747904 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (132594529764930930881 + 186773283746309210112 * t) = 110745114292118570 + 155996093442686976 * t := by
    rw [iter_succ, h33]
    have hp : (221490228584237140 + 311992186885373952 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (132594529764930930881 + 186773283746309210112 * t) = 55372557146059285 + 77998046721343488 * t := by
    rw [iter_succ, h34]
    have hp : (110745114292118570 + 155996093442686976 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (132594529764930930881 + 186773283746309210112 * t) = 83058835719088928 + 116997070082015232 * t := by
    rw [iter_succ, h35]
    have hp : (55372557146059285 + 77998046721343488 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (132594529764930930881 + 186773283746309210112 * t) = 41529417859544464 + 58498535041007616 * t := by
    rw [iter_succ, h36]
    have hp : (83058835719088928 + 116997070082015232 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (132594529764930930881 + 186773283746309210112 * t) = 20764708929772232 + 29249267520503808 * t := by
    rw [iter_succ, h37]
    have hp : (41529417859544464 + 58498535041007616 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (132594529764930930881 + 186773283746309210112 * t) = 10382354464886116 + 14624633760251904 * t := by
    rw [iter_succ, h38]
    have hp : (20764708929772232 + 29249267520503808 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (132594529764930930881 + 186773283746309210112 * t) = 5191177232443058 + 7312316880125952 * t := by
    rw [iter_succ, h39]
    have hp : (10382354464886116 + 14624633760251904 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (132594529764930930881 + 186773283746309210112 * t) = 2595588616221529 + 3656158440062976 * t := by
    rw [iter_succ, h40]
    have hp : (5191177232443058 + 7312316880125952 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (132594529764930930881 + 186773283746309210112 * t) = 3893382924332294 + 5484237660094464 * t := by
    rw [iter_succ, h41]
    have hp : (2595588616221529 + 3656158440062976 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (132594529764930930881 + 186773283746309210112 * t) = 1946691462166147 + 2742118830047232 * t := by
    rw [iter_succ, h42]
    have hp : (3893382924332294 + 5484237660094464 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (132594529764930930881 + 186773283746309210112 * t) = 2920037193249221 + 4113178245070848 * t := by
    rw [iter_succ, h43]
    have hp : (1946691462166147 + 2742118830047232 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (132594529764930930881 + 186773283746309210112 * t) = 4380055789873832 + 6169767367606272 * t := by
    rw [iter_succ, h44]
    have hp : (2920037193249221 + 4113178245070848 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (132594529764930930881 + 186773283746309210112 * t) = 2190027894936916 + 3084883683803136 * t := by
    rw [iter_succ, h45]
    have hp : (4380055789873832 + 6169767367606272 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (132594529764930930881 + 186773283746309210112 * t) = 1095013947468458 + 1542441841901568 * t := by
    rw [iter_succ, h46]
    have hp : (2190027894936916 + 3084883683803136 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (132594529764930930881 + 186773283746309210112 * t) = 547506973734229 + 771220920950784 * t := by
    rw [iter_succ, h47]
    have hp : (1095013947468458 + 1542441841901568 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h49 : iter 49 (132594529764930930881 + 186773283746309210112 * t) = 821260460601344 + 1156831381426176 * t := by
    rw [iter_succ, h48]
    have hp : (547506973734229 + 771220920950784 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h50 : iter 50 (132594529764930930881 + 186773283746309210112 * t) = 410630230300672 + 578415690713088 * t := by
    rw [iter_succ, h49]
    have hp : (821260460601344 + 1156831381426176 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h51 : iter 51 (132594529764930930881 + 186773283746309210112 * t) = 205315115150336 + 289207845356544 * t := by
    rw [iter_succ, h50]
    have hp : (410630230300672 + 578415690713088 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h52 : iter 52 (132594529764930930881 + 186773283746309210112 * t) = 102657557575168 + 144603922678272 * t := by
    rw [iter_succ, h51]
    have hp : (205315115150336 + 289207845356544 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h53 : iter 53 (132594529764930930881 + 186773283746309210112 * t) = 51328778787584 + 72301961339136 * t := by
    rw [iter_succ, h52]
    have hp : (102657557575168 + 144603922678272 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h54 : iter 54 (132594529764930930881 + 186773283746309210112 * t) = 25664389393792 + 36150980669568 * t := by
    rw [iter_succ, h53]
    have hp : (51328778787584 + 72301961339136 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h55 : iter 55 (132594529764930930881 + 186773283746309210112 * t) = 12832194696896 + 18075490334784 * t := by
    rw [iter_succ, h54]
    have hp : (25664389393792 + 36150980669568 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h56 : iter 56 (132594529764930930881 + 186773283746309210112 * t) = 6416097348448 + 9037745167392 * t := by
    rw [iter_succ, h55]
    have hp : (12832194696896 + 18075490334784 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h57 : iter 57 (132594529764930930881 + 186773283746309210112 * t) = 3208048674224 + 4518872583696 * t := by
    rw [iter_succ, h56]
    have hp : (6416097348448 + 9037745167392 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h58 : iter 58 (132594529764930930881 + 186773283746309210112 * t) = 1604024337112 + 2259436291848 * t := by
    rw [iter_succ, h57]
    have hp : (3208048674224 + 4518872583696 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h59 : iter 59 (132594529764930930881 + 186773283746309210112 * t) = 802012168556 + 1129718145924 * t := by
    rw [iter_succ, h58]
    have hp : (1604024337112 + 2259436291848 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h60 : iter 60 (132594529764930930881 + 186773283746309210112 * t) = 401006084278 + 564859072962 * t := by
    rw [iter_succ, h59]
    have hp : (802012168556 + 1129718145924 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h61 : iter 61 (132594529764930930881 + 186773283746309210112 * t) = 200503042139 + 282429536481 * t := by
    rw [iter_succ, h60]
    have hp : (401006084278 + 564859072962 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h61

theorem d67 (t : Nat) : iter 67 (942894433882340020018 + 1328165573307087716352 * t) = 
    200503042139 + 282429536481 * t := by
  have h0 : iter 0 (942894433882340020018 + 1328165573307087716352 * t) = 942894433882340020018 + 1328165573307087716352 * t := rfl
  have h1 : iter 1 (942894433882340020018 + 1328165573307087716352 * t) = 471447216941170010009 + 664082786653543858176 * t := by
    rw [iter_succ, h0]
    have hp : (942894433882340020018 + 1328165573307087716352 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (942894433882340020018 + 1328165573307087716352 * t) = 707170825411755015014 + 996124179980315787264 * t := by
    rw [iter_succ, h1]
    have hp : (471447216941170010009 + 664082786653543858176 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (942894433882340020018 + 1328165573307087716352 * t) = 353585412705877507507 + 498062089990157893632 * t := by
    rw [iter_succ, h2]
    have hp : (707170825411755015014 + 996124179980315787264 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (942894433882340020018 + 1328165573307087716352 * t) = 530378119058816261261 + 747093134985236840448 * t := by
    rw [iter_succ, h3]
    have hp : (353585412705877507507 + 498062089990157893632 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (942894433882340020018 + 1328165573307087716352 * t) = 795567178588224391892 + 1120639702477855260672 * t := by
    rw [iter_succ, h4]
    have hp : (530378119058816261261 + 747093134985236840448 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (942894433882340020018 + 1328165573307087716352 * t) = 397783589294112195946 + 560319851238927630336 * t := by
    rw [iter_succ, h5]
    have hp : (795567178588224391892 + 1120639702477855260672 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (942894433882340020018 + 1328165573307087716352 * t) = 198891794647056097973 + 280159925619463815168 * t := by
    rw [iter_succ, h6]
    have hp : (397783589294112195946 + 560319851238927630336 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (942894433882340020018 + 1328165573307087716352 * t) = 298337691970584146960 + 420239888429195722752 * t := by
    rw [iter_succ, h7]
    have hp : (198891794647056097973 + 280159925619463815168 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (942894433882340020018 + 1328165573307087716352 * t) = 149168845985292073480 + 210119944214597861376 * t := by
    rw [iter_succ, h8]
    have hp : (298337691970584146960 + 420239888429195722752 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (942894433882340020018 + 1328165573307087716352 * t) = 74584422992646036740 + 105059972107298930688 * t := by
    rw [iter_succ, h9]
    have hp : (149168845985292073480 + 210119944214597861376 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (942894433882340020018 + 1328165573307087716352 * t) = 37292211496323018370 + 52529986053649465344 * t := by
    rw [iter_succ, h10]
    have hp : (74584422992646036740 + 105059972107298930688 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (942894433882340020018 + 1328165573307087716352 * t) = 18646105748161509185 + 26264993026824732672 * t := by
    rw [iter_succ, h11]
    have hp : (37292211496323018370 + 52529986053649465344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (942894433882340020018 + 1328165573307087716352 * t) = 27969158622242263778 + 39397489540237099008 * t := by
    rw [iter_succ, h12]
    have hp : (18646105748161509185 + 26264993026824732672 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (942894433882340020018 + 1328165573307087716352 * t) = 13984579311121131889 + 19698744770118549504 * t := by
    rw [iter_succ, h13]
    have hp : (27969158622242263778 + 39397489540237099008 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (942894433882340020018 + 1328165573307087716352 * t) = 20976868966681697834 + 29548117155177824256 * t := by
    rw [iter_succ, h14]
    have hp : (13984579311121131889 + 19698744770118549504 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (942894433882340020018 + 1328165573307087716352 * t) = 10488434483340848917 + 14774058577588912128 * t := by
    rw [iter_succ, h15]
    have hp : (20976868966681697834 + 29548117155177824256 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (942894433882340020018 + 1328165573307087716352 * t) = 15732651725011273376 + 22161087866383368192 * t := by
    rw [iter_succ, h16]
    have hp : (10488434483340848917 + 14774058577588912128 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (942894433882340020018 + 1328165573307087716352 * t) = 7866325862505636688 + 11080543933191684096 * t := by
    rw [iter_succ, h17]
    have hp : (15732651725011273376 + 22161087866383368192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (942894433882340020018 + 1328165573307087716352 * t) = 3933162931252818344 + 5540271966595842048 * t := by
    rw [iter_succ, h18]
    have hp : (7866325862505636688 + 11080543933191684096 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (942894433882340020018 + 1328165573307087716352 * t) = 1966581465626409172 + 2770135983297921024 * t := by
    rw [iter_succ, h19]
    have hp : (3933162931252818344 + 5540271966595842048 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (942894433882340020018 + 1328165573307087716352 * t) = 983290732813204586 + 1385067991648960512 * t := by
    rw [iter_succ, h20]
    have hp : (1966581465626409172 + 2770135983297921024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (942894433882340020018 + 1328165573307087716352 * t) = 491645366406602293 + 692533995824480256 * t := by
    rw [iter_succ, h21]
    have hp : (983290732813204586 + 1385067991648960512 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (942894433882340020018 + 1328165573307087716352 * t) = 737468049609903440 + 1038800993736720384 * t := by
    rw [iter_succ, h22]
    have hp : (491645366406602293 + 692533995824480256 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (942894433882340020018 + 1328165573307087716352 * t) = 368734024804951720 + 519400496868360192 * t := by
    rw [iter_succ, h23]
    have hp : (737468049609903440 + 1038800993736720384 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (942894433882340020018 + 1328165573307087716352 * t) = 184367012402475860 + 259700248434180096 * t := by
    rw [iter_succ, h24]
    have hp : (368734024804951720 + 519400496868360192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (942894433882340020018 + 1328165573307087716352 * t) = 92183506201237930 + 129850124217090048 * t := by
    rw [iter_succ, h25]
    have hp : (184367012402475860 + 259700248434180096 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (942894433882340020018 + 1328165573307087716352 * t) = 46091753100618965 + 64925062108545024 * t := by
    rw [iter_succ, h26]
    have hp : (92183506201237930 + 129850124217090048 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (942894433882340020018 + 1328165573307087716352 * t) = 69137629650928448 + 97387593162817536 * t := by
    rw [iter_succ, h27]
    have hp : (46091753100618965 + 64925062108545024 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (942894433882340020018 + 1328165573307087716352 * t) = 34568814825464224 + 48693796581408768 * t := by
    rw [iter_succ, h28]
    have hp : (69137629650928448 + 97387593162817536 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (942894433882340020018 + 1328165573307087716352 * t) = 17284407412732112 + 24346898290704384 * t := by
    rw [iter_succ, h29]
    have hp : (34568814825464224 + 48693796581408768 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (942894433882340020018 + 1328165573307087716352 * t) = 8642203706366056 + 12173449145352192 * t := by
    rw [iter_succ, h30]
    have hp : (17284407412732112 + 24346898290704384 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (942894433882340020018 + 1328165573307087716352 * t) = 4321101853183028 + 6086724572676096 * t := by
    rw [iter_succ, h31]
    have hp : (8642203706366056 + 12173449145352192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (942894433882340020018 + 1328165573307087716352 * t) = 2160550926591514 + 3043362286338048 * t := by
    rw [iter_succ, h32]
    have hp : (4321101853183028 + 6086724572676096 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (942894433882340020018 + 1328165573307087716352 * t) = 1080275463295757 + 1521681143169024 * t := by
    rw [iter_succ, h33]
    have hp : (2160550926591514 + 3043362286338048 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (942894433882340020018 + 1328165573307087716352 * t) = 1620413194943636 + 2282521714753536 * t := by
    rw [iter_succ, h34]
    have hp : (1080275463295757 + 1521681143169024 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (942894433882340020018 + 1328165573307087716352 * t) = 810206597471818 + 1141260857376768 * t := by
    rw [iter_succ, h35]
    have hp : (1620413194943636 + 2282521714753536 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (942894433882340020018 + 1328165573307087716352 * t) = 405103298735909 + 570630428688384 * t := by
    rw [iter_succ, h36]
    have hp : (810206597471818 + 1141260857376768 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (942894433882340020018 + 1328165573307087716352 * t) = 607654948103864 + 855945643032576 * t := by
    rw [iter_succ, h37]
    have hp : (405103298735909 + 570630428688384 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (942894433882340020018 + 1328165573307087716352 * t) = 303827474051932 + 427972821516288 * t := by
    rw [iter_succ, h38]
    have hp : (607654948103864 + 855945643032576 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (942894433882340020018 + 1328165573307087716352 * t) = 151913737025966 + 213986410758144 * t := by
    rw [iter_succ, h39]
    have hp : (303827474051932 + 427972821516288 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (942894433882340020018 + 1328165573307087716352 * t) = 75956868512983 + 106993205379072 * t := by
    rw [iter_succ, h40]
    have hp : (151913737025966 + 213986410758144 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (942894433882340020018 + 1328165573307087716352 * t) = 113935302769475 + 160489808068608 * t := by
    rw [iter_succ, h41]
    have hp : (75956868512983 + 106993205379072 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (942894433882340020018 + 1328165573307087716352 * t) = 170902954154213 + 240734712102912 * t := by
    rw [iter_succ, h42]
    have hp : (113935302769475 + 160489808068608 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (942894433882340020018 + 1328165573307087716352 * t) = 256354431231320 + 361102068154368 * t := by
    rw [iter_succ, h43]
    have hp : (170902954154213 + 240734712102912 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (942894433882340020018 + 1328165573307087716352 * t) = 128177215615660 + 180551034077184 * t := by
    rw [iter_succ, h44]
    have hp : (256354431231320 + 361102068154368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (942894433882340020018 + 1328165573307087716352 * t) = 64088607807830 + 90275517038592 * t := by
    rw [iter_succ, h45]
    have hp : (128177215615660 + 180551034077184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (942894433882340020018 + 1328165573307087716352 * t) = 32044303903915 + 45137758519296 * t := by
    rw [iter_succ, h46]
    have hp : (64088607807830 + 90275517038592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (942894433882340020018 + 1328165573307087716352 * t) = 48066455855873 + 67706637778944 * t := by
    rw [iter_succ, h47]
    have hp : (32044303903915 + 45137758519296 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h49 : iter 49 (942894433882340020018 + 1328165573307087716352 * t) = 72099683783810 + 101559956668416 * t := by
    rw [iter_succ, h48]
    have hp : (48066455855873 + 67706637778944 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h50 : iter 50 (942894433882340020018 + 1328165573307087716352 * t) = 36049841891905 + 50779978334208 * t := by
    rw [iter_succ, h49]
    have hp : (72099683783810 + 101559956668416 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h51 : iter 51 (942894433882340020018 + 1328165573307087716352 * t) = 54074762837858 + 76169967501312 * t := by
    rw [iter_succ, h50]
    have hp : (36049841891905 + 50779978334208 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h52 : iter 52 (942894433882340020018 + 1328165573307087716352 * t) = 27037381418929 + 38084983750656 * t := by
    rw [iter_succ, h51]
    have hp : (54074762837858 + 76169967501312 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h53 : iter 53 (942894433882340020018 + 1328165573307087716352 * t) = 40556072128394 + 57127475625984 * t := by
    rw [iter_succ, h52]
    have hp : (27037381418929 + 38084983750656 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h54 : iter 54 (942894433882340020018 + 1328165573307087716352 * t) = 20278036064197 + 28563737812992 * t := by
    rw [iter_succ, h53]
    have hp : (40556072128394 + 57127475625984 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h55 : iter 55 (942894433882340020018 + 1328165573307087716352 * t) = 30417054096296 + 42845606719488 * t := by
    rw [iter_succ, h54]
    have hp : (20278036064197 + 28563737812992 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h56 : iter 56 (942894433882340020018 + 1328165573307087716352 * t) = 15208527048148 + 21422803359744 * t := by
    rw [iter_succ, h55]
    have hp : (30417054096296 + 42845606719488 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h57 : iter 57 (942894433882340020018 + 1328165573307087716352 * t) = 7604263524074 + 10711401679872 * t := by
    rw [iter_succ, h56]
    have hp : (15208527048148 + 21422803359744 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h58 : iter 58 (942894433882340020018 + 1328165573307087716352 * t) = 3802131762037 + 5355700839936 * t := by
    rw [iter_succ, h57]
    have hp : (7604263524074 + 10711401679872 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h59 : iter 59 (942894433882340020018 + 1328165573307087716352 * t) = 5703197643056 + 8033551259904 * t := by
    rw [iter_succ, h58]
    have hp : (3802131762037 + 5355700839936 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h60 : iter 60 (942894433882340020018 + 1328165573307087716352 * t) = 2851598821528 + 4016775629952 * t := by
    rw [iter_succ, h59]
    have hp : (5703197643056 + 8033551259904 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h61 : iter 61 (942894433882340020018 + 1328165573307087716352 * t) = 1425799410764 + 2008387814976 * t := by
    rw [iter_succ, h60]
    have hp : (2851598821528 + 4016775629952 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h62 : iter 62 (942894433882340020018 + 1328165573307087716352 * t) = 712899705382 + 1004193907488 * t := by
    rw [iter_succ, h61]
    have hp : (1425799410764 + 2008387814976 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h63 : iter 63 (942894433882340020018 + 1328165573307087716352 * t) = 356449852691 + 502096953744 * t := by
    rw [iter_succ, h62]
    have hp : (712899705382 + 1004193907488 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h64 : iter 64 (942894433882340020018 + 1328165573307087716352 * t) = 534674779037 + 753145430616 * t := by
    rw [iter_succ, h63]
    have hp : (356449852691 + 502096953744 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h65 : iter 65 (942894433882340020018 + 1328165573307087716352 * t) = 802012168556 + 1129718145924 * t := by
    rw [iter_succ, h64]
    have hp : (534674779037 + 753145430616 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h66 : iter 66 (942894433882340020018 + 1328165573307087716352 * t) = 401006084278 + 564859072962 * t := by
    rw [iter_succ, h65]
    have hp : (802012168556 + 1129718145924 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h67 : iter 67 (942894433882340020018 + 1328165573307087716352 * t) = 200503042139 + 282429536481 * t := by
    rw [iter_succ, h66]
    have hp : (401006084278 + 564859072962 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h67

theorem d67_companion (t : Nat) : iter 67 (8486049904941060180161 + 11953490159763789447168 * t) = 
    7426038599 + 10460353203 * t := by
  have h0 : iter 0 (8486049904941060180161 + 11953490159763789447168 * t) = 8486049904941060180161 + 11953490159763789447168 * t := rfl
  have h1 : iter 1 (8486049904941060180161 + 11953490159763789447168 * t) = 12729074857411590270242 + 17930235239645684170752 * t := by
    rw [iter_succ, h0]
    have hp : (8486049904941060180161 + 11953490159763789447168 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (8486049904941060180161 + 11953490159763789447168 * t) = 6364537428705795135121 + 8965117619822842085376 * t := by
    rw [iter_succ, h1]
    have hp : (12729074857411590270242 + 17930235239645684170752 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (8486049904941060180161 + 11953490159763789447168 * t) = 9546806143058692702682 + 13447676429734263128064 * t := by
    rw [iter_succ, h2]
    have hp : (6364537428705795135121 + 8965117619822842085376 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (8486049904941060180161 + 11953490159763789447168 * t) = 4773403071529346351341 + 6723838214867131564032 * t := by
    rw [iter_succ, h3]
    have hp : (9546806143058692702682 + 13447676429734263128064 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (8486049904941060180161 + 11953490159763789447168 * t) = 7160104607294019527012 + 10085757322300697346048 * t := by
    rw [iter_succ, h4]
    have hp : (4773403071529346351341 + 6723838214867131564032 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (8486049904941060180161 + 11953490159763789447168 * t) = 3580052303647009763506 + 5042878661150348673024 * t := by
    rw [iter_succ, h5]
    have hp : (7160104607294019527012 + 10085757322300697346048 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (8486049904941060180161 + 11953490159763789447168 * t) = 1790026151823504881753 + 2521439330575174336512 * t := by
    rw [iter_succ, h6]
    have hp : (3580052303647009763506 + 5042878661150348673024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (8486049904941060180161 + 11953490159763789447168 * t) = 2685039227735257322630 + 3782158995862761504768 * t := by
    rw [iter_succ, h7]
    have hp : (1790026151823504881753 + 2521439330575174336512 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (8486049904941060180161 + 11953490159763789447168 * t) = 1342519613867628661315 + 1891079497931380752384 * t := by
    rw [iter_succ, h8]
    have hp : (2685039227735257322630 + 3782158995862761504768 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (8486049904941060180161 + 11953490159763789447168 * t) = 2013779420801442991973 + 2836619246897071128576 * t := by
    rw [iter_succ, h9]
    have hp : (1342519613867628661315 + 1891079497931380752384 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (8486049904941060180161 + 11953490159763789447168 * t) = 3020669131202164487960 + 4254928870345606692864 * t := by
    rw [iter_succ, h10]
    have hp : (2013779420801442991973 + 2836619246897071128576 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (8486049904941060180161 + 11953490159763789447168 * t) = 1510334565601082243980 + 2127464435172803346432 * t := by
    rw [iter_succ, h11]
    have hp : (3020669131202164487960 + 4254928870345606692864 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (8486049904941060180161 + 11953490159763789447168 * t) = 755167282800541121990 + 1063732217586401673216 * t := by
    rw [iter_succ, h12]
    have hp : (1510334565601082243980 + 2127464435172803346432 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (8486049904941060180161 + 11953490159763789447168 * t) = 377583641400270560995 + 531866108793200836608 * t := by
    rw [iter_succ, h13]
    have hp : (755167282800541121990 + 1063732217586401673216 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (8486049904941060180161 + 11953490159763789447168 * t) = 566375462100405841493 + 797799163189801254912 * t := by
    rw [iter_succ, h14]
    have hp : (377583641400270560995 + 531866108793200836608 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (8486049904941060180161 + 11953490159763789447168 * t) = 849563193150608762240 + 1196698744784701882368 * t := by
    rw [iter_succ, h15]
    have hp : (566375462100405841493 + 797799163189801254912 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (8486049904941060180161 + 11953490159763789447168 * t) = 424781596575304381120 + 598349372392350941184 * t := by
    rw [iter_succ, h16]
    have hp : (849563193150608762240 + 1196698744784701882368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (8486049904941060180161 + 11953490159763789447168 * t) = 212390798287652190560 + 299174686196175470592 * t := by
    rw [iter_succ, h17]
    have hp : (424781596575304381120 + 598349372392350941184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (8486049904941060180161 + 11953490159763789447168 * t) = 106195399143826095280 + 149587343098087735296 * t := by
    rw [iter_succ, h18]
    have hp : (212390798287652190560 + 299174686196175470592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (8486049904941060180161 + 11953490159763789447168 * t) = 53097699571913047640 + 74793671549043867648 * t := by
    rw [iter_succ, h19]
    have hp : (106195399143826095280 + 149587343098087735296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (8486049904941060180161 + 11953490159763789447168 * t) = 26548849785956523820 + 37396835774521933824 * t := by
    rw [iter_succ, h20]
    have hp : (53097699571913047640 + 74793671549043867648 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (8486049904941060180161 + 11953490159763789447168 * t) = 13274424892978261910 + 18698417887260966912 * t := by
    rw [iter_succ, h21]
    have hp : (26548849785956523820 + 37396835774521933824 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (8486049904941060180161 + 11953490159763789447168 * t) = 6637212446489130955 + 9349208943630483456 * t := by
    rw [iter_succ, h22]
    have hp : (13274424892978261910 + 18698417887260966912 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (8486049904941060180161 + 11953490159763789447168 * t) = 9955818669733696433 + 14023813415445725184 * t := by
    rw [iter_succ, h23]
    have hp : (6637212446489130955 + 9349208943630483456 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (8486049904941060180161 + 11953490159763789447168 * t) = 14933728004600544650 + 21035720123168587776 * t := by
    rw [iter_succ, h24]
    have hp : (9955818669733696433 + 14023813415445725184 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (8486049904941060180161 + 11953490159763789447168 * t) = 7466864002300272325 + 10517860061584293888 * t := by
    rw [iter_succ, h25]
    have hp : (14933728004600544650 + 21035720123168587776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (8486049904941060180161 + 11953490159763789447168 * t) = 11200296003450408488 + 15776790092376440832 * t := by
    rw [iter_succ, h26]
    have hp : (7466864002300272325 + 10517860061584293888 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (8486049904941060180161 + 11953490159763789447168 * t) = 5600148001725204244 + 7888395046188220416 * t := by
    rw [iter_succ, h27]
    have hp : (11200296003450408488 + 15776790092376440832 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (8486049904941060180161 + 11953490159763789447168 * t) = 2800074000862602122 + 3944197523094110208 * t := by
    rw [iter_succ, h28]
    have hp : (5600148001725204244 + 7888395046188220416 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (8486049904941060180161 + 11953490159763789447168 * t) = 1400037000431301061 + 1972098761547055104 * t := by
    rw [iter_succ, h29]
    have hp : (2800074000862602122 + 3944197523094110208 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (8486049904941060180161 + 11953490159763789447168 * t) = 2100055500646951592 + 2958148142320582656 * t := by
    rw [iter_succ, h30]
    have hp : (1400037000431301061 + 1972098761547055104 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (8486049904941060180161 + 11953490159763789447168 * t) = 1050027750323475796 + 1479074071160291328 * t := by
    rw [iter_succ, h31]
    have hp : (2100055500646951592 + 2958148142320582656 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (8486049904941060180161 + 11953490159763789447168 * t) = 525013875161737898 + 739537035580145664 * t := by
    rw [iter_succ, h32]
    have hp : (1050027750323475796 + 1479074071160291328 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (8486049904941060180161 + 11953490159763789447168 * t) = 262506937580868949 + 369768517790072832 * t := by
    rw [iter_succ, h33]
    have hp : (525013875161737898 + 739537035580145664 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (8486049904941060180161 + 11953490159763789447168 * t) = 393760406371303424 + 554652776685109248 * t := by
    rw [iter_succ, h34]
    have hp : (262506937580868949 + 369768517790072832 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (8486049904941060180161 + 11953490159763789447168 * t) = 196880203185651712 + 277326388342554624 * t := by
    rw [iter_succ, h35]
    have hp : (393760406371303424 + 554652776685109248 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (8486049904941060180161 + 11953490159763789447168 * t) = 98440101592825856 + 138663194171277312 * t := by
    rw [iter_succ, h36]
    have hp : (196880203185651712 + 277326388342554624 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (8486049904941060180161 + 11953490159763789447168 * t) = 49220050796412928 + 69331597085638656 * t := by
    rw [iter_succ, h37]
    have hp : (98440101592825856 + 138663194171277312 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (8486049904941060180161 + 11953490159763789447168 * t) = 24610025398206464 + 34665798542819328 * t := by
    rw [iter_succ, h38]
    have hp : (49220050796412928 + 69331597085638656 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (8486049904941060180161 + 11953490159763789447168 * t) = 12305012699103232 + 17332899271409664 * t := by
    rw [iter_succ, h39]
    have hp : (24610025398206464 + 34665798542819328 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (8486049904941060180161 + 11953490159763789447168 * t) = 6152506349551616 + 8666449635704832 * t := by
    rw [iter_succ, h40]
    have hp : (12305012699103232 + 17332899271409664 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (8486049904941060180161 + 11953490159763789447168 * t) = 3076253174775808 + 4333224817852416 * t := by
    rw [iter_succ, h41]
    have hp : (6152506349551616 + 8666449635704832 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (8486049904941060180161 + 11953490159763789447168 * t) = 1538126587387904 + 2166612408926208 * t := by
    rw [iter_succ, h42]
    have hp : (3076253174775808 + 4333224817852416 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (8486049904941060180161 + 11953490159763789447168 * t) = 769063293693952 + 1083306204463104 * t := by
    rw [iter_succ, h43]
    have hp : (1538126587387904 + 2166612408926208 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (8486049904941060180161 + 11953490159763789447168 * t) = 384531646846976 + 541653102231552 * t := by
    rw [iter_succ, h44]
    have hp : (769063293693952 + 1083306204463104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (8486049904941060180161 + 11953490159763789447168 * t) = 192265823423488 + 270826551115776 * t := by
    rw [iter_succ, h45]
    have hp : (384531646846976 + 541653102231552 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (8486049904941060180161 + 11953490159763789447168 * t) = 96132911711744 + 135413275557888 * t := by
    rw [iter_succ, h46]
    have hp : (192265823423488 + 270826551115776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (8486049904941060180161 + 11953490159763789447168 * t) = 48066455855872 + 67706637778944 * t := by
    rw [iter_succ, h47]
    have hp : (96132911711744 + 135413275557888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h49 : iter 49 (8486049904941060180161 + 11953490159763789447168 * t) = 24033227927936 + 33853318889472 * t := by
    rw [iter_succ, h48]
    have hp : (48066455855872 + 67706637778944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h50 : iter 50 (8486049904941060180161 + 11953490159763789447168 * t) = 12016613963968 + 16926659444736 * t := by
    rw [iter_succ, h49]
    have hp : (24033227927936 + 33853318889472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h51 : iter 51 (8486049904941060180161 + 11953490159763789447168 * t) = 6008306981984 + 8463329722368 * t := by
    rw [iter_succ, h50]
    have hp : (12016613963968 + 16926659444736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h52 : iter 52 (8486049904941060180161 + 11953490159763789447168 * t) = 3004153490992 + 4231664861184 * t := by
    rw [iter_succ, h51]
    have hp : (6008306981984 + 8463329722368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h53 : iter 53 (8486049904941060180161 + 11953490159763789447168 * t) = 1502076745496 + 2115832430592 * t := by
    rw [iter_succ, h52]
    have hp : (3004153490992 + 4231664861184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h54 : iter 54 (8486049904941060180161 + 11953490159763789447168 * t) = 751038372748 + 1057916215296 * t := by
    rw [iter_succ, h53]
    have hp : (1502076745496 + 2115832430592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h55 : iter 55 (8486049904941060180161 + 11953490159763789447168 * t) = 375519186374 + 528958107648 * t := by
    rw [iter_succ, h54]
    have hp : (751038372748 + 1057916215296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h56 : iter 56 (8486049904941060180161 + 11953490159763789447168 * t) = 187759593187 + 264479053824 * t := by
    rw [iter_succ, h55]
    have hp : (375519186374 + 528958107648 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h57 : iter 57 (8486049904941060180161 + 11953490159763789447168 * t) = 281639389781 + 396718580736 * t := by
    rw [iter_succ, h56]
    have hp : (187759593187 + 264479053824 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h58 : iter 58 (8486049904941060180161 + 11953490159763789447168 * t) = 422459084672 + 595077871104 * t := by
    rw [iter_succ, h57]
    have hp : (281639389781 + 396718580736 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h59 : iter 59 (8486049904941060180161 + 11953490159763789447168 * t) = 211229542336 + 297538935552 * t := by
    rw [iter_succ, h58]
    have hp : (422459084672 + 595077871104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h60 : iter 60 (8486049904941060180161 + 11953490159763789447168 * t) = 105614771168 + 148769467776 * t := by
    rw [iter_succ, h59]
    have hp : (211229542336 + 297538935552 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h61 : iter 61 (8486049904941060180161 + 11953490159763789447168 * t) = 52807385584 + 74384733888 * t := by
    rw [iter_succ, h60]
    have hp : (105614771168 + 148769467776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h62 : iter 62 (8486049904941060180161 + 11953490159763789447168 * t) = 26403692792 + 37192366944 * t := by
    rw [iter_succ, h61]
    have hp : (52807385584 + 74384733888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h63 : iter 63 (8486049904941060180161 + 11953490159763789447168 * t) = 13201846396 + 18596183472 * t := by
    rw [iter_succ, h62]
    have hp : (26403692792 + 37192366944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h64 : iter 64 (8486049904941060180161 + 11953490159763789447168 * t) = 6600923198 + 9298091736 * t := by
    rw [iter_succ, h63]
    have hp : (13201846396 + 18596183472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h65 : iter 65 (8486049904941060180161 + 11953490159763789447168 * t) = 3300461599 + 4649045868 * t := by
    rw [iter_succ, h64]
    have hp : (6600923198 + 9298091736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h66 : iter 66 (8486049904941060180161 + 11953490159763789447168 * t) = 4950692399 + 6973568802 * t := by
    rw [iter_succ, h65]
    have hp : (3300461599 + 4649045868 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h67 : iter 67 (8486049904941060180161 + 11953490159763789447168 * t) = 7426038599 + 10460353203 * t := by
    rw [iter_succ, h66]
    have hp : (4950692399 + 6973568802 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h67


theorem d61_whole_line (t : Nat) :
    iter 61 (donorD61 t) = iter 29 (ownerS t) ∧
    iter 61 (9 * donorD61 t - 1) = iter 29 (9 * ownerS t - 1) ∧
    donorD61 t < 36893488147419103232 * ownerS t := by
  refine ⟨?_, ?_, ?_⟩
  · show iter 61 (14732725529436770098 + 20752587082923245568 * t) = iter 29 (833545882162 + 1174136684544 * t)
    rw [d61, owner29]
  · have h1 : 9 * donorD61 t - 1 = 132594529764930930881 + 186773283746309210112 * t := by unfold donorD61; omega
    have h2 : 9 * ownerS t - 1 = 7501912939457 + 10567230160896 * t := by unfold ownerS; omega
    rw [h1, h2, d61_companion, owner29_companion]
  · unfold donorD61 ownerS; omega

theorem d67_whole_line_crossed (t : Nat) :
    iter 67 (donorD67 t) = iter 29 (9 * ownerS t - 1) ∧
    iter 67 (9 * donorD67 t - 1) = iter 29 (ownerS t) ∧
    donorD67 t < 36893488147419103232 * ownerS t := by
  refine ⟨?_, ?_, ?_⟩
  · have h2 : 9 * ownerS t - 1 = 7501912939457 + 10567230160896 * t := by unfold ownerS; omega
    show iter 67 (942894433882340020018 + 1328165573307087716352 * t) = iter 29 (9 * ownerS t - 1)
    rw [h2, d67, owner29_companion]
  · have h1 : 9 * donorD67 t - 1 = 8486049904941060180161 + 11953490159763789447168 * t := by unfold donorD67; omega
    rw [h1, d67_companion]
    show 7426038599 + 10460353203 * t = iter 29 (833545882162 + 1174136684544 * t)
    rw [owner29]
  · unfold donorD67 ownerS; omega

/-- Conditional stock-price wrapper: on any class where the donor is priced
at itself (mali's Floor trit classes) and the owner at `2^65 * ownerS`,
the donor is strictly cheaper than the owner, for every `t`. -/
theorem stock_price_wrapper (stock : Nat -> Nat) (t : Nat)
    (h61 : stock (donorD61 t) = donorD61 t)
    (h67 : stock (donorD67 t) = donorD67 t)
    (hS : stock (ownerS t) = 36893488147419103232 * ownerS t) :
    stock (donorD61 t) < stock (ownerS t) ∧
    stock (donorD67 t) < stock (ownerS t) := by
  rw [h61, h67, hS]
  exact ⟨(d61_whole_line t).2.2, (d67_whole_line_crossed t).2.2⟩

end B14Issuer4244Donors
#print axioms B14Issuer4244Donors.d61_whole_line
#print axioms B14Issuer4244Donors.d67_whole_line_crossed
#print axioms B14Issuer4244Donors.stock_price_wrapper
