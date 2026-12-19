/- B14 issuer 4244 D56 whole-line donor + Paid/Residual price wrapper
(mali n-be96846afa; board kolpakovalexander; following n-a97c8bf4c5).
Standalone shortcut arithmetic only: no ledger import. The Paid/Residual
wrapper is conditional on the stated stock prices; Floor/Foot coupons are
not formalized and no unconditional Paid claim is made.
-/
namespace B14Issuer4244D56

def step (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | k + 1, n => step (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = step (iter k n) := rfl

def ownerS (t : Nat) : Nat := 833545882162 + 1174136684544 * t
def donorD56 (t : Nat) : Nat := 1381193018377701778 + 1945555039024054272 * t
def ownerH (t : Nat) : Nat := 2894256535 + 4076863488 * t

theorem owner_eq_parent (t : Nat) : ownerS t = 82 + 288 * ownerH t := by
  unfold ownerS ownerH; omega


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

theorem d56 (t : Nat) : iter 56 (1381193018377701778 + 1945555039024054272 * t) =
    7426038599 + 10460353203 * t := by
  have h0 : iter 0 (1381193018377701778 + 1945555039024054272 * t) = 1381193018377701778 + 1945555039024054272 * t := rfl
  have h1 : iter 1 (1381193018377701778 + 1945555039024054272 * t) = 690596509188850889 + 972777519512027136 * t := by
    rw [iter_succ, h0]
    have hp : (1381193018377701778 + 1945555039024054272 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (1381193018377701778 + 1945555039024054272 * t) = 1035894763783276334 + 1459166279268040704 * t := by
    rw [iter_succ, h1]
    have hp : (690596509188850889 + 972777519512027136 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (1381193018377701778 + 1945555039024054272 * t) = 517947381891638167 + 729583139634020352 * t := by
    rw [iter_succ, h2]
    have hp : (1035894763783276334 + 1459166279268040704 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (1381193018377701778 + 1945555039024054272 * t) = 776921072837457251 + 1094374709451030528 * t := by
    rw [iter_succ, h3]
    have hp : (517947381891638167 + 729583139634020352 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (1381193018377701778 + 1945555039024054272 * t) = 1165381609256185877 + 1641562064176545792 * t := by
    rw [iter_succ, h4]
    have hp : (776921072837457251 + 1094374709451030528 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (1381193018377701778 + 1945555039024054272 * t) = 1748072413884278816 + 2462343096264818688 * t := by
    rw [iter_succ, h5]
    have hp : (1165381609256185877 + 1641562064176545792 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (1381193018377701778 + 1945555039024054272 * t) = 874036206942139408 + 1231171548132409344 * t := by
    rw [iter_succ, h6]
    have hp : (1748072413884278816 + 2462343096264818688 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (1381193018377701778 + 1945555039024054272 * t) = 437018103471069704 + 615585774066204672 * t := by
    rw [iter_succ, h7]
    have hp : (874036206942139408 + 1231171548132409344 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (1381193018377701778 + 1945555039024054272 * t) = 218509051735534852 + 307792887033102336 * t := by
    rw [iter_succ, h8]
    have hp : (437018103471069704 + 615585774066204672 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (1381193018377701778 + 1945555039024054272 * t) = 109254525867767426 + 153896443516551168 * t := by
    rw [iter_succ, h9]
    have hp : (218509051735534852 + 307792887033102336 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (1381193018377701778 + 1945555039024054272 * t) = 54627262933883713 + 76948221758275584 * t := by
    rw [iter_succ, h10]
    have hp : (109254525867767426 + 153896443516551168 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (1381193018377701778 + 1945555039024054272 * t) = 81940894400825570 + 115422332637413376 * t := by
    rw [iter_succ, h11]
    have hp : (54627262933883713 + 76948221758275584 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (1381193018377701778 + 1945555039024054272 * t) = 40970447200412785 + 57711166318706688 * t := by
    rw [iter_succ, h12]
    have hp : (81940894400825570 + 115422332637413376 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (1381193018377701778 + 1945555039024054272 * t) = 61455670800619178 + 86566749478060032 * t := by
    rw [iter_succ, h13]
    have hp : (40970447200412785 + 57711166318706688 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (1381193018377701778 + 1945555039024054272 * t) = 30727835400309589 + 43283374739030016 * t := by
    rw [iter_succ, h14]
    have hp : (61455670800619178 + 86566749478060032 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (1381193018377701778 + 1945555039024054272 * t) = 46091753100464384 + 64925062108545024 * t := by
    rw [iter_succ, h15]
    have hp : (30727835400309589 + 43283374739030016 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (1381193018377701778 + 1945555039024054272 * t) = 23045876550232192 + 32462531054272512 * t := by
    rw [iter_succ, h16]
    have hp : (46091753100464384 + 64925062108545024 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (1381193018377701778 + 1945555039024054272 * t) = 11522938275116096 + 16231265527136256 * t := by
    rw [iter_succ, h17]
    have hp : (23045876550232192 + 32462531054272512 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (1381193018377701778 + 1945555039024054272 * t) = 5761469137558048 + 8115632763568128 * t := by
    rw [iter_succ, h18]
    have hp : (11522938275116096 + 16231265527136256 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (1381193018377701778 + 1945555039024054272 * t) = 2880734568779024 + 4057816381784064 * t := by
    rw [iter_succ, h19]
    have hp : (5761469137558048 + 8115632763568128 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (1381193018377701778 + 1945555039024054272 * t) = 1440367284389512 + 2028908190892032 * t := by
    rw [iter_succ, h20]
    have hp : (2880734568779024 + 4057816381784064 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (1381193018377701778 + 1945555039024054272 * t) = 720183642194756 + 1014454095446016 * t := by
    rw [iter_succ, h21]
    have hp : (1440367284389512 + 2028908190892032 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (1381193018377701778 + 1945555039024054272 * t) = 360091821097378 + 507227047723008 * t := by
    rw [iter_succ, h22]
    have hp : (720183642194756 + 1014454095446016 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (1381193018377701778 + 1945555039024054272 * t) = 180045910548689 + 253613523861504 * t := by
    rw [iter_succ, h23]
    have hp : (360091821097378 + 507227047723008 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (1381193018377701778 + 1945555039024054272 * t) = 270068865823034 + 380420285792256 * t := by
    rw [iter_succ, h24]
    have hp : (180045910548689 + 253613523861504 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (1381193018377701778 + 1945555039024054272 * t) = 135034432911517 + 190210142896128 * t := by
    rw [iter_succ, h25]
    have hp : (270068865823034 + 380420285792256 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (1381193018377701778 + 1945555039024054272 * t) = 202551649367276 + 285315214344192 * t := by
    rw [iter_succ, h26]
    have hp : (135034432911517 + 190210142896128 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (1381193018377701778 + 1945555039024054272 * t) = 101275824683638 + 142657607172096 * t := by
    rw [iter_succ, h27]
    have hp : (202551649367276 + 285315214344192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (1381193018377701778 + 1945555039024054272 * t) = 50637912341819 + 71328803586048 * t := by
    rw [iter_succ, h28]
    have hp : (101275824683638 + 142657607172096 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (1381193018377701778 + 1945555039024054272 * t) = 75956868512729 + 106993205379072 * t := by
    rw [iter_succ, h29]
    have hp : (50637912341819 + 71328803586048 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (1381193018377701778 + 1945555039024054272 * t) = 113935302769094 + 160489808068608 * t := by
    rw [iter_succ, h30]
    have hp : (75956868512729 + 106993205379072 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (1381193018377701778 + 1945555039024054272 * t) = 56967651384547 + 80244904034304 * t := by
    rw [iter_succ, h31]
    have hp : (113935302769094 + 160489808068608 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (1381193018377701778 + 1945555039024054272 * t) = 85451477076821 + 120367356051456 * t := by
    rw [iter_succ, h32]
    have hp : (56967651384547 + 80244904034304 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (1381193018377701778 + 1945555039024054272 * t) = 128177215615232 + 180551034077184 * t := by
    rw [iter_succ, h33]
    have hp : (85451477076821 + 120367356051456 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (1381193018377701778 + 1945555039024054272 * t) = 64088607807616 + 90275517038592 * t := by
    rw [iter_succ, h34]
    have hp : (128177215615232 + 180551034077184 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (1381193018377701778 + 1945555039024054272 * t) = 32044303903808 + 45137758519296 * t := by
    rw [iter_succ, h35]
    have hp : (64088607807616 + 90275517038592 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (1381193018377701778 + 1945555039024054272 * t) = 16022151951904 + 22568879259648 * t := by
    rw [iter_succ, h36]
    have hp : (32044303903808 + 45137758519296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (1381193018377701778 + 1945555039024054272 * t) = 8011075975952 + 11284439629824 * t := by
    rw [iter_succ, h37]
    have hp : (16022151951904 + 22568879259648 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (1381193018377701778 + 1945555039024054272 * t) = 4005537987976 + 5642219814912 * t := by
    rw [iter_succ, h38]
    have hp : (8011075975952 + 11284439629824 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (1381193018377701778 + 1945555039024054272 * t) = 2002768993988 + 2821109907456 * t := by
    rw [iter_succ, h39]
    have hp : (4005537987976 + 5642219814912 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (1381193018377701778 + 1945555039024054272 * t) = 1001384496994 + 1410554953728 * t := by
    rw [iter_succ, h40]
    have hp : (2002768993988 + 2821109907456 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (1381193018377701778 + 1945555039024054272 * t) = 500692248497 + 705277476864 * t := by
    rw [iter_succ, h41]
    have hp : (1001384496994 + 1410554953728 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (1381193018377701778 + 1945555039024054272 * t) = 751038372746 + 1057916215296 * t := by
    rw [iter_succ, h42]
    have hp : (500692248497 + 705277476864 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (1381193018377701778 + 1945555039024054272 * t) = 375519186373 + 528958107648 * t := by
    rw [iter_succ, h43]
    have hp : (751038372746 + 1057916215296 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (1381193018377701778 + 1945555039024054272 * t) = 563278779560 + 793437161472 * t := by
    rw [iter_succ, h44]
    have hp : (375519186373 + 528958107648 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (1381193018377701778 + 1945555039024054272 * t) = 281639389780 + 396718580736 * t := by
    rw [iter_succ, h45]
    have hp : (563278779560 + 793437161472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (1381193018377701778 + 1945555039024054272 * t) = 140819694890 + 198359290368 * t := by
    rw [iter_succ, h46]
    have hp : (281639389780 + 396718580736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (1381193018377701778 + 1945555039024054272 * t) = 70409847445 + 99179645184 * t := by
    rw [iter_succ, h47]
    have hp : (140819694890 + 198359290368 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h49 : iter 49 (1381193018377701778 + 1945555039024054272 * t) = 105614771168 + 148769467776 * t := by
    rw [iter_succ, h48]
    have hp : (70409847445 + 99179645184 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h50 : iter 50 (1381193018377701778 + 1945555039024054272 * t) = 52807385584 + 74384733888 * t := by
    rw [iter_succ, h49]
    have hp : (105614771168 + 148769467776 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h51 : iter 51 (1381193018377701778 + 1945555039024054272 * t) = 26403692792 + 37192366944 * t := by
    rw [iter_succ, h50]
    have hp : (52807385584 + 74384733888 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h52 : iter 52 (1381193018377701778 + 1945555039024054272 * t) = 13201846396 + 18596183472 * t := by
    rw [iter_succ, h51]
    have hp : (26403692792 + 37192366944 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h53 : iter 53 (1381193018377701778 + 1945555039024054272 * t) = 6600923198 + 9298091736 * t := by
    rw [iter_succ, h52]
    have hp : (13201846396 + 18596183472 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h54 : iter 54 (1381193018377701778 + 1945555039024054272 * t) = 3300461599 + 4649045868 * t := by
    rw [iter_succ, h53]
    have hp : (6600923198 + 9298091736 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h55 : iter 55 (1381193018377701778 + 1945555039024054272 * t) = 4950692399 + 6973568802 * t := by
    rw [iter_succ, h54]
    have hp : (3300461599 + 4649045868 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h56 : iter 56 (1381193018377701778 + 1945555039024054272 * t) = 7426038599 + 10460353203 * t := by
    rw [iter_succ, h55]
    have hp : (4950692399 + 6973568802 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h56

theorem d56_companion (t : Nat) : iter 56 (12430737165399316001 + 17509995351216488448 * t) =
    200503042139 + 282429536481 * t := by
  have h0 : iter 0 (12430737165399316001 + 17509995351216488448 * t) = 12430737165399316001 + 17509995351216488448 * t := rfl
  have h1 : iter 1 (12430737165399316001 + 17509995351216488448 * t) = 18646105748098974002 + 26264993026824732672 * t := by
    rw [iter_succ, h0]
    have hp : (12430737165399316001 + 17509995351216488448 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h2 : iter 2 (12430737165399316001 + 17509995351216488448 * t) = 9323052874049487001 + 13132496513412366336 * t := by
    rw [iter_succ, h1]
    have hp : (18646105748098974002 + 26264993026824732672 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h3 : iter 3 (12430737165399316001 + 17509995351216488448 * t) = 13984579311074230502 + 19698744770118549504 * t := by
    rw [iter_succ, h2]
    have hp : (9323052874049487001 + 13132496513412366336 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h4 : iter 4 (12430737165399316001 + 17509995351216488448 * t) = 6992289655537115251 + 9849372385059274752 * t := by
    rw [iter_succ, h3]
    have hp : (13984579311074230502 + 19698744770118549504 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h5 : iter 5 (12430737165399316001 + 17509995351216488448 * t) = 10488434483305672877 + 14774058577588912128 * t := by
    rw [iter_succ, h4]
    have hp : (6992289655537115251 + 9849372385059274752 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h6 : iter 6 (12430737165399316001 + 17509995351216488448 * t) = 15732651724958509316 + 22161087866383368192 * t := by
    rw [iter_succ, h5]
    have hp : (10488434483305672877 + 14774058577588912128 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h7 : iter 7 (12430737165399316001 + 17509995351216488448 * t) = 7866325862479254658 + 11080543933191684096 * t := by
    rw [iter_succ, h6]
    have hp : (15732651724958509316 + 22161087866383368192 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h8 : iter 8 (12430737165399316001 + 17509995351216488448 * t) = 3933162931239627329 + 5540271966595842048 * t := by
    rw [iter_succ, h7]
    have hp : (7866325862479254658 + 11080543933191684096 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h9 : iter 9 (12430737165399316001 + 17509995351216488448 * t) = 5899744396859440994 + 8310407949893763072 * t := by
    rw [iter_succ, h8]
    have hp : (3933162931239627329 + 5540271966595842048 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h10 : iter 10 (12430737165399316001 + 17509995351216488448 * t) = 2949872198429720497 + 4155203974946881536 * t := by
    rw [iter_succ, h9]
    have hp : (5899744396859440994 + 8310407949893763072 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h11 : iter 11 (12430737165399316001 + 17509995351216488448 * t) = 4424808297644580746 + 6232805962420322304 * t := by
    rw [iter_succ, h10]
    have hp : (2949872198429720497 + 4155203974946881536 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h12 : iter 12 (12430737165399316001 + 17509995351216488448 * t) = 2212404148822290373 + 3116402981210161152 * t := by
    rw [iter_succ, h11]
    have hp : (4424808297644580746 + 6232805962420322304 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h13 : iter 13 (12430737165399316001 + 17509995351216488448 * t) = 3318606223233435560 + 4674604471815241728 * t := by
    rw [iter_succ, h12]
    have hp : (2212404148822290373 + 3116402981210161152 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h14 : iter 14 (12430737165399316001 + 17509995351216488448 * t) = 1659303111616717780 + 2337302235907620864 * t := by
    rw [iter_succ, h13]
    have hp : (3318606223233435560 + 4674604471815241728 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h15 : iter 15 (12430737165399316001 + 17509995351216488448 * t) = 829651555808358890 + 1168651117953810432 * t := by
    rw [iter_succ, h14]
    have hp : (1659303111616717780 + 2337302235907620864 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h16 : iter 16 (12430737165399316001 + 17509995351216488448 * t) = 414825777904179445 + 584325558976905216 * t := by
    rw [iter_succ, h15]
    have hp : (829651555808358890 + 1168651117953810432 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h17 : iter 17 (12430737165399316001 + 17509995351216488448 * t) = 622238666856269168 + 876488338465357824 * t := by
    rw [iter_succ, h16]
    have hp : (414825777904179445 + 584325558976905216 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h18 : iter 18 (12430737165399316001 + 17509995351216488448 * t) = 311119333428134584 + 438244169232678912 * t := by
    rw [iter_succ, h17]
    have hp : (622238666856269168 + 876488338465357824 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h19 : iter 19 (12430737165399316001 + 17509995351216488448 * t) = 155559666714067292 + 219122084616339456 * t := by
    rw [iter_succ, h18]
    have hp : (311119333428134584 + 438244169232678912 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h20 : iter 20 (12430737165399316001 + 17509995351216488448 * t) = 77779833357033646 + 109561042308169728 * t := by
    rw [iter_succ, h19]
    have hp : (155559666714067292 + 219122084616339456 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h21 : iter 21 (12430737165399316001 + 17509995351216488448 * t) = 38889916678516823 + 54780521154084864 * t := by
    rw [iter_succ, h20]
    have hp : (77779833357033646 + 109561042308169728 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h22 : iter 22 (12430737165399316001 + 17509995351216488448 * t) = 58334875017775235 + 82170781731127296 * t := by
    rw [iter_succ, h21]
    have hp : (38889916678516823 + 54780521154084864 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h23 : iter 23 (12430737165399316001 + 17509995351216488448 * t) = 87502312526662853 + 123256172596690944 * t := by
    rw [iter_succ, h22]
    have hp : (58334875017775235 + 82170781731127296 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h24 : iter 24 (12430737165399316001 + 17509995351216488448 * t) = 131253468789994280 + 184884258895036416 * t := by
    rw [iter_succ, h23]
    have hp : (87502312526662853 + 123256172596690944 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h25 : iter 25 (12430737165399316001 + 17509995351216488448 * t) = 65626734394997140 + 92442129447518208 * t := by
    rw [iter_succ, h24]
    have hp : (131253468789994280 + 184884258895036416 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h26 : iter 26 (12430737165399316001 + 17509995351216488448 * t) = 32813367197498570 + 46221064723759104 * t := by
    rw [iter_succ, h25]
    have hp : (65626734394997140 + 92442129447518208 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h27 : iter 27 (12430737165399316001 + 17509995351216488448 * t) = 16406683598749285 + 23110532361879552 * t := by
    rw [iter_succ, h26]
    have hp : (32813367197498570 + 46221064723759104 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h28 : iter 28 (12430737165399316001 + 17509995351216488448 * t) = 24610025398123928 + 34665798542819328 * t := by
    rw [iter_succ, h27]
    have hp : (16406683598749285 + 23110532361879552 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h29 : iter 29 (12430737165399316001 + 17509995351216488448 * t) = 12305012699061964 + 17332899271409664 * t := by
    rw [iter_succ, h28]
    have hp : (24610025398123928 + 34665798542819328 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h30 : iter 30 (12430737165399316001 + 17509995351216488448 * t) = 6152506349530982 + 8666449635704832 * t := by
    rw [iter_succ, h29]
    have hp : (12305012699061964 + 17332899271409664 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h31 : iter 31 (12430737165399316001 + 17509995351216488448 * t) = 3076253174765491 + 4333224817852416 * t := by
    rw [iter_succ, h30]
    have hp : (6152506349530982 + 8666449635704832 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h32 : iter 32 (12430737165399316001 + 17509995351216488448 * t) = 4614379762148237 + 6499837226778624 * t := by
    rw [iter_succ, h31]
    have hp : (3076253174765491 + 4333224817852416 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h33 : iter 33 (12430737165399316001 + 17509995351216488448 * t) = 6921569643222356 + 9749755840167936 * t := by
    rw [iter_succ, h32]
    have hp : (4614379762148237 + 6499837226778624 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h34 : iter 34 (12430737165399316001 + 17509995351216488448 * t) = 3460784821611178 + 4874877920083968 * t := by
    rw [iter_succ, h33]
    have hp : (6921569643222356 + 9749755840167936 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h35 : iter 35 (12430737165399316001 + 17509995351216488448 * t) = 1730392410805589 + 2437438960041984 * t := by
    rw [iter_succ, h34]
    have hp : (3460784821611178 + 4874877920083968 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h36 : iter 36 (12430737165399316001 + 17509995351216488448 * t) = 2595588616208384 + 3656158440062976 * t := by
    rw [iter_succ, h35]
    have hp : (1730392410805589 + 2437438960041984 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h37 : iter 37 (12430737165399316001 + 17509995351216488448 * t) = 1297794308104192 + 1828079220031488 * t := by
    rw [iter_succ, h36]
    have hp : (2595588616208384 + 3656158440062976 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h38 : iter 38 (12430737165399316001 + 17509995351216488448 * t) = 648897154052096 + 914039610015744 * t := by
    rw [iter_succ, h37]
    have hp : (1297794308104192 + 1828079220031488 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h39 : iter 39 (12430737165399316001 + 17509995351216488448 * t) = 324448577026048 + 457019805007872 * t := by
    rw [iter_succ, h38]
    have hp : (648897154052096 + 914039610015744 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h40 : iter 40 (12430737165399316001 + 17509995351216488448 * t) = 162224288513024 + 228509902503936 * t := by
    rw [iter_succ, h39]
    have hp : (324448577026048 + 457019805007872 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h41 : iter 41 (12430737165399316001 + 17509995351216488448 * t) = 81112144256512 + 114254951251968 * t := by
    rw [iter_succ, h40]
    have hp : (162224288513024 + 228509902503936 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h42 : iter 42 (12430737165399316001 + 17509995351216488448 * t) = 40556072128256 + 57127475625984 * t := by
    rw [iter_succ, h41]
    have hp : (81112144256512 + 114254951251968 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h43 : iter 43 (12430737165399316001 + 17509995351216488448 * t) = 20278036064128 + 28563737812992 * t := by
    rw [iter_succ, h42]
    have hp : (40556072128256 + 57127475625984 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h44 : iter 44 (12430737165399316001 + 17509995351216488448 * t) = 10139018032064 + 14281868906496 * t := by
    rw [iter_succ, h43]
    have hp : (20278036064128 + 28563737812992 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h45 : iter 45 (12430737165399316001 + 17509995351216488448 * t) = 5069509016032 + 7140934453248 * t := by
    rw [iter_succ, h44]
    have hp : (10139018032064 + 14281868906496 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h46 : iter 46 (12430737165399316001 + 17509995351216488448 * t) = 2534754508016 + 3570467226624 * t := by
    rw [iter_succ, h45]
    have hp : (5069509016032 + 7140934453248 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h47 : iter 47 (12430737165399316001 + 17509995351216488448 * t) = 1267377254008 + 1785233613312 * t := by
    rw [iter_succ, h46]
    have hp : (2534754508016 + 3570467226624 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h48 : iter 48 (12430737165399316001 + 17509995351216488448 * t) = 633688627004 + 892616806656 * t := by
    rw [iter_succ, h47]
    have hp : (1267377254008 + 1785233613312 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h49 : iter 49 (12430737165399316001 + 17509995351216488448 * t) = 316844313502 + 446308403328 * t := by
    rw [iter_succ, h48]
    have hp : (633688627004 + 892616806656 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h50 : iter 50 (12430737165399316001 + 17509995351216488448 * t) = 158422156751 + 223154201664 * t := by
    rw [iter_succ, h49]
    have hp : (316844313502 + 446308403328 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h51 : iter 51 (12430737165399316001 + 17509995351216488448 * t) = 237633235127 + 334731302496 * t := by
    rw [iter_succ, h50]
    have hp : (158422156751 + 223154201664 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h52 : iter 52 (12430737165399316001 + 17509995351216488448 * t) = 356449852691 + 502096953744 * t := by
    rw [iter_succ, h51]
    have hp : (237633235127 + 334731302496 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h53 : iter 53 (12430737165399316001 + 17509995351216488448 * t) = 534674779037 + 753145430616 * t := by
    rw [iter_succ, h52]
    have hp : (356449852691 + 502096953744 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h54 : iter 54 (12430737165399316001 + 17509995351216488448 * t) = 802012168556 + 1129718145924 * t := by
    rw [iter_succ, h53]
    have hp : (534674779037 + 753145430616 * t) % 2 = 1 := by omega
    unfold step; rw [hp]; split <;> omega
  have h55 : iter 55 (12430737165399316001 + 17509995351216488448 * t) = 401006084278 + 564859072962 * t := by
    rw [iter_succ, h54]
    have hp : (802012168556 + 1129718145924 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  have h56 : iter 56 (12430737165399316001 + 17509995351216488448 * t) = 200503042139 + 282429536481 * t := by
    rw [iter_succ, h55]
    have hp : (401006084278 + 564859072962 * t) % 2 = 0 := by omega
    unfold step; rw [hp]; split <;> omega
  exact h56


theorem d56_whole_line (t : Nat) :
    iter 56 (donorD56 t) = iter 29 (ownerS t) ∧
    iter 56 (9 * donorD56 t - 1) = iter 29 (9 * ownerS t - 1) ∧
    donorD56 t % 9 = 1 ∧
    donorD56 t < 36893488147419103232 * ownerS t := by
  refine ⟨?_, ?_, by unfold donorD56; omega, by unfold donorD56 ownerS; omega⟩
  · show iter 56 (1381193018377701778 + 1945555039024054272 * t) =
      iter 29 (833545882162 + 1174136684544 * t)
    rw [d56, owner29]
  · have h1 : 9 * donorD56 t - 1 =
        12430737165399316001 + 17509995351216488448 * t := by
      unfold donorD56; omega
    have h2 : 9 * ownerS t - 1 = 7501912939457 + 10567230160896 * t := by
      unfold ownerS; omega
    rw [h1, h2, d56_companion, owner29_companion]

/-- Abstract straight-transfer Paid predicate, mirroring the third disjunct
of `Row314CommonRank.Paid` with `iter` in place of `shortcutStep^[.]`. -/
def PaidStraight (stock : Nat -> Nat) (owner : Nat) : Prop :=
  ∃ c, 0 < c ∧ c % 9 = 1 ∧ stock c < stock owner ∧
    (∃ i j, iter i owner = iter j c) ∧
    (∃ i j, iter i (9 * owner - 1) = iter j (9 * c - 1))

/-- Abstract residual predicate: no straight Paid transfer at this price. -/
def ResidualStraight (stock : Nat -> Nat) (owner : Nat) : Prop :=
  ¬ PaidStraight stock owner

/-- Conditional Paid/Residual price wrapper for the whole D56 line:
if D56 is priced at itself and the owner at `2^65 * ownerS`
(mali's tariff reading), then every owner on the line is PaidStraight
and hence not ResidualStraight. -/
theorem paid_residual_wrapper (stock : Nat -> Nat) (t : Nat)
    (hD : stock (donorD56 t) = donorD56 t)
    (hS : stock (ownerS t) = 36893488147419103232 * ownerS t) :
    PaidStraight stock (ownerS t) ∧ ¬ ResidualStraight stock (ownerS t) := by
  have h := d56_whole_line t
  have paid : PaidStraight stock (ownerS t) := by
    refine ⟨donorD56 t, by unfold donorD56; omega, h.2.2.1, ?_, ⟨29, 56, h.1.symm⟩,
      ⟨29, 56, h.2.1.symm⟩⟩
    rw [hD, hS]
    exact h.2.2.2
  exact ⟨paid, fun residual => residual paid⟩

end B14Issuer4244D56
#print axioms B14Issuer4244D56.d56_whole_line
#print axioms B14Issuer4244D56.paid_residual_wrapper
