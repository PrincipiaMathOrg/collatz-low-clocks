/- Off-ray sole-loss D33/DW arithmetic core (lean-bf73f96963a9).
   Verification/formalization of tcejvan19 n-1e044c0344 and n-31627e2bac;
   exact contact also recomputed in jackrichardson n-12bf8ef7f3.
   Standalone, no imports. This proves the exact contacts and, for every
   shortcut-invariant predicate P, Q(H) <-> D33 and Q(J) <-> DW.
   It does NOT prove D33, DW, Supports/previous-price receipts, rank/fee
   comparisons, Source/Purchased/Funded status, or either callback.
   The sideL crossing bit and Paid bridge enter only as explicit
   hypotheses in the final sole-loss consumer. -/
namespace OffRaySoleLoss

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem T_even2 (a b r : Nat) : T (2 * a + (2 * b) * r) = a + b * r := by
  have h : 2 * a + (2 * b) * r = 2 * (a + b * r) := by
    rw [Nat.mul_add, Nat.mul_assoc]
  rw [h]
  unfold T
  simp

theorem T_odd2 (a b r : Nat) : T ((2 * a + 1) + (2 * b) * r) = (3 * a + 2) + (3 * b) * r := by
  have h : (2 * a + 1) + (2 * b) * r = 2 * (a + b * r) + 1 := by
    rw [Nat.mul_add, Nat.mul_assoc]; omega
  rw [h]
  unfold T
  simp [Nat.mul_assoc]
  omega

def B (t : Nat) : Nat := 82 + 4831838208 * t
def H (t : Nat) : Nat := 64 * B t
def J (t : Nat) : Nat := 8 * (9 * B t - 1)
def U (t : Nat) : Nat := 533 + 31381059609 * t
def W (t : Nat) : Nat := 182 + 10460353203 * t

/-- Comparison at x for a shortcut-invariant predicate. -/
def Q (P : Nat → Prop) (x : Nat) : Prop := P x ↔ P (9 * x - 1)

/-- The D33 obligation: P(U+33) <-> P(U). -/
def D33 (P : Nat → Prop) (t : Nat) : Prop := P (U t + 33) ↔ P (U t)

/-- The DW obligation: P(W) <-> P(U). -/
def DW (P : Nat → Prop) (t : Nat) : Prop := P (W t) ↔ P (U t)

theorem residues (t : Nat) :
    B t % 576 = 82 ∧ B t % 9 = 1 ∧ H t % 9 = 1 ∧ J t % 9 = 1 := by
  show (82 + 4831838208 * t) % 576 = 82 ∧ (82 + 4831838208 * t) % 9 = 1 ∧
    (64 * (82 + 4831838208 * t)) % 9 = 1 ∧
    (8 * (9 * (82 + 4831838208 * t) - 1)) % 9 = 1
  omega

theorem T_two_mul (x : Nat) : T (2 * x) = x := by
  unfold T
  simp

theorem iter6_H (t : Nat) : iter 6 (H t) = B t := by
  show iter 5 (T (64 * B t)) = B t
  have h64 : 64 * B t = 2 * (32 * B t) := by omega
  rw [h64, T_two_mul]
  show iter 4 (T (32 * B t)) = B t
  have h32 : 32 * B t = 2 * (16 * B t) := by omega
  rw [h32, T_two_mul]
  show iter 3 (T (16 * B t)) = B t
  have h16 : 16 * B t = 2 * (8 * B t) := by omega
  rw [h16, T_two_mul]
  show iter 2 (T (8 * B t)) = B t
  have h8 : 8 * B t = 2 * (4 * B t) := by omega
  rw [h8, T_two_mul]
  show iter 1 (T (4 * B t)) = B t
  have h4 : 4 * B t = 2 * (2 * B t) := by omega
  rw [h4, T_two_mul]
  show iter 0 (T (2 * B t)) = B t
  rw [T_two_mul]
  rfl

theorem iter3_J (t : Nat) : iter 3 (J t) = 9 * B t - 1 := by
  show iter 2 (T (8 * (9 * B t - 1))) = 9 * B t - 1
  have h8 : 8 * (9 * B t - 1) = 2 * (4 * (9 * B t - 1)) := by omega
  rw [h8, T_two_mul]
  show iter 1 (T (4 * (9 * B t - 1))) = 9 * B t - 1
  have h4 : 4 * (9 * B t - 1) = 2 * (2 * (9 * B t - 1)) := by omega
  rw [h4, T_two_mul]
  show iter 0 (T (2 * (9 * B t - 1))) = 9 * B t - 1
  rw [T_two_mul]
  rfl

theorem b_step0 (t : Nat) : T (82 + 4831838208 * t) = 41 + 2415919104 * t := T_even2 41 2415919104 t
theorem b_step1 (t : Nat) : T (41 + 2415919104 * t) = 62 + 3623878656 * t := T_odd2 20 1207959552 t
theorem b_step2 (t : Nat) : T (62 + 3623878656 * t) = 31 + 1811939328 * t := T_even2 31 1811939328 t
theorem b_step3 (t : Nat) : T (31 + 1811939328 * t) = 47 + 2717908992 * t := T_odd2 15 905969664 t
theorem b_step4 (t : Nat) : T (47 + 2717908992 * t) = 71 + 4076863488 * t := T_odd2 23 1358954496 t
theorem b_step5 (t : Nat) : T (71 + 4076863488 * t) = 107 + 6115295232 * t := T_odd2 35 2038431744 t
theorem b_step6 (t : Nat) : T (107 + 6115295232 * t) = 161 + 9172942848 * t := T_odd2 53 3057647616 t
theorem b_step7 (t : Nat) : T (161 + 9172942848 * t) = 242 + 13759414272 * t := T_odd2 80 4586471424 t
theorem b_step8 (t : Nat) : T (242 + 13759414272 * t) = 121 + 6879707136 * t := T_even2 121 6879707136 t
theorem b_step9 (t : Nat) : T (121 + 6879707136 * t) = 182 + 10319560704 * t := T_odd2 60 3439853568 t
theorem b_step10 (t : Nat) : T (182 + 10319560704 * t) = 91 + 5159780352 * t := T_even2 91 5159780352 t
theorem b_step11 (t : Nat) : T (91 + 5159780352 * t) = 137 + 7739670528 * t := T_odd2 45 2579890176 t
theorem b_step12 (t : Nat) : T (137 + 7739670528 * t) = 206 + 11609505792 * t := T_odd2 68 3869835264 t
theorem b_step13 (t : Nat) : T (206 + 11609505792 * t) = 103 + 5804752896 * t := T_even2 103 5804752896 t
theorem b_step14 (t : Nat) : T (103 + 5804752896 * t) = 155 + 8707129344 * t := T_odd2 51 2902376448 t
theorem b_step15 (t : Nat) : T (155 + 8707129344 * t) = 233 + 13060694016 * t := T_odd2 77 4353564672 t
theorem b_step16 (t : Nat) : T (233 + 13060694016 * t) = 350 + 19591041024 * t := T_odd2 116 6530347008 t
theorem b_step17 (t : Nat) : T (350 + 19591041024 * t) = 175 + 9795520512 * t := T_even2 175 9795520512 t
theorem b_step18 (t : Nat) : T (175 + 9795520512 * t) = 263 + 14693280768 * t := T_odd2 87 4897760256 t
theorem b_step19 (t : Nat) : T (263 + 14693280768 * t) = 395 + 22039921152 * t := T_odd2 131 7346640384 t
theorem b_step20 (t : Nat) : T (395 + 22039921152 * t) = 593 + 33059881728 * t := T_odd2 197 11019960576 t
theorem b_step21 (t : Nat) : T (593 + 33059881728 * t) = 890 + 49589822592 * t := T_odd2 296 16529940864 t
theorem b_step22 (t : Nat) : T (890 + 49589822592 * t) = 445 + 24794911296 * t := T_even2 445 24794911296 t
theorem b_step23 (t : Nat) : T (445 + 24794911296 * t) = 668 + 37192366944 * t := T_odd2 222 12397455648 t
theorem b_step24 (t : Nat) : T (668 + 37192366944 * t) = 334 + 18596183472 * t := T_even2 334 18596183472 t
theorem b_step25 (t : Nat) : T (334 + 18596183472 * t) = 167 + 9298091736 * t := T_even2 167 9298091736 t
theorem b_step26 (t : Nat) : T (167 + 9298091736 * t) = 251 + 13947137604 * t := T_odd2 83 4649045868 t
theorem b_step27 (t : Nat) : T (251 + 13947137604 * t) = 377 + 20920706406 * t := T_odd2 125 6973568802 t
theorem b_step28 (t : Nat) : T (377 + 20920706406 * t) = 566 + 31381059609 * t := T_odd2 188 10460353203 t

theorem b_iter (t : Nat) : iter 29 (82 + 4831838208 * t) = 566 + 31381059609 * t := by
  show iter 29 (82 + 4831838208 * t) = 566 + 31381059609 * t
  show iter 28 (T (82 + 4831838208 * t)) = 566 + 31381059609 * t
  rw [b_step0]
  show iter 27 (T (41 + 2415919104 * t)) = 566 + 31381059609 * t
  rw [b_step1]
  show iter 26 (T (62 + 3623878656 * t)) = 566 + 31381059609 * t
  rw [b_step2]
  show iter 25 (T (31 + 1811939328 * t)) = 566 + 31381059609 * t
  rw [b_step3]
  show iter 24 (T (47 + 2717908992 * t)) = 566 + 31381059609 * t
  rw [b_step4]
  show iter 23 (T (71 + 4076863488 * t)) = 566 + 31381059609 * t
  rw [b_step5]
  show iter 22 (T (107 + 6115295232 * t)) = 566 + 31381059609 * t
  rw [b_step6]
  show iter 21 (T (161 + 9172942848 * t)) = 566 + 31381059609 * t
  rw [b_step7]
  show iter 20 (T (242 + 13759414272 * t)) = 566 + 31381059609 * t
  rw [b_step8]
  show iter 19 (T (121 + 6879707136 * t)) = 566 + 31381059609 * t
  rw [b_step9]
  show iter 18 (T (182 + 10319560704 * t)) = 566 + 31381059609 * t
  rw [b_step10]
  show iter 17 (T (91 + 5159780352 * t)) = 566 + 31381059609 * t
  rw [b_step11]
  show iter 16 (T (137 + 7739670528 * t)) = 566 + 31381059609 * t
  rw [b_step12]
  show iter 15 (T (206 + 11609505792 * t)) = 566 + 31381059609 * t
  rw [b_step13]
  show iter 14 (T (103 + 5804752896 * t)) = 566 + 31381059609 * t
  rw [b_step14]
  show iter 13 (T (155 + 8707129344 * t)) = 566 + 31381059609 * t
  rw [b_step15]
  show iter 12 (T (233 + 13060694016 * t)) = 566 + 31381059609 * t
  rw [b_step16]
  show iter 11 (T (350 + 19591041024 * t)) = 566 + 31381059609 * t
  rw [b_step17]
  show iter 10 (T (175 + 9795520512 * t)) = 566 + 31381059609 * t
  rw [b_step18]
  show iter 9 (T (263 + 14693280768 * t)) = 566 + 31381059609 * t
  rw [b_step19]
  show iter 8 (T (395 + 22039921152 * t)) = 566 + 31381059609 * t
  rw [b_step20]
  show iter 7 (T (593 + 33059881728 * t)) = 566 + 31381059609 * t
  rw [b_step21]
  show iter 6 (T (890 + 49589822592 * t)) = 566 + 31381059609 * t
  rw [b_step22]
  show iter 5 (T (445 + 24794911296 * t)) = 566 + 31381059609 * t
  rw [b_step23]
  show iter 4 (T (668 + 37192366944 * t)) = 566 + 31381059609 * t
  rw [b_step24]
  show iter 3 (T (334 + 18596183472 * t)) = 566 + 31381059609 * t
  rw [b_step25]
  show iter 2 (T (167 + 9298091736 * t)) = 566 + 31381059609 * t
  rw [b_step26]
  show iter 1 (T (251 + 13947137604 * t)) = 566 + 31381059609 * t
  rw [b_step27]
  show iter 0 (T (377 + 20920706406 * t)) = 566 + 31381059609 * t
  rw [b_step28]
  rfl

theorem upper_step0 (t : Nat) : T (737 + 43486543872 * t) = 1106 + 65229815808 * t := T_odd2 368 21743271936 t
theorem upper_step1 (t : Nat) : T (1106 + 65229815808 * t) = 553 + 32614907904 * t := T_even2 553 32614907904 t
theorem upper_step2 (t : Nat) : T (553 + 32614907904 * t) = 830 + 48922361856 * t := T_odd2 276 16307453952 t
theorem upper_step3 (t : Nat) : T (830 + 48922361856 * t) = 415 + 24461180928 * t := T_even2 415 24461180928 t
theorem upper_step4 (t : Nat) : T (415 + 24461180928 * t) = 623 + 36691771392 * t := T_odd2 207 12230590464 t
theorem upper_step5 (t : Nat) : T (623 + 36691771392 * t) = 935 + 55037657088 * t := T_odd2 311 18345885696 t
theorem upper_step6 (t : Nat) : T (935 + 55037657088 * t) = 1403 + 82556485632 * t := T_odd2 467 27518828544 t
theorem upper_step7 (t : Nat) : T (1403 + 82556485632 * t) = 2105 + 123834728448 * t := T_odd2 701 41278242816 t
theorem upper_step8 (t : Nat) : T (2105 + 123834728448 * t) = 3158 + 185752092672 * t := T_odd2 1052 61917364224 t
theorem upper_step9 (t : Nat) : T (3158 + 185752092672 * t) = 1579 + 92876046336 * t := T_even2 1579 92876046336 t
theorem upper_step10 (t : Nat) : T (1579 + 92876046336 * t) = 2369 + 139314069504 * t := T_odd2 789 46438023168 t
theorem upper_step11 (t : Nat) : T (2369 + 139314069504 * t) = 3554 + 208971104256 * t := T_odd2 1184 69657034752 t
theorem upper_step12 (t : Nat) : T (3554 + 208971104256 * t) = 1777 + 104485552128 * t := T_even2 1777 104485552128 t
theorem upper_step13 (t : Nat) : T (1777 + 104485552128 * t) = 2666 + 156728328192 * t := T_odd2 888 52242776064 t
theorem upper_step14 (t : Nat) : T (2666 + 156728328192 * t) = 1333 + 78364164096 * t := T_even2 1333 78364164096 t
theorem upper_step15 (t : Nat) : T (1333 + 78364164096 * t) = 2000 + 117546246144 * t := T_odd2 666 39182082048 t
theorem upper_step16 (t : Nat) : T (2000 + 117546246144 * t) = 1000 + 58773123072 * t := T_even2 1000 58773123072 t
theorem upper_step17 (t : Nat) : T (1000 + 58773123072 * t) = 500 + 29386561536 * t := T_even2 500 29386561536 t
theorem upper_step18 (t : Nat) : T (500 + 29386561536 * t) = 250 + 14693280768 * t := T_even2 250 14693280768 t
theorem upper_step19 (t : Nat) : T (250 + 14693280768 * t) = 125 + 7346640384 * t := T_even2 125 7346640384 t
theorem upper_step20 (t : Nat) : T (125 + 7346640384 * t) = 188 + 11019960576 * t := T_odd2 62 3673320192 t
theorem upper_step21 (t : Nat) : T (188 + 11019960576 * t) = 94 + 5509980288 * t := T_even2 94 5509980288 t
theorem upper_step22 (t : Nat) : T (94 + 5509980288 * t) = 47 + 2754990144 * t := T_even2 47 2754990144 t
theorem upper_step23 (t : Nat) : T (47 + 2754990144 * t) = 71 + 4132485216 * t := T_odd2 23 1377495072 t
theorem upper_step24 (t : Nat) : T (71 + 4132485216 * t) = 107 + 6198727824 * t := T_odd2 35 2066242608 t
theorem upper_step25 (t : Nat) : T (107 + 6198727824 * t) = 161 + 9298091736 * t := T_odd2 53 3099363912 t
theorem upper_step26 (t : Nat) : T (161 + 9298091736 * t) = 242 + 13947137604 * t := T_odd2 80 4649045868 t
theorem upper_step27 (t : Nat) : T (242 + 13947137604 * t) = 121 + 6973568802 * t := T_even2 121 6973568802 t
theorem upper_step28 (t : Nat) : T (121 + 6973568802 * t) = 182 + 10460353203 * t := T_odd2 60 3486784401 t

theorem upper_iter (t : Nat) : iter 29 (737 + 43486543872 * t) = 182 + 10460353203 * t := by
  show iter 29 (737 + 43486543872 * t) = 182 + 10460353203 * t
  show iter 28 (T (737 + 43486543872 * t)) = 182 + 10460353203 * t
  rw [upper_step0]
  show iter 27 (T (1106 + 65229815808 * t)) = 182 + 10460353203 * t
  rw [upper_step1]
  show iter 26 (T (553 + 32614907904 * t)) = 182 + 10460353203 * t
  rw [upper_step2]
  show iter 25 (T (830 + 48922361856 * t)) = 182 + 10460353203 * t
  rw [upper_step3]
  show iter 24 (T (415 + 24461180928 * t)) = 182 + 10460353203 * t
  rw [upper_step4]
  show iter 23 (T (623 + 36691771392 * t)) = 182 + 10460353203 * t
  rw [upper_step5]
  show iter 22 (T (935 + 55037657088 * t)) = 182 + 10460353203 * t
  rw [upper_step6]
  show iter 21 (T (1403 + 82556485632 * t)) = 182 + 10460353203 * t
  rw [upper_step7]
  show iter 20 (T (2105 + 123834728448 * t)) = 182 + 10460353203 * t
  rw [upper_step8]
  show iter 19 (T (3158 + 185752092672 * t)) = 182 + 10460353203 * t
  rw [upper_step9]
  show iter 18 (T (1579 + 92876046336 * t)) = 182 + 10460353203 * t
  rw [upper_step10]
  show iter 17 (T (2369 + 139314069504 * t)) = 182 + 10460353203 * t
  rw [upper_step11]
  show iter 16 (T (3554 + 208971104256 * t)) = 182 + 10460353203 * t
  rw [upper_step12]
  show iter 15 (T (1777 + 104485552128 * t)) = 182 + 10460353203 * t
  rw [upper_step13]
  show iter 14 (T (2666 + 156728328192 * t)) = 182 + 10460353203 * t
  rw [upper_step14]
  show iter 13 (T (1333 + 78364164096 * t)) = 182 + 10460353203 * t
  rw [upper_step15]
  show iter 12 (T (2000 + 117546246144 * t)) = 182 + 10460353203 * t
  rw [upper_step16]
  show iter 11 (T (1000 + 58773123072 * t)) = 182 + 10460353203 * t
  rw [upper_step17]
  show iter 10 (T (500 + 29386561536 * t)) = 182 + 10460353203 * t
  rw [upper_step18]
  show iter 9 (T (250 + 14693280768 * t)) = 182 + 10460353203 * t
  rw [upper_step19]
  show iter 8 (T (125 + 7346640384 * t)) = 182 + 10460353203 * t
  rw [upper_step20]
  show iter 7 (T (188 + 11019960576 * t)) = 182 + 10460353203 * t
  rw [upper_step21]
  show iter 6 (T (94 + 5509980288 * t)) = 182 + 10460353203 * t
  rw [upper_step22]
  show iter 5 (T (47 + 2754990144 * t)) = 182 + 10460353203 * t
  rw [upper_step23]
  show iter 4 (T (71 + 4132485216 * t)) = 182 + 10460353203 * t
  rw [upper_step24]
  show iter 3 (T (107 + 6198727824 * t)) = 182 + 10460353203 * t
  rw [upper_step25]
  show iter 2 (T (161 + 9298091736 * t)) = 182 + 10460353203 * t
  rw [upper_step26]
  show iter 1 (T (242 + 13947137604 * t)) = 182 + 10460353203 * t
  rw [upper_step27]
  show iter 0 (T (121 + 6973568802 * t)) = 182 + 10460353203 * t
  rw [upper_step28]
  rfl

theorem hupper_step0 (t : Nat) : T (47231 + 2783138807808 * t) = 70847 + 4174708211712 * t := T_odd2 23615 1391569403904 t
theorem hupper_step1 (t : Nat) : T (70847 + 4174708211712 * t) = 106271 + 6262062317568 * t := T_odd2 35423 2087354105856 t
theorem hupper_step2 (t : Nat) : T (106271 + 6262062317568 * t) = 159407 + 9393093476352 * t := T_odd2 53135 3131031158784 t
theorem hupper_step3 (t : Nat) : T (159407 + 9393093476352 * t) = 239111 + 14089640214528 * t := T_odd2 79703 4696546738176 t
theorem hupper_step4 (t : Nat) : T (239111 + 14089640214528 * t) = 358667 + 21134460321792 * t := T_odd2 119555 7044820107264 t
theorem hupper_step5 (t : Nat) : T (358667 + 21134460321792 * t) = 538001 + 31701690482688 * t := T_odd2 179333 10567230160896 t
theorem hupper_step6 (t : Nat) : T (538001 + 31701690482688 * t) = 807002 + 47552535724032 * t := T_odd2 269000 15850845241344 t
theorem hupper_step7 (t : Nat) : T (807002 + 47552535724032 * t) = 403501 + 23776267862016 * t := T_even2 403501 23776267862016 t
theorem hupper_step8 (t : Nat) : T (403501 + 23776267862016 * t) = 605252 + 35664401793024 * t := T_odd2 201750 11888133931008 t
theorem hupper_step9 (t : Nat) : T (605252 + 35664401793024 * t) = 302626 + 17832200896512 * t := T_even2 302626 17832200896512 t
theorem hupper_step10 (t : Nat) : T (302626 + 17832200896512 * t) = 151313 + 8916100448256 * t := T_even2 151313 8916100448256 t
theorem hupper_step11 (t : Nat) : T (151313 + 8916100448256 * t) = 226970 + 13374150672384 * t := T_odd2 75656 4458050224128 t
theorem hupper_step12 (t : Nat) : T (226970 + 13374150672384 * t) = 113485 + 6687075336192 * t := T_even2 113485 6687075336192 t
theorem hupper_step13 (t : Nat) : T (113485 + 6687075336192 * t) = 170228 + 10030613004288 * t := T_odd2 56742 3343537668096 t
theorem hupper_step14 (t : Nat) : T (170228 + 10030613004288 * t) = 85114 + 5015306502144 * t := T_even2 85114 5015306502144 t
theorem hupper_step15 (t : Nat) : T (85114 + 5015306502144 * t) = 42557 + 2507653251072 * t := T_even2 42557 2507653251072 t
theorem hupper_step16 (t : Nat) : T (42557 + 2507653251072 * t) = 63836 + 3761479876608 * t := T_odd2 21278 1253826625536 t
theorem hupper_step17 (t : Nat) : T (63836 + 3761479876608 * t) = 31918 + 1880739938304 * t := T_even2 31918 1880739938304 t
theorem hupper_step18 (t : Nat) : T (31918 + 1880739938304 * t) = 15959 + 940369969152 * t := T_even2 15959 940369969152 t
theorem hupper_step19 (t : Nat) : T (15959 + 940369969152 * t) = 23939 + 1410554953728 * t := T_odd2 7979 470184984576 t
theorem hupper_step20 (t : Nat) : T (23939 + 1410554953728 * t) = 35909 + 2115832430592 * t := T_odd2 11969 705277476864 t
theorem hupper_step21 (t : Nat) : T (35909 + 2115832430592 * t) = 53864 + 3173748645888 * t := T_odd2 17954 1057916215296 t
theorem hupper_step22 (t : Nat) : T (53864 + 3173748645888 * t) = 26932 + 1586874322944 * t := T_even2 26932 1586874322944 t
theorem hupper_step23 (t : Nat) : T (26932 + 1586874322944 * t) = 13466 + 793437161472 * t := T_even2 13466 793437161472 t
theorem hupper_step24 (t : Nat) : T (13466 + 793437161472 * t) = 6733 + 396718580736 * t := T_even2 6733 396718580736 t
theorem hupper_step25 (t : Nat) : T (6733 + 396718580736 * t) = 10100 + 595077871104 * t := T_odd2 3366 198359290368 t
theorem hupper_step26 (t : Nat) : T (10100 + 595077871104 * t) = 5050 + 297538935552 * t := T_even2 5050 297538935552 t
theorem hupper_step27 (t : Nat) : T (5050 + 297538935552 * t) = 2525 + 148769467776 * t := T_even2 2525 148769467776 t
theorem hupper_step28 (t : Nat) : T (2525 + 148769467776 * t) = 3788 + 223154201664 * t := T_odd2 1262 74384733888 t
theorem hupper_step29 (t : Nat) : T (3788 + 223154201664 * t) = 1894 + 111577100832 * t := T_even2 1894 111577100832 t
theorem hupper_step30 (t : Nat) : T (1894 + 111577100832 * t) = 947 + 55788550416 * t := T_even2 947 55788550416 t
theorem hupper_step31 (t : Nat) : T (947 + 55788550416 * t) = 1421 + 83682825624 * t := T_odd2 473 27894275208 t
theorem hupper_step32 (t : Nat) : T (1421 + 83682825624 * t) = 2132 + 125524238436 * t := T_odd2 710 41841412812 t
theorem hupper_step33 (t : Nat) : T (2132 + 125524238436 * t) = 1066 + 62762119218 * t := T_even2 1066 62762119218 t
theorem hupper_step34 (t : Nat) : T (1066 + 62762119218 * t) = 533 + 31381059609 * t := T_even2 533 31381059609 t

theorem hupper_iter (t : Nat) : iter 35 (47231 + 2783138807808 * t) = 533 + 31381059609 * t := by
  show iter 35 (47231 + 2783138807808 * t) = 533 + 31381059609 * t
  show iter 34 (T (47231 + 2783138807808 * t)) = 533 + 31381059609 * t
  rw [hupper_step0]
  show iter 33 (T (70847 + 4174708211712 * t)) = 533 + 31381059609 * t
  rw [hupper_step1]
  show iter 32 (T (106271 + 6262062317568 * t)) = 533 + 31381059609 * t
  rw [hupper_step2]
  show iter 31 (T (159407 + 9393093476352 * t)) = 533 + 31381059609 * t
  rw [hupper_step3]
  show iter 30 (T (239111 + 14089640214528 * t)) = 533 + 31381059609 * t
  rw [hupper_step4]
  show iter 29 (T (358667 + 21134460321792 * t)) = 533 + 31381059609 * t
  rw [hupper_step5]
  show iter 28 (T (538001 + 31701690482688 * t)) = 533 + 31381059609 * t
  rw [hupper_step6]
  show iter 27 (T (807002 + 47552535724032 * t)) = 533 + 31381059609 * t
  rw [hupper_step7]
  show iter 26 (T (403501 + 23776267862016 * t)) = 533 + 31381059609 * t
  rw [hupper_step8]
  show iter 25 (T (605252 + 35664401793024 * t)) = 533 + 31381059609 * t
  rw [hupper_step9]
  show iter 24 (T (302626 + 17832200896512 * t)) = 533 + 31381059609 * t
  rw [hupper_step10]
  show iter 23 (T (151313 + 8916100448256 * t)) = 533 + 31381059609 * t
  rw [hupper_step11]
  show iter 22 (T (226970 + 13374150672384 * t)) = 533 + 31381059609 * t
  rw [hupper_step12]
  show iter 21 (T (113485 + 6687075336192 * t)) = 533 + 31381059609 * t
  rw [hupper_step13]
  show iter 20 (T (170228 + 10030613004288 * t)) = 533 + 31381059609 * t
  rw [hupper_step14]
  show iter 19 (T (85114 + 5015306502144 * t)) = 533 + 31381059609 * t
  rw [hupper_step15]
  show iter 18 (T (42557 + 2507653251072 * t)) = 533 + 31381059609 * t
  rw [hupper_step16]
  show iter 17 (T (63836 + 3761479876608 * t)) = 533 + 31381059609 * t
  rw [hupper_step17]
  show iter 16 (T (31918 + 1880739938304 * t)) = 533 + 31381059609 * t
  rw [hupper_step18]
  show iter 15 (T (15959 + 940369969152 * t)) = 533 + 31381059609 * t
  rw [hupper_step19]
  show iter 14 (T (23939 + 1410554953728 * t)) = 533 + 31381059609 * t
  rw [hupper_step20]
  show iter 13 (T (35909 + 2115832430592 * t)) = 533 + 31381059609 * t
  rw [hupper_step21]
  show iter 12 (T (53864 + 3173748645888 * t)) = 533 + 31381059609 * t
  rw [hupper_step22]
  show iter 11 (T (26932 + 1586874322944 * t)) = 533 + 31381059609 * t
  rw [hupper_step23]
  show iter 10 (T (13466 + 793437161472 * t)) = 533 + 31381059609 * t
  rw [hupper_step24]
  show iter 9 (T (6733 + 396718580736 * t)) = 533 + 31381059609 * t
  rw [hupper_step25]
  show iter 8 (T (10100 + 595077871104 * t)) = 533 + 31381059609 * t
  rw [hupper_step26]
  show iter 7 (T (5050 + 297538935552 * t)) = 533 + 31381059609 * t
  rw [hupper_step27]
  show iter 6 (T (2525 + 148769467776 * t)) = 533 + 31381059609 * t
  rw [hupper_step28]
  show iter 5 (T (3788 + 223154201664 * t)) = 533 + 31381059609 * t
  rw [hupper_step29]
  show iter 4 (T (1894 + 111577100832 * t)) = 533 + 31381059609 * t
  rw [hupper_step30]
  show iter 3 (T (947 + 55788550416 * t)) = 533 + 31381059609 * t
  rw [hupper_step31]
  show iter 2 (T (1421 + 83682825624 * t)) = 533 + 31381059609 * t
  rw [hupper_step32]
  show iter 1 (T (2132 + 125524238436 * t)) = 533 + 31381059609 * t
  rw [hupper_step33]
  show iter 0 (T (1066 + 62762119218 * t)) = 533 + 31381059609 * t
  rw [hupper_step34]
  rfl

theorem jupper_step0 (t : Nat) : T (53063 + 3131031158784 * t) = 79595 + 4696546738176 * t := T_odd2 26531 1565515579392 t
theorem jupper_step1 (t : Nat) : T (79595 + 4696546738176 * t) = 119393 + 7044820107264 * t := T_odd2 39797 2348273369088 t
theorem jupper_step2 (t : Nat) : T (119393 + 7044820107264 * t) = 179090 + 10567230160896 * t := T_odd2 59696 3522410053632 t
theorem jupper_step3 (t : Nat) : T (179090 + 10567230160896 * t) = 89545 + 5283615080448 * t := T_even2 89545 5283615080448 t
theorem jupper_step4 (t : Nat) : T (89545 + 5283615080448 * t) = 134318 + 7925422620672 * t := T_odd2 44772 2641807540224 t
theorem jupper_step5 (t : Nat) : T (134318 + 7925422620672 * t) = 67159 + 3962711310336 * t := T_even2 67159 3962711310336 t
theorem jupper_step6 (t : Nat) : T (67159 + 3962711310336 * t) = 100739 + 5944066965504 * t := T_odd2 33579 1981355655168 t
theorem jupper_step7 (t : Nat) : T (100739 + 5944066965504 * t) = 151109 + 8916100448256 * t := T_odd2 50369 2972033482752 t
theorem jupper_step8 (t : Nat) : T (151109 + 8916100448256 * t) = 226664 + 13374150672384 * t := T_odd2 75554 4458050224128 t
theorem jupper_step9 (t : Nat) : T (226664 + 13374150672384 * t) = 113332 + 6687075336192 * t := T_even2 113332 6687075336192 t
theorem jupper_step10 (t : Nat) : T (113332 + 6687075336192 * t) = 56666 + 3343537668096 * t := T_even2 56666 3343537668096 t
theorem jupper_step11 (t : Nat) : T (56666 + 3343537668096 * t) = 28333 + 1671768834048 * t := T_even2 28333 1671768834048 t
theorem jupper_step12 (t : Nat) : T (28333 + 1671768834048 * t) = 42500 + 2507653251072 * t := T_odd2 14166 835884417024 t
theorem jupper_step13 (t : Nat) : T (42500 + 2507653251072 * t) = 21250 + 1253826625536 * t := T_even2 21250 1253826625536 t
theorem jupper_step14 (t : Nat) : T (21250 + 1253826625536 * t) = 10625 + 626913312768 * t := T_even2 10625 626913312768 t
theorem jupper_step15 (t : Nat) : T (10625 + 626913312768 * t) = 15938 + 940369969152 * t := T_odd2 5312 313456656384 t
theorem jupper_step16 (t : Nat) : T (15938 + 940369969152 * t) = 7969 + 470184984576 * t := T_even2 7969 470184984576 t
theorem jupper_step17 (t : Nat) : T (7969 + 470184984576 * t) = 11954 + 705277476864 * t := T_odd2 3984 235092492288 t
theorem jupper_step18 (t : Nat) : T (11954 + 705277476864 * t) = 5977 + 352638738432 * t := T_even2 5977 352638738432 t
theorem jupper_step19 (t : Nat) : T (5977 + 352638738432 * t) = 8966 + 528958107648 * t := T_odd2 2988 176319369216 t
theorem jupper_step20 (t : Nat) : T (8966 + 528958107648 * t) = 4483 + 264479053824 * t := T_even2 4483 264479053824 t
theorem jupper_step21 (t : Nat) : T (4483 + 264479053824 * t) = 6725 + 396718580736 * t := T_odd2 2241 132239526912 t
theorem jupper_step22 (t : Nat) : T (6725 + 396718580736 * t) = 10088 + 595077871104 * t := T_odd2 3362 198359290368 t
theorem jupper_step23 (t : Nat) : T (10088 + 595077871104 * t) = 5044 + 297538935552 * t := T_even2 5044 297538935552 t
theorem jupper_step24 (t : Nat) : T (5044 + 297538935552 * t) = 2522 + 148769467776 * t := T_even2 2522 148769467776 t
theorem jupper_step25 (t : Nat) : T (2522 + 148769467776 * t) = 1261 + 74384733888 * t := T_even2 1261 74384733888 t
theorem jupper_step26 (t : Nat) : T (1261 + 74384733888 * t) = 1892 + 111577100832 * t := T_odd2 630 37192366944 t
theorem jupper_step27 (t : Nat) : T (1892 + 111577100832 * t) = 946 + 55788550416 * t := T_even2 946 55788550416 t
theorem jupper_step28 (t : Nat) : T (946 + 55788550416 * t) = 473 + 27894275208 * t := T_even2 473 27894275208 t
theorem jupper_step29 (t : Nat) : T (473 + 27894275208 * t) = 710 + 41841412812 * t := T_odd2 236 13947137604 t
theorem jupper_step30 (t : Nat) : T (710 + 41841412812 * t) = 355 + 20920706406 * t := T_even2 355 20920706406 t
theorem jupper_step31 (t : Nat) : T (355 + 20920706406 * t) = 533 + 31381059609 * t := T_odd2 177 10460353203 t

theorem jupper_iter (t : Nat) : iter 32 (53063 + 3131031158784 * t) = 533 + 31381059609 * t := by
  show iter 32 (53063 + 3131031158784 * t) = 533 + 31381059609 * t
  show iter 31 (T (53063 + 3131031158784 * t)) = 533 + 31381059609 * t
  rw [jupper_step0]
  show iter 30 (T (79595 + 4696546738176 * t)) = 533 + 31381059609 * t
  rw [jupper_step1]
  show iter 29 (T (119393 + 7044820107264 * t)) = 533 + 31381059609 * t
  rw [jupper_step2]
  show iter 28 (T (179090 + 10567230160896 * t)) = 533 + 31381059609 * t
  rw [jupper_step3]
  show iter 27 (T (89545 + 5283615080448 * t)) = 533 + 31381059609 * t
  rw [jupper_step4]
  show iter 26 (T (134318 + 7925422620672 * t)) = 533 + 31381059609 * t
  rw [jupper_step5]
  show iter 25 (T (67159 + 3962711310336 * t)) = 533 + 31381059609 * t
  rw [jupper_step6]
  show iter 24 (T (100739 + 5944066965504 * t)) = 533 + 31381059609 * t
  rw [jupper_step7]
  show iter 23 (T (151109 + 8916100448256 * t)) = 533 + 31381059609 * t
  rw [jupper_step8]
  show iter 22 (T (226664 + 13374150672384 * t)) = 533 + 31381059609 * t
  rw [jupper_step9]
  show iter 21 (T (113332 + 6687075336192 * t)) = 533 + 31381059609 * t
  rw [jupper_step10]
  show iter 20 (T (56666 + 3343537668096 * t)) = 533 + 31381059609 * t
  rw [jupper_step11]
  show iter 19 (T (28333 + 1671768834048 * t)) = 533 + 31381059609 * t
  rw [jupper_step12]
  show iter 18 (T (42500 + 2507653251072 * t)) = 533 + 31381059609 * t
  rw [jupper_step13]
  show iter 17 (T (21250 + 1253826625536 * t)) = 533 + 31381059609 * t
  rw [jupper_step14]
  show iter 16 (T (10625 + 626913312768 * t)) = 533 + 31381059609 * t
  rw [jupper_step15]
  show iter 15 (T (15938 + 940369969152 * t)) = 533 + 31381059609 * t
  rw [jupper_step16]
  show iter 14 (T (7969 + 470184984576 * t)) = 533 + 31381059609 * t
  rw [jupper_step17]
  show iter 13 (T (11954 + 705277476864 * t)) = 533 + 31381059609 * t
  rw [jupper_step18]
  show iter 12 (T (5977 + 352638738432 * t)) = 533 + 31381059609 * t
  rw [jupper_step19]
  show iter 11 (T (8966 + 528958107648 * t)) = 533 + 31381059609 * t
  rw [jupper_step20]
  show iter 10 (T (4483 + 264479053824 * t)) = 533 + 31381059609 * t
  rw [jupper_step21]
  show iter 9 (T (6725 + 396718580736 * t)) = 533 + 31381059609 * t
  rw [jupper_step22]
  show iter 8 (T (10088 + 595077871104 * t)) = 533 + 31381059609 * t
  rw [jupper_step23]
  show iter 7 (T (5044 + 297538935552 * t)) = 533 + 31381059609 * t
  rw [jupper_step24]
  show iter 6 (T (2522 + 148769467776 * t)) = 533 + 31381059609 * t
  rw [jupper_step25]
  show iter 5 (T (1261 + 74384733888 * t)) = 533 + 31381059609 * t
  rw [jupper_step26]
  show iter 4 (T (1892 + 111577100832 * t)) = 533 + 31381059609 * t
  rw [jupper_step27]
  show iter 3 (T (946 + 55788550416 * t)) = 533 + 31381059609 * t
  rw [jupper_step28]
  show iter 2 (T (473 + 27894275208 * t)) = 533 + 31381059609 * t
  rw [jupper_step29]
  show iter 1 (T (710 + 41841412812 * t)) = 533 + 31381059609 * t
  rw [jupper_step30]
  show iter 0 (T (355 + 20920706406 * t)) = 533 + 31381059609 * t
  rw [jupper_step31]
  rfl

theorem iter29_B (t : Nat) : iter 29 (B t) = U t + 33 := by
  have h := b_iter t
  show iter 29 (82 + 4831838208 * t) = 533 + 31381059609 * t + 33
  rw [h]
  omega

theorem iter29_upper (t : Nat) : iter 29 (9 * B t - 1) = W t := by
  have h := upper_iter t
  have hstart : 9 * B t - 1 = 737 + 43486543872 * t := by
    show 9 * (82 + 4831838208 * t) - 1 = 737 + 43486543872 * t
    omega
  rw [hstart]
  exact h

theorem iter35_hupper (t : Nat) : iter 35 (9 * H t - 1) = U t := by
  have h := hupper_iter t
  have hstart : 9 * H t - 1 = 47231 + 2783138807808 * t := by
    show 9 * (64 * (82 + 4831838208 * t)) - 1 = 47231 + 2783138807808 * t
    omega
  rw [hstart]
  exact h

theorem iter32_jupper (t : Nat) : iter 32 (9 * J t - 1) = U t := by
  have h := jupper_iter t
  have hstart : 9 * J t - 1 = 53063 + 3131031158784 * t := by
    show 9 * (8 * (9 * (82 + 4831838208 * t) - 1)) - 1 =
      53063 + 3131031158784 * t
    omega
  rw [hstart]
  exact h

theorem contacts (t : Nat) :
    iter 29 (B t) = U t + 33 ∧ iter 29 (9 * B t - 1) = W t ∧
    iter 6 (H t) = B t ∧ iter 35 (9 * H t - 1) = U t ∧
    iter 3 (J t) = 9 * B t - 1 ∧ iter 32 (9 * J t - 1) = U t :=
  ⟨iter29_B t, iter29_upper t, iter6_H t, iter35_hupper t, iter3_J t,
    iter32_jupper t⟩

theorem invariant_iter {P : Nat → Prop}
    (inv : ∀ n, P n ↔ P (T n)) (k x : Nat) : P x ↔ P (iter k x) := by
  induction k generalizing x with
  | zero => exact Iff.rfl
  | succ k ih =>
      show P x ↔ P (iter k (T x))
      exact Iff.trans (inv x) (ih (x := T x))

/-- Q(H) is exactly the D33 obligation, for invariant P. -/
theorem qH_iff_d33 {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (t : Nat) :
    Q P (H t) ↔ D33 P t := by
  unfold Q D33
  have hH : P (H t) ↔ P (B t) := by
    have h := invariant_iter inv 6 (H t)
    rw [iter6_H] at h
    exact h
  have hB : P (B t) ↔ P (U t + 33) := by
    have h := invariant_iter inv 29 (B t)
    rw [iter29_B] at h
    exact h
  have hU : P (9 * H t - 1) ↔ P (U t) := by
    have h := invariant_iter inv 35 (9 * H t - 1)
    rw [iter35_hupper] at h
    exact h
  constructor
  · intro hq
    exact Iff.trans (Iff.symm (Iff.trans hH hB)) (Iff.trans hq hU)
  · intro hd
    exact Iff.trans (Iff.trans hH hB) (Iff.trans hd (Iff.symm hU))

/-- Q(J) is exactly the DW obligation, for invariant P. -/
theorem qJ_iff_dw {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (t : Nat) :
    Q P (J t) ↔ DW P t := by
  unfold Q DW
  have hJ : P (J t) ↔ P (9 * B t - 1) := by
    have h := invariant_iter inv 3 (J t)
    rw [iter3_J] at h
    exact h
  have hW : P (9 * B t - 1) ↔ P (W t) := by
    have h := invariant_iter inv 29 (9 * B t - 1)
    rw [iter29_upper] at h
    exact h
  have hU : P (9 * J t - 1) ↔ P (U t) := by
    have h := invariant_iter inv 32 (9 * J t - 1)
    rw [iter32_jupper] at h
    exact h
  constructor
  · intro hq
    exact Iff.trans (Iff.symm (Iff.trans hJ hW)) (Iff.trans hq hU)
  · intro hd
    exact Iff.trans (Iff.trans hJ hW) (Iff.trans hd (Iff.symm hU))

/-- Sole-loss consumer: if both helper comparisons would pay B through an
    explicit bridge, and B is not paid, at least one of D33/DW fails.
    The bridge and non-payment are hypotheses, not proved here. -/
theorem sole_loss {P : Nat → Prop} (inv : ∀ n, P n ↔ P (T n)) (t : Nat)
    {PaidB : Prop}
    (bridge : Q P (H t) → Q P (J t) → PaidB)
    (not_paid : ¬ PaidB) :
    ¬ D33 P t ∨ ¬ DW P t := by
  by_cases hd : D33 P t
  · right
    intro hw
    exact not_paid (bridge ((qH_iff_d33 inv t).mpr hd)
      ((qJ_iff_dw inv t).mpr hw))
  · left
    exact hd

/-- Conversely, both obligations together give both helper comparisons. -/
theorem both_helpers_of_obligations {P : Nat → Prop}
    (inv : ∀ n, P n ↔ P (T n)) (t : Nat)
    (hd : D33 P t) (hw : DW P t) :
    Q P (H t) ∧ Q P (J t) :=
  ⟨(qH_iff_d33 inv t).mpr hd, (qJ_iff_dw inv t).mpr hw⟩

#print axioms contacts
#print axioms qH_iff_d33
#print axioms qJ_iff_dw
#print axioms sole_loss

end OffRaySoleLoss
