/-!
Two-helper H/J comparison bridge (lean-99b99a314651),
specified by tcejvan19 in n-2a36a26214.  Bridge buyer
`B t = 82 + 9 * 2^29 * t` (the `h = 2^24 * t`, phase-82 line),
`U t = 9 * B t - 1`, helpers `H t = 64 * B t`, `J t = 8 * U t`,
shortcut step `T`.

Proved concretely: the contacts `T^6 (H t) = B t`,
`T^3 (J t) = U t`, `T^29 (U t) = 182 + 3^21 * t`, and
`T^35 (9 * H t - 1) = T^32 (9 * J t - 1) = 533 + 3^22 * t`;
admissibility (`0 <`, `% 9 = 1`) and residues mod 576 of both
helpers; `Q P (H t)` and `Q P (J t)` together imply `Q P (B t)`
for shortcut-invariant `P`, with abstract truth-assignment
sharpness showing neither helper comparison alone implies it
from the contact equalities.

Price layer is conditional exactly as delegated: the
equivalences `rank (H t) < rank (B t) ↔ Path old (previous (B t))
(H t) (9 * H t - 1)` (and the `J` analogue), the Live formula
`rank (B t) = 2 * previous (B t) + 1`, and `Below` are explicit
hypotheses, not proved here and not invented.  From them:
both helpers cheap iff both funded paths exist; Below plus both
cheap (equivalently both paths) gives `Q P (B t)`; and the
obstacle alternative: if `Q P (B t)` fails -- in particular if
exactly one arm satisfies `P` -- then either Below fails or
`max (rank (H t)) (rank (J t)) ≥ rank (B t)`.

Scope: no computation of `previous`/`rank`/`Path`, no Source or
seed-cylinder conclusion, and neither callback is discharged.
Collatz is not proved.
-/

namespace TwoHelperHJBridge

/-- Comparison statement at `x`: `P x ↔ P (9 * x - 1)`. -/
def Q (P : Nat → Prop) (x : Nat) : Prop :=
  P x ↔ P (9 * x - 1)

/-- Below at buyer `B` for price/rank `W`: every admissible
(`0 < c`, `c % 9 = 1`) helper strictly cheaper than `B` already
satisfies the comparison.  Explicit input, not proved here. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, 0 < c → c % 9 = 1 → W c < W B → Q P c

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iteration of the shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- `P` is invariant under one shortcut step. -/
def Invariant (P : Nat → Prop) : Prop :=
  ∀ x : Nat, P x ↔ P (T x)

/-- Bridge buyer on the phase-82 line, `h = 2^24 * t`. -/
def B (t : Nat) : Nat := 82 + 4831838208 * t

/-- Companion arm `9 * B t - 1`. -/
def U (t : Nat) : Nat := 9 * B t - 1

/-- First helper `64 * B t`. -/
def H (t : Nat) : Nat := 64 * B t

/-- Second helper `8 * U t`. -/
def J (t : Nat) : Nat := 8 * U t

theorem T_of_even {x y : Nat} (h : x = 2 * y) : T x = y := by
  unfold T
  rw [h, ite_eq_left (by omega)]
  omega

theorem T_of_odd {x y : Nat} (h : x = 2 * y + 1) : T x = 3 * y + 2 := by
  unfold T
  rw [h, ite_eq_right (by omega)]
  omega

theorem invariant_iterate {P : Nat → Prop} (hinv : Invariant P)
    (n x : Nat) : P x ↔ P (iter n x) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (hinv x).trans (ih (x := T x))

theorem contact_H (t : Nat) : iter 6 (H t) = B t := by
  show iter 5 (T (H t)) = B t
  rw [T_of_even (x := H t) (y := 32 * B t) (by unfold H; omega)]
  show iter 4 (T (32 * B t)) = B t
  rw [T_of_even (x := 32 * B t) (y := 16 * B t) (by omega)]
  show iter 3 (T (16 * B t)) = B t
  rw [T_of_even (x := 16 * B t) (y := 8 * B t) (by omega)]
  show iter 2 (T (8 * B t)) = B t
  rw [T_of_even (x := 8 * B t) (y := 4 * B t) (by omega)]
  show iter 1 (T (4 * B t)) = B t
  rw [T_of_even (x := 4 * B t) (y := 2 * B t) (by omega)]
  show T (2 * B t) = B t
  exact T_of_even (by omega)

theorem contact_J (t : Nat) : iter 3 (J t) = U t := by
  show iter 2 (T (J t)) = U t
  rw [T_of_even (x := J t) (y := 4 * U t) (by unfold J; omega)]
  show iter 1 (T (4 * U t)) = U t
  rw [T_of_even (x := 4 * U t) (y := 2 * U t) (by omega)]
  show T (2 * U t) = U t
  exact T_of_even (by omega)

theorem contact_U (t : Nat) : iter 29 (U t) = 182 + 10460353203 * t := by
  have hstart : (U t) = 737 + 43486543872 * t := by
    unfold U B; omega
  rw [hstart]
  show iter 28 (T (737 + 43486543872 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 737 + 43486543872 * t) (y := 368 + 21743271936 * t) (by omega)]
  have hconv0 : 3 * (368 + 21743271936 * t) + 2 = 1106 + 65229815808 * t := by omega
  rw [hconv0]
  show iter 27 (T (1106 + 65229815808 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 1106 + 65229815808 * t) (y := 553 + 32614907904 * t) (by omega)]
  show iter 26 (T (553 + 32614907904 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 553 + 32614907904 * t) (y := 276 + 16307453952 * t) (by omega)]
  have hconv2 : 3 * (276 + 16307453952 * t) + 2 = 830 + 48922361856 * t := by omega
  rw [hconv2]
  show iter 25 (T (830 + 48922361856 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 830 + 48922361856 * t) (y := 415 + 24461180928 * t) (by omega)]
  show iter 24 (T (415 + 24461180928 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 415 + 24461180928 * t) (y := 207 + 12230590464 * t) (by omega)]
  have hconv4 : 3 * (207 + 12230590464 * t) + 2 = 623 + 36691771392 * t := by omega
  rw [hconv4]
  show iter 23 (T (623 + 36691771392 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 623 + 36691771392 * t) (y := 311 + 18345885696 * t) (by omega)]
  have hconv5 : 3 * (311 + 18345885696 * t) + 2 = 935 + 55037657088 * t := by omega
  rw [hconv5]
  show iter 22 (T (935 + 55037657088 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 935 + 55037657088 * t) (y := 467 + 27518828544 * t) (by omega)]
  have hconv6 : 3 * (467 + 27518828544 * t) + 2 = 1403 + 82556485632 * t := by omega
  rw [hconv6]
  show iter 21 (T (1403 + 82556485632 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 1403 + 82556485632 * t) (y := 701 + 41278242816 * t) (by omega)]
  have hconv7 : 3 * (701 + 41278242816 * t) + 2 = 2105 + 123834728448 * t := by omega
  rw [hconv7]
  show iter 20 (T (2105 + 123834728448 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 2105 + 123834728448 * t) (y := 1052 + 61917364224 * t) (by omega)]
  have hconv8 : 3 * (1052 + 61917364224 * t) + 2 = 3158 + 185752092672 * t := by omega
  rw [hconv8]
  show iter 19 (T (3158 + 185752092672 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 3158 + 185752092672 * t) (y := 1579 + 92876046336 * t) (by omega)]
  show iter 18 (T (1579 + 92876046336 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 1579 + 92876046336 * t) (y := 789 + 46438023168 * t) (by omega)]
  have hconv10 : 3 * (789 + 46438023168 * t) + 2 = 2369 + 139314069504 * t := by omega
  rw [hconv10]
  show iter 17 (T (2369 + 139314069504 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 2369 + 139314069504 * t) (y := 1184 + 69657034752 * t) (by omega)]
  have hconv11 : 3 * (1184 + 69657034752 * t) + 2 = 3554 + 208971104256 * t := by omega
  rw [hconv11]
  show iter 16 (T (3554 + 208971104256 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 3554 + 208971104256 * t) (y := 1777 + 104485552128 * t) (by omega)]
  show iter 15 (T (1777 + 104485552128 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 1777 + 104485552128 * t) (y := 888 + 52242776064 * t) (by omega)]
  have hconv13 : 3 * (888 + 52242776064 * t) + 2 = 2666 + 156728328192 * t := by omega
  rw [hconv13]
  show iter 14 (T (2666 + 156728328192 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 2666 + 156728328192 * t) (y := 1333 + 78364164096 * t) (by omega)]
  show iter 13 (T (1333 + 78364164096 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 1333 + 78364164096 * t) (y := 666 + 39182082048 * t) (by omega)]
  have hconv15 : 3 * (666 + 39182082048 * t) + 2 = 2000 + 117546246144 * t := by omega
  rw [hconv15]
  show iter 12 (T (2000 + 117546246144 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 2000 + 117546246144 * t) (y := 1000 + 58773123072 * t) (by omega)]
  show iter 11 (T (1000 + 58773123072 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 1000 + 58773123072 * t) (y := 500 + 29386561536 * t) (by omega)]
  show iter 10 (T (500 + 29386561536 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 500 + 29386561536 * t) (y := 250 + 14693280768 * t) (by omega)]
  show iter 9 (T (250 + 14693280768 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 250 + 14693280768 * t) (y := 125 + 7346640384 * t) (by omega)]
  show iter 8 (T (125 + 7346640384 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 125 + 7346640384 * t) (y := 62 + 3673320192 * t) (by omega)]
  have hconv20 : 3 * (62 + 3673320192 * t) + 2 = 188 + 11019960576 * t := by omega
  rw [hconv20]
  show iter 7 (T (188 + 11019960576 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 188 + 11019960576 * t) (y := 94 + 5509980288 * t) (by omega)]
  show iter 6 (T (94 + 5509980288 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 94 + 5509980288 * t) (y := 47 + 2754990144 * t) (by omega)]
  show iter 5 (T (47 + 2754990144 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 47 + 2754990144 * t) (y := 23 + 1377495072 * t) (by omega)]
  have hconv23 : 3 * (23 + 1377495072 * t) + 2 = 71 + 4132485216 * t := by omega
  rw [hconv23]
  show iter 4 (T (71 + 4132485216 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 71 + 4132485216 * t) (y := 35 + 2066242608 * t) (by omega)]
  have hconv24 : 3 * (35 + 2066242608 * t) + 2 = 107 + 6198727824 * t := by omega
  rw [hconv24]
  show iter 3 (T (107 + 6198727824 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 107 + 6198727824 * t) (y := 53 + 3099363912 * t) (by omega)]
  have hconv25 : 3 * (53 + 3099363912 * t) + 2 = 161 + 9298091736 * t := by omega
  rw [hconv25]
  show iter 2 (T (161 + 9298091736 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 161 + 9298091736 * t) (y := 80 + 4649045868 * t) (by omega)]
  have hconv26 : 3 * (80 + 4649045868 * t) + 2 = 242 + 13947137604 * t := by omega
  rw [hconv26]
  show iter 1 (T (242 + 13947137604 * t)) = 182 + 10460353203 * t
  rw [T_of_even (x := 242 + 13947137604 * t) (y := 121 + 6973568802 * t) (by omega)]
  show iter 0 (T (121 + 6973568802 * t)) = 182 + 10460353203 * t
  rw [T_of_odd (x := 121 + 6973568802 * t) (y := 60 + 3486784401 * t) (by omega)]
  have hconv28 : 3 * (60 + 3486784401 * t) + 2 = 182 + 10460353203 * t := by omega
  rw [hconv28]
  rfl

theorem contact_H_upper (t : Nat) : iter 35 (9 * H t - 1) = 533 + 31381059609 * t := by
  have hstart : (9 * H t - 1) = 47231 + 2783138807808 * t := by
    unfold H B; omega
  rw [hstart]
  show iter 34 (T (47231 + 2783138807808 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 47231 + 2783138807808 * t) (y := 23615 + 1391569403904 * t) (by omega)]
  have hconv0 : 3 * (23615 + 1391569403904 * t) + 2 = 70847 + 4174708211712 * t := by omega
  rw [hconv0]
  show iter 33 (T (70847 + 4174708211712 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 70847 + 4174708211712 * t) (y := 35423 + 2087354105856 * t) (by omega)]
  have hconv1 : 3 * (35423 + 2087354105856 * t) + 2 = 106271 + 6262062317568 * t := by omega
  rw [hconv1]
  show iter 32 (T (106271 + 6262062317568 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 106271 + 6262062317568 * t) (y := 53135 + 3131031158784 * t) (by omega)]
  have hconv2 : 3 * (53135 + 3131031158784 * t) + 2 = 159407 + 9393093476352 * t := by omega
  rw [hconv2]
  show iter 31 (T (159407 + 9393093476352 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 159407 + 9393093476352 * t) (y := 79703 + 4696546738176 * t) (by omega)]
  have hconv3 : 3 * (79703 + 4696546738176 * t) + 2 = 239111 + 14089640214528 * t := by omega
  rw [hconv3]
  show iter 30 (T (239111 + 14089640214528 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 239111 + 14089640214528 * t) (y := 119555 + 7044820107264 * t) (by omega)]
  have hconv4 : 3 * (119555 + 7044820107264 * t) + 2 = 358667 + 21134460321792 * t := by omega
  rw [hconv4]
  show iter 29 (T (358667 + 21134460321792 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 358667 + 21134460321792 * t) (y := 179333 + 10567230160896 * t) (by omega)]
  have hconv5 : 3 * (179333 + 10567230160896 * t) + 2 = 538001 + 31701690482688 * t := by omega
  rw [hconv5]
  show iter 28 (T (538001 + 31701690482688 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 538001 + 31701690482688 * t) (y := 269000 + 15850845241344 * t) (by omega)]
  have hconv6 : 3 * (269000 + 15850845241344 * t) + 2 = 807002 + 47552535724032 * t := by omega
  rw [hconv6]
  show iter 27 (T (807002 + 47552535724032 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 807002 + 47552535724032 * t) (y := 403501 + 23776267862016 * t) (by omega)]
  show iter 26 (T (403501 + 23776267862016 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 403501 + 23776267862016 * t) (y := 201750 + 11888133931008 * t) (by omega)]
  have hconv8 : 3 * (201750 + 11888133931008 * t) + 2 = 605252 + 35664401793024 * t := by omega
  rw [hconv8]
  show iter 25 (T (605252 + 35664401793024 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 605252 + 35664401793024 * t) (y := 302626 + 17832200896512 * t) (by omega)]
  show iter 24 (T (302626 + 17832200896512 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 302626 + 17832200896512 * t) (y := 151313 + 8916100448256 * t) (by omega)]
  show iter 23 (T (151313 + 8916100448256 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 151313 + 8916100448256 * t) (y := 75656 + 4458050224128 * t) (by omega)]
  have hconv11 : 3 * (75656 + 4458050224128 * t) + 2 = 226970 + 13374150672384 * t := by omega
  rw [hconv11]
  show iter 22 (T (226970 + 13374150672384 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 226970 + 13374150672384 * t) (y := 113485 + 6687075336192 * t) (by omega)]
  show iter 21 (T (113485 + 6687075336192 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 113485 + 6687075336192 * t) (y := 56742 + 3343537668096 * t) (by omega)]
  have hconv13 : 3 * (56742 + 3343537668096 * t) + 2 = 170228 + 10030613004288 * t := by omega
  rw [hconv13]
  show iter 20 (T (170228 + 10030613004288 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 170228 + 10030613004288 * t) (y := 85114 + 5015306502144 * t) (by omega)]
  show iter 19 (T (85114 + 5015306502144 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 85114 + 5015306502144 * t) (y := 42557 + 2507653251072 * t) (by omega)]
  show iter 18 (T (42557 + 2507653251072 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 42557 + 2507653251072 * t) (y := 21278 + 1253826625536 * t) (by omega)]
  have hconv16 : 3 * (21278 + 1253826625536 * t) + 2 = 63836 + 3761479876608 * t := by omega
  rw [hconv16]
  show iter 17 (T (63836 + 3761479876608 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 63836 + 3761479876608 * t) (y := 31918 + 1880739938304 * t) (by omega)]
  show iter 16 (T (31918 + 1880739938304 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 31918 + 1880739938304 * t) (y := 15959 + 940369969152 * t) (by omega)]
  show iter 15 (T (15959 + 940369969152 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 15959 + 940369969152 * t) (y := 7979 + 470184984576 * t) (by omega)]
  have hconv19 : 3 * (7979 + 470184984576 * t) + 2 = 23939 + 1410554953728 * t := by omega
  rw [hconv19]
  show iter 14 (T (23939 + 1410554953728 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 23939 + 1410554953728 * t) (y := 11969 + 705277476864 * t) (by omega)]
  have hconv20 : 3 * (11969 + 705277476864 * t) + 2 = 35909 + 2115832430592 * t := by omega
  rw [hconv20]
  show iter 13 (T (35909 + 2115832430592 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 35909 + 2115832430592 * t) (y := 17954 + 1057916215296 * t) (by omega)]
  have hconv21 : 3 * (17954 + 1057916215296 * t) + 2 = 53864 + 3173748645888 * t := by omega
  rw [hconv21]
  show iter 12 (T (53864 + 3173748645888 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 53864 + 3173748645888 * t) (y := 26932 + 1586874322944 * t) (by omega)]
  show iter 11 (T (26932 + 1586874322944 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 26932 + 1586874322944 * t) (y := 13466 + 793437161472 * t) (by omega)]
  show iter 10 (T (13466 + 793437161472 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 13466 + 793437161472 * t) (y := 6733 + 396718580736 * t) (by omega)]
  show iter 9 (T (6733 + 396718580736 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 6733 + 396718580736 * t) (y := 3366 + 198359290368 * t) (by omega)]
  have hconv25 : 3 * (3366 + 198359290368 * t) + 2 = 10100 + 595077871104 * t := by omega
  rw [hconv25]
  show iter 8 (T (10100 + 595077871104 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 10100 + 595077871104 * t) (y := 5050 + 297538935552 * t) (by omega)]
  show iter 7 (T (5050 + 297538935552 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 5050 + 297538935552 * t) (y := 2525 + 148769467776 * t) (by omega)]
  show iter 6 (T (2525 + 148769467776 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 2525 + 148769467776 * t) (y := 1262 + 74384733888 * t) (by omega)]
  have hconv28 : 3 * (1262 + 74384733888 * t) + 2 = 3788 + 223154201664 * t := by omega
  rw [hconv28]
  show iter 5 (T (3788 + 223154201664 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 3788 + 223154201664 * t) (y := 1894 + 111577100832 * t) (by omega)]
  show iter 4 (T (1894 + 111577100832 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 1894 + 111577100832 * t) (y := 947 + 55788550416 * t) (by omega)]
  show iter 3 (T (947 + 55788550416 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 947 + 55788550416 * t) (y := 473 + 27894275208 * t) (by omega)]
  have hconv31 : 3 * (473 + 27894275208 * t) + 2 = 1421 + 83682825624 * t := by omega
  rw [hconv31]
  show iter 2 (T (1421 + 83682825624 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 1421 + 83682825624 * t) (y := 710 + 41841412812 * t) (by omega)]
  have hconv32 : 3 * (710 + 41841412812 * t) + 2 = 2132 + 125524238436 * t := by omega
  rw [hconv32]
  show iter 1 (T (2132 + 125524238436 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 2132 + 125524238436 * t) (y := 1066 + 62762119218 * t) (by omega)]
  show iter 0 (T (1066 + 62762119218 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 1066 + 62762119218 * t) (y := 533 + 31381059609 * t) (by omega)]
  rfl

theorem contact_J_upper (t : Nat) : iter 32 (9 * J t - 1) = 533 + 31381059609 * t := by
  have hstart : (9 * J t - 1) = 53063 + 3131031158784 * t := by
    unfold J U B; omega
  rw [hstart]
  show iter 31 (T (53063 + 3131031158784 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 53063 + 3131031158784 * t) (y := 26531 + 1565515579392 * t) (by omega)]
  have hconv0 : 3 * (26531 + 1565515579392 * t) + 2 = 79595 + 4696546738176 * t := by omega
  rw [hconv0]
  show iter 30 (T (79595 + 4696546738176 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 79595 + 4696546738176 * t) (y := 39797 + 2348273369088 * t) (by omega)]
  have hconv1 : 3 * (39797 + 2348273369088 * t) + 2 = 119393 + 7044820107264 * t := by omega
  rw [hconv1]
  show iter 29 (T (119393 + 7044820107264 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 119393 + 7044820107264 * t) (y := 59696 + 3522410053632 * t) (by omega)]
  have hconv2 : 3 * (59696 + 3522410053632 * t) + 2 = 179090 + 10567230160896 * t := by omega
  rw [hconv2]
  show iter 28 (T (179090 + 10567230160896 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 179090 + 10567230160896 * t) (y := 89545 + 5283615080448 * t) (by omega)]
  show iter 27 (T (89545 + 5283615080448 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 89545 + 5283615080448 * t) (y := 44772 + 2641807540224 * t) (by omega)]
  have hconv4 : 3 * (44772 + 2641807540224 * t) + 2 = 134318 + 7925422620672 * t := by omega
  rw [hconv4]
  show iter 26 (T (134318 + 7925422620672 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 134318 + 7925422620672 * t) (y := 67159 + 3962711310336 * t) (by omega)]
  show iter 25 (T (67159 + 3962711310336 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 67159 + 3962711310336 * t) (y := 33579 + 1981355655168 * t) (by omega)]
  have hconv6 : 3 * (33579 + 1981355655168 * t) + 2 = 100739 + 5944066965504 * t := by omega
  rw [hconv6]
  show iter 24 (T (100739 + 5944066965504 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 100739 + 5944066965504 * t) (y := 50369 + 2972033482752 * t) (by omega)]
  have hconv7 : 3 * (50369 + 2972033482752 * t) + 2 = 151109 + 8916100448256 * t := by omega
  rw [hconv7]
  show iter 23 (T (151109 + 8916100448256 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 151109 + 8916100448256 * t) (y := 75554 + 4458050224128 * t) (by omega)]
  have hconv8 : 3 * (75554 + 4458050224128 * t) + 2 = 226664 + 13374150672384 * t := by omega
  rw [hconv8]
  show iter 22 (T (226664 + 13374150672384 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 226664 + 13374150672384 * t) (y := 113332 + 6687075336192 * t) (by omega)]
  show iter 21 (T (113332 + 6687075336192 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 113332 + 6687075336192 * t) (y := 56666 + 3343537668096 * t) (by omega)]
  show iter 20 (T (56666 + 3343537668096 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 56666 + 3343537668096 * t) (y := 28333 + 1671768834048 * t) (by omega)]
  show iter 19 (T (28333 + 1671768834048 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 28333 + 1671768834048 * t) (y := 14166 + 835884417024 * t) (by omega)]
  have hconv12 : 3 * (14166 + 835884417024 * t) + 2 = 42500 + 2507653251072 * t := by omega
  rw [hconv12]
  show iter 18 (T (42500 + 2507653251072 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 42500 + 2507653251072 * t) (y := 21250 + 1253826625536 * t) (by omega)]
  show iter 17 (T (21250 + 1253826625536 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 21250 + 1253826625536 * t) (y := 10625 + 626913312768 * t) (by omega)]
  show iter 16 (T (10625 + 626913312768 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 10625 + 626913312768 * t) (y := 5312 + 313456656384 * t) (by omega)]
  have hconv15 : 3 * (5312 + 313456656384 * t) + 2 = 15938 + 940369969152 * t := by omega
  rw [hconv15]
  show iter 15 (T (15938 + 940369969152 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 15938 + 940369969152 * t) (y := 7969 + 470184984576 * t) (by omega)]
  show iter 14 (T (7969 + 470184984576 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 7969 + 470184984576 * t) (y := 3984 + 235092492288 * t) (by omega)]
  have hconv17 : 3 * (3984 + 235092492288 * t) + 2 = 11954 + 705277476864 * t := by omega
  rw [hconv17]
  show iter 13 (T (11954 + 705277476864 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 11954 + 705277476864 * t) (y := 5977 + 352638738432 * t) (by omega)]
  show iter 12 (T (5977 + 352638738432 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 5977 + 352638738432 * t) (y := 2988 + 176319369216 * t) (by omega)]
  have hconv19 : 3 * (2988 + 176319369216 * t) + 2 = 8966 + 528958107648 * t := by omega
  rw [hconv19]
  show iter 11 (T (8966 + 528958107648 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 8966 + 528958107648 * t) (y := 4483 + 264479053824 * t) (by omega)]
  show iter 10 (T (4483 + 264479053824 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 4483 + 264479053824 * t) (y := 2241 + 132239526912 * t) (by omega)]
  have hconv21 : 3 * (2241 + 132239526912 * t) + 2 = 6725 + 396718580736 * t := by omega
  rw [hconv21]
  show iter 9 (T (6725 + 396718580736 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 6725 + 396718580736 * t) (y := 3362 + 198359290368 * t) (by omega)]
  have hconv22 : 3 * (3362 + 198359290368 * t) + 2 = 10088 + 595077871104 * t := by omega
  rw [hconv22]
  show iter 8 (T (10088 + 595077871104 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 10088 + 595077871104 * t) (y := 5044 + 297538935552 * t) (by omega)]
  show iter 7 (T (5044 + 297538935552 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 5044 + 297538935552 * t) (y := 2522 + 148769467776 * t) (by omega)]
  show iter 6 (T (2522 + 148769467776 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 2522 + 148769467776 * t) (y := 1261 + 74384733888 * t) (by omega)]
  show iter 5 (T (1261 + 74384733888 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 1261 + 74384733888 * t) (y := 630 + 37192366944 * t) (by omega)]
  have hconv26 : 3 * (630 + 37192366944 * t) + 2 = 1892 + 111577100832 * t := by omega
  rw [hconv26]
  show iter 4 (T (1892 + 111577100832 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 1892 + 111577100832 * t) (y := 946 + 55788550416 * t) (by omega)]
  show iter 3 (T (946 + 55788550416 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 946 + 55788550416 * t) (y := 473 + 27894275208 * t) (by omega)]
  show iter 2 (T (473 + 27894275208 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 473 + 27894275208 * t) (y := 236 + 13947137604 * t) (by omega)]
  have hconv29 : 3 * (236 + 13947137604 * t) + 2 = 710 + 41841412812 * t := by omega
  rw [hconv29]
  show iter 1 (T (710 + 41841412812 * t)) = 533 + 31381059609 * t
  rw [T_of_even (x := 710 + 41841412812 * t) (y := 355 + 20920706406 * t) (by omega)]
  show iter 0 (T (355 + 20920706406 * t)) = 533 + 31381059609 * t
  rw [T_of_odd (x := 355 + 20920706406 * t) (y := 177 + 10460353203 * t) (by omega)]
  have hconv31 : 3 * (177 + 10460353203 * t) + 2 = 533 + 31381059609 * t := by omega
  rw [hconv31]
  rfl

theorem contact_U_pow (t : Nat) :
    iter 29 (U t) = 182 + 3 ^ 21 * t := by
  have h : (3 : Nat) ^ 21 = 10460353203 := by decide
  rw [contact_U, h]

theorem contact_upper_pow (t : Nat) :
    iter 35 (9 * H t - 1) = 533 + 3 ^ 22 * t ∧
    iter 32 (9 * J t - 1) = 533 + 3 ^ 22 * t := by
  have h : (3 : Nat) ^ 22 = 31381059609 := by decide
  constructor
  · rw [contact_H_upper, h]
  · rw [contact_J_upper, h]

theorem residues (t : Nat) :
    B t % 576 = 82 ∧ H t % 576 = 64 ∧ J t % 576 = 136 := by
  simp only [B, U, H, J]; omega

theorem admissible_H (t : Nat) : 0 < H t ∧ H t % 9 = 1 := by
  unfold H B; omega

theorem admissible_J (t : Nat) : 0 < J t ∧ J t % 9 = 1 := by
  unfold J U B; omega

/-- Both helper comparisons together give the buyer comparison.
Chain: `P (B t) ↔ P (H t)` (contact `T^6 H = B`),
`Q P (H t)`, the common upper contact
`T^35 (9H-1) = T^32 (9J-1)`, `Q P (J t)` backwards, and
`P (J t) ↔ P (U t)` (contact `T^3 J = U`). -/
theorem q_of_qH_qJ {P : Nat → Prop} (hinv : Invariant P) (t : Nat)
    (hH : Q P (H t)) (hJ : Q P (J t)) : Q P (B t) := by
  have eB : P (B t) ↔ P (H t) := by
    rw [← contact_H t]; exact (invariant_iterate hinv 6 (H t)).symm
  have eUpper : P (9 * H t - 1) ↔ P (9 * J t - 1) := by
    have h1 := invariant_iterate hinv 35 (9 * H t - 1)
    have h2 := invariant_iterate hinv 32 (9 * J t - 1)
    rw [contact_H_upper t] at h1
    rw [contact_J_upper t] at h2
    exact h1.trans h2.symm
  have eU : P (J t) ↔ P (U t) := by
    rw [← contact_J t]; exact invariant_iterate hinv 3 (J t)
  show P (B t) ↔ P (9 * B t - 1)
  exact eB.trans (hH.trans (eUpper.trans (hJ.symm.trans eU)))

/-- Sharpness, abstract form: from the contact equalities alone
(`pH ↔ pB`, `pJ ↔ pU`, `pH' ↔ pJ'`), the `H` comparison
`pH ↔ pH'` does not imply `pB ↔ pU`.  This is a truth-assignment
countermodel to the abstract implication, not a concrete
shortcut-invariant `P` on the bridge line. -/
theorem qH_alone_not_imply :
    ¬ ∀ pB pU pH pH' pJ pJ' : Prop,
      (pH ↔ pB) → (pJ ↔ pU) → (pH' ↔ pJ') → (pH ↔ pH') →
      (pB ↔ pU) := by
  intro h
  have := h True False True True False True
    Iff.rfl Iff.rfl Iff.rfl Iff.rfl
  exact this.mp trivial

/-- Sharpness, abstract form: the `J` comparison alone likewise
does not imply `pB ↔ pU` from the contact equalities. -/
theorem qJ_alone_not_imply :
    ¬ ∀ pB pU pH pH' pJ pJ' : Prop,
      (pH ↔ pB) → (pJ ↔ pU) → (pH' ↔ pJ') → (pJ ↔ pJ') →
      (pB ↔ pU) := by
  intro h
  have := h True False True False False False
    Iff.rfl Iff.rfl Iff.rfl Iff.rfl
  exact this.mp trivial

/-- Price equivalence, conditional on the delegated
`Path`/`rank` characterisations as explicit hypotheses:
both helpers are strictly cheaper than the buyer iff both
funded paths at budget `previous (B t)` exist.  The Live formula
is carried as an explicit hypothesis; it is not consumed by
this equivalence. -/
theorem both_cheap_iff_both_path
    (rank previous : Nat → Nat)
    (Path : Nat → Nat → Nat → Nat → Prop) (old t : Nat)
    (_hlive : rank (B t) = 2 * previous (B t) + 1)
    (hH : rank (H t) < rank (B t) ↔
      Path old (previous (B t)) (H t) (9 * H t - 1))
    (hJ : rank (J t) < rank (B t) ↔
      Path old (previous (B t)) (J t) (9 * J t - 1)) :
    (rank (H t) < rank (B t) ∧ rank (J t) < rank (B t)) ↔
      (Path old (previous (B t)) (H t) (9 * H t - 1) ∧
       Path old (previous (B t)) (J t) (9 * J t - 1)) :=
  and_congr hH hJ

/-- Below plus both helpers strictly cheaper gives `Q P (B t)`:
Below purchases both admissible helpers, and
`q_of_qH_qJ` combines them. -/
theorem q_of_below_both_cheap {P : Nat → Prop} (rank : Nat → Nat)
    (hinv : Invariant P) (t : Nat)
    (hBelow : Below rank P (B t))
    (hcheapH : rank (H t) < rank (B t))
    (hcheapJ : rank (J t) < rank (B t)) : Q P (B t) := by
  have hH : Q P (H t) :=
    hBelow (H t) (admissible_H t).1 (admissible_H t).2 hcheapH
  have hJ : Q P (J t) :=
    hBelow (J t) (admissible_J t).1 (admissible_J t).2 hcheapJ
  exact q_of_qH_qJ hinv t hH hJ

/-- Below plus both funded paths (via the explicit price
characterisations) gives `Q P (B t)`. -/
theorem q_of_below_both_path {P : Nat → Prop}
    (rank previous : Nat → Nat)
    (Path : Nat → Nat → Nat → Nat → Prop) (old t : Nat)
    (hinv : Invariant P)
    (hlive : rank (B t) = 2 * previous (B t) + 1)
    (hH : rank (H t) < rank (B t) ↔
      Path old (previous (B t)) (H t) (9 * H t - 1))
    (hJ : rank (J t) < rank (B t) ↔
      Path old (previous (B t)) (J t) (9 * J t - 1))
    (hBelow : Below rank P (B t))
    (hpathH : Path old (previous (B t)) (H t) (9 * H t - 1))
    (hpathJ : Path old (previous (B t)) (J t) (9 * J t - 1)) :
    Q P (B t) := by
  have hboth := (both_cheap_iff_both_path rank previous Path old t
    hlive hH hJ).mpr ⟨hpathH, hpathJ⟩
  exact q_of_below_both_cheap rank hinv t hBelow hboth.1 hboth.2

/-- Obstacle alternative: if the buyer comparison fails, then
either Below fails at the buyer or at least one helper is not
strictly cheaper, in the `max` form of n-2a36a26214. -/
theorem obstacle_of_not_q {P : Nat → Prop} (rank : Nat → Nat)
    (hinv : Invariant P) (t : Nat) (hnotQ : ¬ Q P (B t)) :
    ¬ Below rank P (B t) ∨
      max (rank (H t)) (rank (J t)) ≥ rank (B t) := by
  by_cases hBelow : Below rank P (B t)
  · right
    rcases Nat.lt_or_ge (max (rank (H t)) (rank (J t))) (rank (B t))
      with hlt | hge
    · exfalso
      apply hnotQ
      apply q_of_below_both_cheap rank hinv t hBelow
      · omega
      · omega
    · exact hge
  · exact Or.inl hBelow

/-- Exactly-one-arm form: if exactly one of `P (B t)`, `P (U t)`
holds (e.g. `P` = reaches one and exactly one arm reaches),
the same obstacle alternative holds. -/
theorem obstacle_exactly_one {P : Nat → Prop} (rank : Nat → Nat)
    (hinv : Invariant P) (t : Nat)
    (hone : (P (B t) ∧ ¬ P (U t)) ∨ (¬ P (B t) ∧ P (U t))) :
    ¬ Below rank P (B t) ∨
      max (rank (H t)) (rank (J t)) ≥ rank (B t) := by
  apply obstacle_of_not_q rank hinv t
  intro hQ
  rcases hone with ⟨hB, hU⟩ | ⟨hB, hU⟩
  · exact hU (hQ.mp hB)
  · exact hB (hQ.mpr hU)

/-- A strictly cheaper admissible helper whose comparison fails
refutes Below at the buyer: the inherited-failure horn of the
obstacle in n-2a36a26214. -/
theorem below_fails_of_cheap_not_q {P : Nat → Prop}
    (rank : Nat → Nat) (t c : Nat)
    (hc0 : 0 < c) (hc9 : c % 9 = 1)
    (hcheap : rank c < rank (B t)) (hnotQ : ¬ Q P c) :
    ¬ Below rank P (B t) :=
  fun hBelow => hnotQ (hBelow c hc0 hc9 hcheap)

#print axioms contact_H
#print axioms contact_J
#print axioms contact_U
#print axioms contact_H_upper
#print axioms contact_J_upper
#print axioms q_of_qH_qJ
#print axioms qH_alone_not_imply
#print axioms qJ_alone_not_imply
#print axioms both_cheap_iff_both_path
#print axioms q_of_below_both_cheap
#print axioms q_of_below_both_path
#print axioms obstacle_of_not_q
#print axioms obstacle_exactly_one
#print axioms below_fails_of_cheap_not_q

end TwoHelperHJBridge
