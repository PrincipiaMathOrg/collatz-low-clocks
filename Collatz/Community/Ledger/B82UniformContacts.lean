/-!
# B82 uniform contacts and residues; callback core explicit

Standalone formalization for the family `B = 82 + 9*2^29*t`
(`Bf t = 82 + 4831838208*t`), `H = 64*B`, `U = 9*B-1`, `J = 8*U`,
and `T` the shortcut step (`x/2` if even, `(3*x+1)/2` if odd),
from tcejvan19's `n-4db2f94394` as regenerated in `n-46e16f6a28`.

Proved for all `t`: residues `B%576=82`, `B%9=1`, `H%576=64`,
`J%576=136`; contacts `T^6 H = B` (all-even chain), `T^3 J = U`,
and `T^35 (9*H-1) = T^32 (9*J-1) = 533 + 3^22*t`. Uniformity is by
constant parity patterns (slope `v2` equals depth: 35 for `9*H-1`
with 18 odd steps, 32 for `9*J-1` with 16 odd steps); the exact
slope identities are `slope_id35`/`slope_id32` below. Each orbit
step is a separate small theorem proved by `omega` from the
explicit affine form `a + b*t` (all slopes even, parity constant).
Iterates are written as nested applications of `T` (no
iterate notation is used).

The callback core `Residual (2^24*t) or Discounted (B t)`
(`CallbackCore`) and the field statuses (`FieldsHyp`, abstract
predicate: no field semantics from `n-4db2f94394` are formalized
here) remain explicit hypotheses. No row-314 callback is
discharged by this file alone.
-/

namespace CollatzConjecture.B82UniformContacts

/-- Shortcut step: halve when even, else `(3*x+1)/2`. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The B82 family member at parameter `t`: `82 + 9*2^29*t`. -/
def Bf (t : Nat) : Nat := 82 + 4831838208 * t

/-- `H = 64*B`. -/
def Hf (t : Nat) : Nat := 64 * Bf t

/-- `U = 9*B - 1`. -/
def Uf (t : Nat) : Nat := 9 * Bf t - 1

/-- `J = 8*U`. -/
def Jf (t : Nat) : Nat := 8 * Uf t

/-- The family slope is `9*2^29`. -/
theorem Bf_form (t : Nat) : Bf t = 82 + 9 * 2 ^ 29 * t := rfl

/-- Endpoint slope `3^22` as a numeral. -/
theorem pow22 : (3 : Nat) ^ 22 = 31381059609 := by decide

/-- `B(t) % 576 = 82`. -/
theorem b_mod576 (t : Nat) : Bf t % 576 = 82 := by unfold Bf; omega

/-- `B(t) % 9 = 1`. -/
theorem b_mod9 (t : Nat) : Bf t % 9 = 1 := by unfold Bf; omega

/-- `H(t) % 576 = 64`. -/
theorem h_mod576 (t : Nat) : Hf t % 576 = 64 := by unfold Hf Bf; omega

/-- `J(t) % 576 = 136`. -/
theorem j_mod576 (t : Nat) : Jf t % 576 = 136 := by unfold Jf Uf Bf; omega

/-- Slope identity for the `9*H-1` arm: `3^18 * slope = 3^22 * 2^35`. -/
theorem slope_id35 : 3 ^ 18 * (576 * 4831838208) = 3 ^ 22 * 2 ^ 35 := by decide

/-- Slope identity for the `9*J-1` arm: `3^16 * slope = 3^22 * 2^32`. -/
theorem slope_id32 : 3 ^ 16 * (648 * 4831838208) = 3 ^ 22 * 2 ^ 32 := by decide

/-- Steps of `T^6 (64*B) = B` (all even). -/
theorem s6_00 (t : Nat) :
    T (5248 + 309237645312 * t) = 2624 + 154618822656 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s6_01 (t : Nat) :
    T (2624 + 154618822656 * t) = 1312 + 77309411328 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s6_02 (t : Nat) :
    T (1312 + 77309411328 * t) = 656 + 38654705664 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s6_03 (t : Nat) :
    T (656 + 38654705664 * t) = 328 + 19327352832 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s6_04 (t : Nat) :
    T (328 + 19327352832 * t) = 164 + 9663676416 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s6_05 (t : Nat) :
    T (164 + 9663676416 * t) = 82 + 4831838208 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem contact6_num (t : Nat) : T (T (T (T (T (T (5248 + 309237645312 * t)))))) = 82 + 4831838208 * t := by
  rw [s6_00, s6_01, s6_02, s6_03, s6_04, s6_05]

/-- Steps of `T^3 (8*U) = U` (all even). -/
theorem s3_00 (t : Nat) :
    T (5896 + 347892350976 * t) = 2948 + 173946175488 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s3_01 (t : Nat) :
    T (2948 + 173946175488 * t) = 1474 + 86973087744 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s3_02 (t : Nat) :
    T (1474 + 86973087744 * t) = 737 + 43486543872 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem contact3_num (t : Nat) : T (T (T (5896 + 347892350976 * t))) = 737 + 43486543872 * t := by
  rw [s3_00, s3_01, s3_02]

/-- Steps of `T^35 (9*H-1)`; pattern `OOOOOOOEOEEOEOEEOEEOOOEEEOEEOEEOOEE` (18 odd). -/
theorem s35_00 (t : Nat) :
    T (47231 + 2783138807808 * t) = 70847 + 4174708211712 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_01 (t : Nat) :
    T (70847 + 4174708211712 * t) = 106271 + 6262062317568 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_02 (t : Nat) :
    T (106271 + 6262062317568 * t) = 159407 + 9393093476352 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_03 (t : Nat) :
    T (159407 + 9393093476352 * t) = 239111 + 14089640214528 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_04 (t : Nat) :
    T (239111 + 14089640214528 * t) = 358667 + 21134460321792 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_05 (t : Nat) :
    T (358667 + 21134460321792 * t) = 538001 + 31701690482688 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_06 (t : Nat) :
    T (538001 + 31701690482688 * t) = 807002 + 47552535724032 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_07 (t : Nat) :
    T (807002 + 47552535724032 * t) = 403501 + 23776267862016 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_08 (t : Nat) :
    T (403501 + 23776267862016 * t) = 605252 + 35664401793024 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_09 (t : Nat) :
    T (605252 + 35664401793024 * t) = 302626 + 17832200896512 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_10 (t : Nat) :
    T (302626 + 17832200896512 * t) = 151313 + 8916100448256 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_11 (t : Nat) :
    T (151313 + 8916100448256 * t) = 226970 + 13374150672384 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_12 (t : Nat) :
    T (226970 + 13374150672384 * t) = 113485 + 6687075336192 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_13 (t : Nat) :
    T (113485 + 6687075336192 * t) = 170228 + 10030613004288 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_14 (t : Nat) :
    T (170228 + 10030613004288 * t) = 85114 + 5015306502144 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_15 (t : Nat) :
    T (85114 + 5015306502144 * t) = 42557 + 2507653251072 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_16 (t : Nat) :
    T (42557 + 2507653251072 * t) = 63836 + 3761479876608 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_17 (t : Nat) :
    T (63836 + 3761479876608 * t) = 31918 + 1880739938304 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_18 (t : Nat) :
    T (31918 + 1880739938304 * t) = 15959 + 940369969152 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_19 (t : Nat) :
    T (15959 + 940369969152 * t) = 23939 + 1410554953728 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_20 (t : Nat) :
    T (23939 + 1410554953728 * t) = 35909 + 2115832430592 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_21 (t : Nat) :
    T (35909 + 2115832430592 * t) = 53864 + 3173748645888 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_22 (t : Nat) :
    T (53864 + 3173748645888 * t) = 26932 + 1586874322944 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_23 (t : Nat) :
    T (26932 + 1586874322944 * t) = 13466 + 793437161472 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_24 (t : Nat) :
    T (13466 + 793437161472 * t) = 6733 + 396718580736 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_25 (t : Nat) :
    T (6733 + 396718580736 * t) = 10100 + 595077871104 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_26 (t : Nat) :
    T (10100 + 595077871104 * t) = 5050 + 297538935552 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_27 (t : Nat) :
    T (5050 + 297538935552 * t) = 2525 + 148769467776 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_28 (t : Nat) :
    T (2525 + 148769467776 * t) = 3788 + 223154201664 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_29 (t : Nat) :
    T (3788 + 223154201664 * t) = 1894 + 111577100832 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_30 (t : Nat) :
    T (1894 + 111577100832 * t) = 947 + 55788550416 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_31 (t : Nat) :
    T (947 + 55788550416 * t) = 1421 + 83682825624 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_32 (t : Nat) :
    T (1421 + 83682825624 * t) = 2132 + 125524238436 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s35_33 (t : Nat) :
    T (2132 + 125524238436 * t) = 1066 + 62762119218 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s35_34 (t : Nat) :
    T (1066 + 62762119218 * t) = 533 + 31381059609 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem contact35_num (t : Nat) : T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (47231 + 2783138807808 * t))))))))))))))))))))))))))))))))))) = 533 + 31381059609 * t := by
  rw [s35_00, s35_01, s35_02, s35_03, s35_04, s35_05, s35_06, s35_07, s35_08, s35_09, s35_10, s35_11, s35_12, s35_13, s35_14, s35_15, s35_16, s35_17, s35_18, s35_19, s35_20, s35_21, s35_22, s35_23, s35_24, s35_25, s35_26, s35_27, s35_28, s35_29, s35_30, s35_31, s35_32, s35_33, s35_34]

/-- Steps of `T^32 (9*J-1)`; pattern `OOOEOEOOOEEEOEEOEOEOEOOEEEOEEOEO` (16 odd). -/
theorem s32_00 (t : Nat) :
    T (53063 + 3131031158784 * t) = 79595 + 4696546738176 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_01 (t : Nat) :
    T (79595 + 4696546738176 * t) = 119393 + 7044820107264 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_02 (t : Nat) :
    T (119393 + 7044820107264 * t) = 179090 + 10567230160896 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_03 (t : Nat) :
    T (179090 + 10567230160896 * t) = 89545 + 5283615080448 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_04 (t : Nat) :
    T (89545 + 5283615080448 * t) = 134318 + 7925422620672 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_05 (t : Nat) :
    T (134318 + 7925422620672 * t) = 67159 + 3962711310336 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_06 (t : Nat) :
    T (67159 + 3962711310336 * t) = 100739 + 5944066965504 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_07 (t : Nat) :
    T (100739 + 5944066965504 * t) = 151109 + 8916100448256 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_08 (t : Nat) :
    T (151109 + 8916100448256 * t) = 226664 + 13374150672384 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_09 (t : Nat) :
    T (226664 + 13374150672384 * t) = 113332 + 6687075336192 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_10 (t : Nat) :
    T (113332 + 6687075336192 * t) = 56666 + 3343537668096 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_11 (t : Nat) :
    T (56666 + 3343537668096 * t) = 28333 + 1671768834048 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_12 (t : Nat) :
    T (28333 + 1671768834048 * t) = 42500 + 2507653251072 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_13 (t : Nat) :
    T (42500 + 2507653251072 * t) = 21250 + 1253826625536 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_14 (t : Nat) :
    T (21250 + 1253826625536 * t) = 10625 + 626913312768 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_15 (t : Nat) :
    T (10625 + 626913312768 * t) = 15938 + 940369969152 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_16 (t : Nat) :
    T (15938 + 940369969152 * t) = 7969 + 470184984576 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_17 (t : Nat) :
    T (7969 + 470184984576 * t) = 11954 + 705277476864 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_18 (t : Nat) :
    T (11954 + 705277476864 * t) = 5977 + 352638738432 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_19 (t : Nat) :
    T (5977 + 352638738432 * t) = 8966 + 528958107648 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_20 (t : Nat) :
    T (8966 + 528958107648 * t) = 4483 + 264479053824 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_21 (t : Nat) :
    T (4483 + 264479053824 * t) = 6725 + 396718580736 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_22 (t : Nat) :
    T (6725 + 396718580736 * t) = 10088 + 595077871104 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_23 (t : Nat) :
    T (10088 + 595077871104 * t) = 5044 + 297538935552 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_24 (t : Nat) :
    T (5044 + 297538935552 * t) = 2522 + 148769467776 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_25 (t : Nat) :
    T (2522 + 148769467776 * t) = 1261 + 74384733888 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_26 (t : Nat) :
    T (1261 + 74384733888 * t) = 1892 + 111577100832 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_27 (t : Nat) :
    T (1892 + 111577100832 * t) = 946 + 55788550416 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_28 (t : Nat) :
    T (946 + 55788550416 * t) = 473 + 27894275208 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_29 (t : Nat) :
    T (473 + 27894275208 * t) = 710 + 41841412812 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem s32_30 (t : Nat) :
    T (710 + 41841412812 * t) = 355 + 20920706406 * t := by
  unfold T
  rw [if_pos (by omega)]
  omega

theorem s32_31 (t : Nat) :
    T (355 + 20920706406 * t) = 533 + 31381059609 * t := by
  unfold T
  rw [if_neg (by omega)]
  omega

theorem contact32_num (t : Nat) : T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (53063 + 3131031158784 * t)))))))))))))))))))))))))))))))) = 533 + 31381059609 * t := by
  rw [s32_00, s32_01, s32_02, s32_03, s32_04, s32_05, s32_06, s32_07, s32_08, s32_09, s32_10, s32_11, s32_12, s32_13, s32_14, s32_15, s32_16, s32_17, s32_18, s32_19, s32_20, s32_21, s32_22, s32_23, s32_24, s32_25, s32_26, s32_27, s32_28, s32_29, s32_30, s32_31]

/-- `T^6 (H t) = B t`. -/
theorem contact6 (t : Nat) : T (T (T (T (T (T (Hf t)))))) = Bf t := by
  have hx : Hf t = 5248 + 309237645312 * t := by unfold Hf Bf; omega
  rw [hx]
  exact contact6_num t

/-- `T^3 (J t) = U t`. -/
theorem contact3 (t : Nat) : T (T (T (Jf t))) = Uf t := by
  have hx : Jf t = 5896 + 347892350976 * t := by unfold Jf Uf Bf; omega
  have hu : Uf t = 737 + 43486543872 * t := by unfold Uf Bf; omega
  rw [hx, hu]
  exact contact3_num t

/-- `T^35 (9*H t - 1) = 533 + 3^22*t`. -/
theorem contact35 (t : Nat) : T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Hf t - 1))))))))))))))))))))))))))))))))))) = 533 + 3 ^ 22 * t := by
  have hx : 9 * Hf t - 1 = 47231 + 2783138807808 * t := by
    unfold Hf Bf; omega
  rw [hx, pow22]
  exact contact35_num t

/-- `T^32 (9*J t - 1) = 533 + 3^22*t`. -/
theorem contact32 (t : Nat) : T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Jf t - 1)))))))))))))))))))))))))))))))) = 533 + 3 ^ 22 * t := by
  have hx : 9 * Jf t - 1 = 53063 + 3131031158784 * t := by
    unfold Jf Uf Bf; omega
  rw [hx, pow22]
  exact contact32_num t

theorem residues_and_contacts (t : Nat) :
    Bf t % 576 = 82 ∧ Bf t % 9 = 1 ∧ Hf t % 576 = 64 ∧ Jf t % 576 = 136 ∧
    T (T (T (T (T (T (Hf t)))))) = Bf t ∧ T (T (T (Jf t))) = Uf t ∧
    T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Hf t - 1))))))))))))))))))))))))))))))))))) = 533 + 3 ^ 22 * t ∧
    T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Jf t - 1)))))))))))))))))))))))))))))))) = 533 + 3 ^ 22 * t :=
  ⟨b_mod576 t, b_mod9 t, h_mod576 t, j_mod576 t,
   contact6 t, contact3 t, contact35 t, contact32 t⟩

/-- Callback core, kept explicit and open (`n-4db2f94394`):
`Residual (2^24*t)` or `Discounted (B t)` for every `t`. -/
structure CallbackCore (Residual Discounted : Nat → Prop) : Prop where
  core : ∀ t : Nat, Residual (2 ^ 24 * t) ∨ Discounted (Bf t)

/-- Field statuses (`n-4db2f94394`), kept explicit and open as an
abstract predicate; no field semantics are formalized here. -/
structure FieldsHyp (Status : Nat → Prop) : Prop where
  all_t : ∀ t : Nat, Status t

/-- Contacts and residues, composed with the explicit callback-core
and field-status hypotheses at parameter `t`. Composing with a
hypothesis does not discharge it. -/
theorem contacts_with_callback {Residual Discounted Status : Nat → Prop}
    (h : CallbackCore Residual Discounted) (hf : FieldsHyp Status)
    (t : Nat) :
    (Bf t % 576 = 82 ∧ Bf t % 9 = 1 ∧ Hf t % 576 = 64 ∧ Jf t % 576 = 136 ∧
    T (T (T (T (T (T (Hf t)))))) = Bf t ∧ T (T (T (Jf t))) = Uf t ∧
    T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Hf t - 1))))))))))))))))))))))))))))))))))) = 533 + 3 ^ 22 * t ∧
    T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (T (9 * Jf t - 1)))))))))))))))))))))))))))))))) = 533 + 3 ^ 22 * t) ∧
    (Residual (2 ^ 24 * t) ∨ Discounted (Bf t)) ∧ Status t :=
  ⟨residues_and_contacts t, h.core t, hf.all_t t⟩

end CollatzConjecture.B82UniformContacts
