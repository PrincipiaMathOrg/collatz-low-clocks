import Collatz.Community.Ledger.ThreeRow314BaseArmsCore

/-! # Row 314, own heights one, four and five: stopped-arm certificates with row-224 helpers only

Stated for any rank function with `LowOK` and `CallerOK` (see `ThreeRow314BaseArmsCore`); every
helper is a row-224 family `c0 + 2^A 3^e t` of fixed height below eight. Gates: 22, 16, 14. -/

namespace CollatzConjecture.ThreeRow314BaseArmsA

open TriplingNineStackedThree ThreeGradeLadder ThreeOriginalPrices ThreeRow314BaseArmsCore

set_option maxHeartbeats 8000000 in
theorem ownOne_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (82 + 576 * t)) :
    P (82 + 576 * t) ↔ P (9 * (82 + 576 * t) - 1) := by
  have hb := callerOne hc t
  have arm0 : P (82 + 576 * t) ↔ P (107 + 3^6 * t) := by
    have h := affine_run hp 6 82 (9 * t)
    rw [show shortcutStep^[6] 82 = 107 by decide +kernel, show oddc 6 82 = 4 by decide +kernel] at h
    have e1 : 82 + 2^6 * (9 * t) = 82 + 576 * t := by ring
    have e2 : 107 + 3^4 * (9 * t) = 107 + 3^6 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (82 + 576 * t) - 1) ↔ P (935 + 3^8 * t) := by
    have h := affine_run hp 6 737 (81 * t)
    rw [show shortcutStep^[6] 737 = 935 by decide +kernel, show oddc 6 737 = 4 by decide +kernel] at h
    have e1 : 737 + 2^6 * (81 * t) = 9 * (82 + 576 * t) - 1 := by norm_num <;> omega
    have e2 : 935 + 3^4 * (81 * t) = 935 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (107 + 3^6 * t) ↔ P (686441 + 3^14 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 169300) (A := 17) (e := 2) (K := 1179648) (t := t)
      (M1 := 107) (o1 := 4) (M2 := 686441) (o2 := 10) (x1 := 6) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (169300 + 1179648 * t) (by omega) (by omega); omega) below
  have g1 : P (686441 + 3^14 * t) ↔ P (18533843 + 3^17 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 48758356) (A := 22) (e := 4) (K := 339738624) (t := t)
      (M1 := 686441) (o1 := 10) (M2 := 18533843) (o2 := 11) (x1 := 14) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (48758356 + 339738624 * t) (by omega) (by omega) (by omega); omega) below
  have g2 : P (76271 + 3^12 * t) ↔ P (18533843 + 3^17 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 3949426900) (A := 22) (e := 8) (K := 27518828544) (t := t)
      (M1 := 76271) (o1 := 4) (M2 := 18533843) (o2 := 7) (x1 := 12) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (3949426900 + 27518828544 * t) (by omega) (by omega) (by omega); omega) below
  have g3 : P (76271 + 3^12 * t) ↔ P (686438 + 3^14 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 12189556) (A := 20) (e := 4) (K := 84934656) (t := t)
      (M1 := 76271) (o1 := 8) (M2 := 686438) (o2 := 8) (x1 := 12) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (12189556 + 84934656 * t) (by omega) (by omega) (by omega); omega) below
  have g4 : P (686438 + 3^14 * t) ↔ P (2059303 + 3^15 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 4160685844) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 686438) (o1 := 11) (M2 := 2059303) (o2 := 10) (x1 := 14) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (4160685844 + 28991029248 * t) (by omega) (by omega) (by omega); omega) below
  have g5 : P (2059303 + 3^15 * t) ↔ P (6177907 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 416538388) (A := 14) (e := 11) (K := 2902376448) (t := t)
      (M1 := 2059303) (o1 := 4) (M2 := 6177907) (o2 := 3) (x1 := 15) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (416538388 + 2902376448 * t) (by omega) (by omega) (by omega); omega) below
  have g6 : P (25424 + 3^11 * t) ↔ P (6177907 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 1040171284) (A := 28) (e := 3) (K := 7247757312) (t := t)
      (M1 := 25424) (o1 := 8) (M2 := 6177907) (o2 := 11) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (1040171284 + 7247757312 * t) (by omega) (by omega) (by omega); omega) below
  have g7 : P (76274 + 3^12 * t) ↔ P (25424 + 3^11 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 173365012) (A := 27) (e := 2) (K := 1207959552) (t := t)
      (M1 := 76274) (o1 := 10) (M2 := 25424) (o2 := 7) (x1 := 12) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (173365012 + 1207959552 * t) (by omega) (by omega); omega) below
  have g8 : P (76274 + 3^12 * t) ↔ P (6178078 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 86683348) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 76274) (o1 := 10) (M2 := 6178078) (o2 := 12) (x1 := 12) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (86683348 + 603979776 * t) (by omega) (by omega); omega) below
  have g9 : P (228824 + 3^13 * t) ↔ P (6178078 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 97518772) (A := 23) (e := 4) (K := 679477248) (t := t)
      (M1 := 228824) (o1 := 9) (M2 := 6178078) (o2 := 10) (x1 := 13) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (97518772 + 679477248 * t) (by omega) (by omega) (by omega); omega) below
  have g10 : P (25427 + 3^11 * t) ↔ P (228824 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 8126740) (A := 21) (e := 3) (K := 56623104) (t := t)
      (M1 := 25427) (o1 := 8) (M2 := 228824) (o2 := 8) (x1 := 11) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (8126740 + 56623104 * t) (by omega) (by omega) (by omega); omega) below
  have g11 : P (25427 + 3^11 * t) ↔ P (6178760 + 3^16 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 23144212) (A := 13) (e := 9) (K := 161243136) (t := t)
      (M1 := 25427) (o1 := 2) (M2 := 6178760) (o2 := 5) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (23144212 + 161243136 * t) (by omega) (by omega); omega) below
  have g12 : P (6178760 + 3^16 * t) ↔ P (18536273 + 3^17 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 37451327284) (A := 30) (e := 5) (K := 260919263232) (t := t)
      (M1 := 6178760) (o1 := 11) (M2 := 18536273) (o2 := 10) (x1 := 16) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (37451327284 + 260919263232 * t) (by omega) (by omega) (by omega); omega) below
  have g13 : P (686531 + 3^14 * t) ↔ P (18536273 + 3^17 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 4681415764) (A := 27) (e := 5) (K := 32614907904) (t := t)
      (M1 := 686531) (o1 := 9) (M2 := 18536273) (o2 := 10) (x1 := 14) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (4681415764 + 32614907904 * t) (by omega) (by omega) (by omega); omega) below
  have g14 : P (314 + 3^7 * t) ↔ P (686531 + 3^14 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 338644) (A := 18) (e := 2) (K := 2359296) (t := t)
      (M1 := 314) (o1 := 5) (M2 := 686531) (o2 := 10) (x1 := 7) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (338644 + 2359296 * t) (by omega) (by omega); omega) below
  have g15 : P (314 + 3^7 * t) ↔ P (75815 + 3^12 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 1972) (A := 9) (e := 3) (K := 13824) (t := t)
      (M1 := 314) (o1 := 4) (M2 := 75815) (o2 := 7) (x1 := 7) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (1972 + 13824 * t) (by omega) (by omega) (by omega); omega) below
  have g16 : P (75815 + 3^12 * t) ↔ P (227441 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 3101825332) (A := 28) (e := 4) (K := 21743271936) (t := t)
      (M1 := 75815) (o1 := 8) (M2 := 227441) (o2 := 7) (x1 := 12) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (3101825332 + 21743271936 * t) (by omega) (by omega) (by omega); omega) below
  have g17 : P (227441 + 3^13 * t) ↔ P (18422639 + 3^17 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 13958150932) (A := 27) (e := 6) (K := 97844723712) (t := t)
      (M1 := 227441) (o1 := 7) (M2 := 18422639) (o2 := 9) (x1 := 13) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (13958150932 + 97844723712 * t) (by omega) (by omega); omega) below
  have g18 : P (227447 + 3^13 * t) ↔ P (18422639 + 3^17 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 258484276) (A := 26) (e := 3) (K := 1811939328) (t := t)
      (M1 := 227447) (o1 := 10) (M2 := 18422639) (o2 := 12) (x1 := 13) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (258484276 + 1811939328 * t) (by omega) (by omega) (by omega); omega) below
  have g19 : P (104 + 3^6 * t) ↔ P (227447 + 3^13 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 21540628) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 104) (o1 := 4) (M2 := 227447) (o2 := 9) (x1 := 6) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (21540628 + 150994944 * t) (by omega) (by omega); omega) below
  have g20 : P (104 + 3^6 * t) ↔ P (2044777 + 3^15 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 84052) (A := 16) (e := 2) (K := 589824) (t := t)
      (M1 := 104) (o1 := 4) (M2 := 2044777) (o2 := 11) (x1 := 6) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (84052 + 589824 * t) (by omega) (by omega); omega) below
  have g21 : P (935 + 3^8 * t) ↔ P (2044777 + 3^15 * t) :=
    gate hp (b := 82 + 576 * t) (c0 := 2065667860) (A := 29) (e := 3) (K := 14495514624) (t := t)
      (M1 := 935) (o1 := 5) (M2 := 2044777) (o2 := 10) (x1 := 8) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (2065667860 + 14495514624 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3).trans g4).trans g5).trans g6.symm).trans g7.symm).trans g8).trans g9.symm).trans g10.symm).trans g11).trans g12).trans g13.symm).trans g14.symm).trans g15).trans g16).trans g17).trans g18.symm).trans g19.symm).trans g20).trans g21.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownFour_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (370 + 4608 * t)) :
    P (370 + 4608 * t) ↔ P (9 * (370 + 4608 * t) - 1) := by
  have hb := callerFour hc t
  have arm0 : P (370 + 4608 * t) ↔ P (59 + 3^6 * t) := by
    have h := affine_run hp 9 370 (9 * t)
    rw [show shortcutStep^[9] 370 = 59 by decide +kernel, show oddc 9 370 = 4 by decide +kernel] at h
    have e1 : 370 + 2^9 * (9 * t) = 370 + 4608 * t := by ring
    have e2 : 59 + 3^4 * (9 * t) = 59 + 3^6 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (370 + 4608 * t) - 1) ↔ P (527 + 3^8 * t) := by
    have h := affine_run hp 9 3329 (81 * t)
    rw [show shortcutStep^[9] 3329 = 527 by decide +kernel, show oddc 9 3329 = 4 by decide +kernel] at h
    have e1 : 3329 + 2^9 * (81 * t) = 9 * (370 + 4608 * t) - 1 := by norm_num <;> omega
    have e2 : 527 + 3^4 * (81 * t) = 527 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (59 + 3^6 * t) ↔ P (10388000 + 3^17 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 759124) (A := 20) (e := 2) (K := 9437184) (t := t)
      (M1 := 59) (o1 := 4) (M2 := 10388000) (o2 := 13) (x1 := 6) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (759124 + 9437184 * t) (by omega) (by omega); omega) below
  have g1 : P (10388000 + 3^17 * t) ↔ P (10387991 + 3^17 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 218627668) (A := 25) (e := 4) (K := 2717908992) (t := t)
      (M1 := 10388000) (o1 := 13) (M2 := 10387991) (o2 := 11) (x1 := 17) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (218627668 + 2717908992 * t) (by omega) (by omega) (by omega); omega) below
  have g2 : P (3462668 + 3^16 * t) ↔ P (10387991 + 3^17 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 17708841172) (A := 25) (e := 8) (K := 220150628352) (t := t)
      (M1 := 3462668) (o1 := 8) (M2 := 10387991) (o2 := 7) (x1 := 16) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (17708841172 + 220150628352 * t) (by omega) (by omega) (by omega); omega) below
  have g3 : P (3462668 + 3^16 * t) ↔ P (3462662 + 3^16 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 2623530772) (A := 27) (e := 5) (K := 32614907904) (t := t)
      (M1 := 3462668) (o1 := 11) (M2 := 3462662) (o2 := 9) (x1 := 16) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (2623530772 + 32614907904 * t) (by omega) (by omega) (by omega); omega) below
  have g4 : P (3462662 + 3^16 * t) ↔ P (384740 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 20988234964) (A := 30) (e := 5) (K := 260919263232) (t := t)
      (M1 := 3462662) (o1 := 11) (M2 := 384740) (o2 := 7) (x1 := 16) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (20988234964 + 260919263232 * t) (by omega) (by omega) (by omega); omega) below
  have g5 : P (384740 + 3^14 * t) ↔ P (128249 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 388669204) (A := 29) (e := 2) (K := 4831838208) (t := t)
      (M1 := 384740) (o1 := 12) (M2 := 128249) (o2 := 9) (x1 := 14) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (388669204 + 4831838208 * t) (by omega) (by omega); omega) below
  have g6 : P (128249 + 3^13 * t) ↔ P (1154189 + 3^15 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 6831892) (A := 20) (e := 4) (K := 84934656) (t := t)
      (M1 := 128249) (o1 := 9) (M2 := 1154189) (o2 := 9) (x1 := 13) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (6831892 + 84934656 * t) (by omega) (by omega); omega) below
  have g7 : P (1154189 + 3^15 * t) ↔ P (384724 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 194327380) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 1154189) (o1 := 13) (M2 := 384724) (o2 := 10) (x1 := 15) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (194327380 + 2415919104 * t) (by omega) (by omega); omega) below
  have g8 : P (4751 + 3^10 * t) ↔ P (384724 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 960724) (A := 14) (e := 6) (K := 11943936) (t := t)
      (M1 := 4751) (o1 := 4) (M2 := 384724) (o2 := 6) (x1 := 10) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (960724 + 11943936 * t) (by omega) (by omega) (by omega); omega) below
  have g9 : P (4751 + 3^10 * t) ↔ P (128222 + 3^13 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 24286996) (A := 25) (e := 2) (K := 301989888) (t := t)
      (M1 := 4751) (o1 := 8) (M2 := 128222) (o2 := 9) (x1 := 10) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (24286996 + 301989888 * t) (by omega) (by omega); omega) below
  have g10 : P (128222 + 3^13 * t) ↔ P (3461953 + 3^16 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 582887188) (A := 28) (e := 3) (K := 7247757312) (t := t)
      (M1 := 128222) (o1 := 10) (M2 := 3461953) (o2 := 11) (x1 := 13) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (582887188 + 7247757312 * t) (by omega) (by omega) (by omega); omega) below
  have g11 : P (1583 + 3^9 * t) ↔ P (3461953 + 3^16 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 30738196) (A := 19) (e := 6) (K := 382205952) (t := t)
      (M1 := 1583) (o1 := 3) (M2 := 3461953) (o2 := 8) (x1 := 9) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (30738196 + 382205952 * t) (by omega) (by omega) (by omega); omega) below
  have g12 : P (1583 + 3^9 * t) ↔ P (384158 + 3^14 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 757972) (A := 20) (e := 2) (K := 9437184) (t := t)
      (M1 := 1583) (o1 := 7) (M2 := 384158) (o2 := 10) (x1 := 9) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (757972 + 9437184 * t) (by omega) (by omega); omega) below
  have g13 : P (384158 + 3^14 * t) ↔ P (31116782 + 3^18 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 7858678132) (A := 27) (e := 6) (K := 97844723712) (t := t)
      (M1 := 384158) (o1 := 8) (M2 := 31116782) (o2 := 10) (x1 := 14) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (7858678132 + 97844723712 * t) (by omega) (by omega) (by omega); omega) below
  have g14 : P (10372261 + 3^17 * t) ↔ P (31116782 + 3^18 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 15717356020) (A := 28) (e := 6) (K := 195689447424) (t := t)
      (M1 := 10372261) (o1 := 11) (M2 := 31116782) (o2 := 10) (x1 := 17) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (15717356020 + 195689447424 * t) (by omega) (by omega) (by omega); omega) below
  have g15 : P (527 + 3^8 * t) ↔ P (10372261 + 3^17 * t) :=
    gate hp (b := 370 + 4608 * t) (c0 := 776165716) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 527) (o1 := 6) (M2 := 10372261) (o2 := 13) (x1 := 8) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (776165716 + 9663676416 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3).trans g4).trans g5).trans g6).trans g7).trans g8.symm).trans g9).trans g10).trans g11.symm).trans g12).trans g13).trans g14.symm).trans g15.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownFive_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (2674 + 9216 * t)) :
    P (2674 + 9216 * t) ↔ P (9 * (2674 + 9216 * t) - 1) := by
  have hb := callerFive hc t
  have arm0 : P (2674 + 9216 * t) ↔ P (1907 + 3^8 * t) := by
    have h := affine_run hp 10 2674 (9 * t)
    rw [show shortcutStep^[10] 2674 = 1907 by decide +kernel, show oddc 10 2674 = 6 by decide +kernel] at h
    have e1 : 2674 + 2^10 * (9 * t) = 2674 + 9216 * t := by ring
    have e2 : 1907 + 3^6 * (9 * t) = 1907 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (2674 + 9216 * t) - 1) ↔ P (17135 + 3^10 * t) := by
    have h := affine_run hp 10 24065 (81 * t)
    rw [show shortcutStep^[10] 24065 = 17135 by decide +kernel, show oddc 10 24065 = 6 by decide +kernel] at h
    have e1 : 24065 + 2^10 * (81 * t) = 9 * (2674 + 9216 * t) - 1 := by norm_num <;> omega
    have e2 : 17135 + 3^6 * (81 * t) = 17135 + 3^10 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (1907 + 3^8 * t) ↔ P (1012186475 + 3^20 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 701322580) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 1907) (o1 := 6) (M2 := 1012186475) (o2 := 16) (x1 := 8) (x2 := 20)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (701322580 + 2415919104 * t) (by omega) (by omega); omega) below
  have g1 : P (1012186475 + 3^20 * t) ↔ P (12496130 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 350661268) (A := 27) (e := 2) (K := 1207959552) (t := t)
      (M1 := 1012186475) (o1 := 18) (M2 := 12496130) (o2 := 12) (x1 := 20) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (350661268 + 1207959552 * t) (by omega) (by omega); omega) below
  have g2 : P (112465178 + 3^18 * t) ↔ P (12496130 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 9467855380) (A := 27) (e := 5) (K := 32614907904) (t := t)
      (M1 := 112465178) (o1 := 13) (M2 := 12496130) (o2 := 9) (x1 := 18) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (9467855380 + 32614907904 * t) (by omega) (by omega) (by omega); omega) below
  have g3 : P (1388461 + 3^14 * t) ↔ P (112465178 + 3^18 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 113614270228) (A := 29) (e := 6) (K := 391378894848) (t := t)
      (M1 := 1388461) (o1 := 8) (M2 := 112465178) (o2 := 10) (x1 := 14) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (113614270228 + 391378894848 * t) (by omega) (by omega) (by omega); omega) below
  have g4 : P (51425 + 3^11 * t) ↔ P (1388461 + 3^14 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 8415884116) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 51425) (o1 := 8) (M2 := 1388461) (o2 := 9) (x1 := 11) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (8415884116 + 28991029248 * t) (by omega) (by omega) (by omega); omega) below
  have g5 : P (51425 + 3^11 * t) ↔ P (12495401 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 43830100) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 51425) (o1 := 9) (M2 := 12495401) (o2 := 12) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (43830100 + 150994944 * t) (by omega) (by omega); omega) below
  have g6 : P (1388380 + 3^14 * t) ↔ P (12495401 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 1997009236) (A := 20) (e := 8) (K := 6879707136) (t := t)
      (M1 := 1388380) (o1 := 6) (M2 := 12495401) (o2 := 6) (x1 := 14) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (1997009236 + 6879707136 * t) (by omega) (by omega) (by omega); omega) below
  have g7 : P (5714 + 3^9 * t) ↔ P (1388380 + 3^14 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 701281108) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 5714) (o1 := 7) (M2 := 1388380) (o2 := 10) (x1 := 9) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (701281108 + 2415919104 * t) (by omega) (by omega); omega) below
  have g8 : P (5714 + 3^9 * t) ↔ P (462619 + 3^13 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 64180) (A := 13) (e := 3) (K := 221184) (t := t)
      (M1 := 5714) (o1 := 6) (M2 := 462619) (o2 := 8) (x1 := 9) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (64180 + 221184 * t) (by omega) (by omega) (by omega); omega) below
  have g9 : P (1904 + 3^8 * t) ↔ P (462619 + 3^13 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 701017876) (A := 28) (e := 2) (K := 2415919104) (t := t)
      (M1 := 1904) (o1 := 6) (M2 := 462619) (o2 := 9) (x1 := 8) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (701017876 + 2415919104 * t) (by omega) (by omega); omega) below
  have g10 : P (1904 + 3^8 * t) ↔ P (12490286 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 2738260) (A := 20) (e := 2) (K := 9437184) (t := t)
      (M1 := 1904) (o1 := 6) (M2 := 12490286) (o2 := 12) (x1 := 8) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (2738260 + 9437184 * t) (by omega) (by omega); omega) below
  have g11 : P (51401 + 3^11 * t) ↔ P (12490286 + 3^16 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 110899540) (A := 19) (e := 6) (K := 382205952) (t := t)
      (M1 := 51401) (o1 := 5) (M2 := 12490286) (o2 := 8) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (110899540 + 382205952 * t) (by omega) (by omega) (by omega); omega) below
  have g12 : P (51401 + 3^11 * t) ↔ P (37470946 + 3^17 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 3154483252) (A := 27) (e := 4) (K := 10871635968) (t := t)
      (M1 := 51401) (o1 := 7) (M2 := 37470946) (o2 := 11) (x1 := 11) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (3154483252 + 10871635968 * t) (by omega) (by omega) (by omega); omega) below
  have g13 : P (17135 + 3^10 * t) ↔ P (37470946 + 3^17 * t) :=
    gate hp (b := 2674 + 9216 * t) (c0 := 87624532) (A := 25) (e := 2) (K := 301989888) (t := t)
      (M1 := 17135) (o1 := 8) (M2 := 37470946) (o2 := 13) (x1 := 10) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (87624532 + 301989888 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3.symm).trans g4.symm).trans g5).trans g6.symm).trans g7.symm).trans g8).trans g9.symm).trans g10).trans g11.symm).trans g12).trans g13.symm).trans arm1.symm

#print axioms ownOne_stopped
#print axioms ownFour_stopped
#print axioms ownFive_stopped

end CollatzConjecture.ThreeRow314BaseArmsA
