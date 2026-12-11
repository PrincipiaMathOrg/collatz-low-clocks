import Collatz.Community.Ledger.ThreeRow314BaseArmsCore

/-! # Row 314, own height three, own two with companion six or five, and the special class

Stopped-arm certificates with row-224 helpers only, for any rank function with `LowOK` and
`CallerOK`. Classes `1522 + 2304 t`, `946 + 4608 t`, `2098 + 2304 t` (off `6010930 mod 9437184`)
and `6010930 + 9437184 t`. Gates: 20, 13, 22, 3. -/

namespace CollatzConjecture.ThreeRow314BaseArmsB

open TriplingNineStackedThree ThreeGradeLadder ThreeOriginalPrices ThreeRow314BaseArmsCore

set_option maxHeartbeats 8000000 in
theorem ownThree_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (1522 + 2304 * t)) :
    P (1522 + 2304 * t) ↔ P (9 * (1522 + 2304 * t) - 1) := by
  have hb := callerThree hc t
  have arm0 : P (1522 + 2304 * t) ↔ P (1448 + 3^7 * t) := by
    have h := affine_run hp 8 1522 (9 * t)
    rw [show shortcutStep^[8] 1522 = 1448 by decide +kernel, show oddc 8 1522 = 5 by decide +kernel] at h
    have e1 : 1522 + 2^8 * (9 * t) = 1522 + 2304 * t := by ring
    have e2 : 1448 + 3^5 * (9 * t) = 1448 + 3^7 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (1522 + 2304 * t) - 1) ↔ P (13004 + 3^9 * t) := by
    have h := affine_run hp 8 13697 (81 * t)
    rw [show shortcutStep^[8] 13697 = 13004 by decide +kernel, show oddc 8 13697 = 5 by decide +kernel] at h
    have e1 : 13697 + 2^8 * (81 * t) = 9 * (1522 + 2304 * t) - 1 := by norm_num <;> omega
    have e2 : 13004 + 3^5 * (81 * t) = 13004 + 3^9 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (1448 + 3^7 * t) ↔ P (85346081 + 3^17 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 3118420) (A := 19) (e := 2) (K := 4718592) (t := t)
      (M1 := 1448) (o1 := 5) (M2 := 85346081) (o2 := 13) (x1 := 7) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (3118420 + 4718592 * t) (by omega) (by omega); omega) below
  have g1 : P (85346081 + 3^17 * t) ↔ P (9482897 + 3^15 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 57478720276) (A := 30) (e := 4) (K := 86973087744) (t := t)
      (M1 := 85346081) (o1 := 13) (M2 := 9482897) (o2 := 9) (x1 := 17) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (57478720276 + 86973087744 * t) (by omega) (by omega) (by omega); omega) below
  have g2 : P (28448702 + 3^16 * t) ↔ P (9482897 + 3^15 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 9579786580) (A := 29) (e := 3) (K := 14495514624) (t := t)
      (M1 := 28448702) (o1 := 13) (M2 := 9482897) (o2 := 10) (x1 := 16) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (9579786580 + 14495514624 * t) (by omega) (by omega) (by omega); omega) below
  have g3 : P (9482903 + 3^15 * t) ↔ P (28448702 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 9579790612) (A := 29) (e := 3) (K := 14495514624) (t := t)
      (M1 := 9482903) (o1 := 12) (M2 := 28448702) (o2 := 11) (x1 := 15) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (9579790612 + 14495514624 * t) (by omega) (by omega) (by omega); omega) below
  have g4 : P (117073 + 3^11 * t) ↔ P (9482903 + 3^15 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 1197474004) (A := 26) (e := 3) (K := 1811939328) (t := t)
      (M1 := 117073) (o1 := 8) (M2 := 9482903) (o2 := 10) (x1 := 11) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (1197474004 + 1811939328 * t) (by omega) (by omega) (by omega); omega) below
  have g5 : P (117073 + 3^11 * t) ↔ P (28448720 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 224526484) (A := 22) (e := 4) (K := 339738624) (t := t)
      (M1 := 117073) (o1 := 7) (M2 := 28448720) (o2 := 10) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (224526484 + 339738624 * t) (by omega) (by omega) (by omega); omega) below
  have g6 : P (117074 + 3^11 * t) ↔ P (28448720 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 798316372) (A := 27) (e := 2) (K := 1207959552) (t := t)
      (M1 := 117074) (o1 := 9) (M2 := 28448720) (o2 := 12) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (798316372 + 1207959552 * t) (by omega) (by omega); omega) below
  have g7 : P (117074 + 3^11 * t) ↔ P (28448941 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 3330100) (A := 8) (e := 9) (K := 5038848) (t := t)
      (M1 := 117074) (o1 := 2) (M2 := 28448941) (o2 := 5) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (3330100 + 5038848 * t) (by omega) (by omega) (by omega); omega) below
  have g8 : P (1053668 + 3^13 * t) ↔ P (28448941 + 3^16 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 1197483796) (A := 26) (e := 3) (K := 1811939328) (t := t)
      (M1 := 1053668) (o1 := 10) (M2 := 28448941) (o2 := 11) (x1 := 13) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (1197483796 + 1811939328 * t) (by omega) (by omega) (by omega); omega) below
  have g9 : P (1053668 + 3^13 * t) ↔ P (3161003 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 19159799572) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 1053668) (o1 := 10) (M2 := 3161003) (o2 := 9) (x1 := 13) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (19159799572 + 28991029248 * t) (by omega) (by omega) (by omega); omega) below
  have g10 : P (13009 + 3^9 * t) ↔ P (3161003 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 18710740) (A := 20) (e := 3) (K := 28311552) (t := t)
      (M1 := 13009) (o1 := 6) (M2 := 3161003) (o2 := 9) (x1 := 9) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (18710740 + 28311552 * t) (by omega) (by omega) (by omega); omega) below
  have g11 : P (13009 + 3^9 * t) ↔ P (3161180 + 3^14 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 299388628) (A := 24) (e := 3) (K := 452984832) (t := t)
      (M1 := 13009) (o1 := 6) (M2 := 3161180) (o2 := 9) (x1 := 9) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (299388628 + 452984832 * t) (by omega) (by omega) (by omega); omega) below
  have g12 : P (3161180 + 3^14 * t) ↔ P (351242 + 3^12 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6386953492) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 3161180) (o1 := 12) (M2 := 351242) (o2 := 8) (x1 := 14) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (6386953492 + 9663676416 * t) (by omega) (by omega); omega) below
  have g13 : P (351242 + 3^12 * t) ↔ P (9483517 + 3^15 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 19160826580) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 351242) (o1 := 9) (M2 := 9483517) (o2 := 10) (x1 := 12) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (19160826580 + 28991029248 * t) (by omega) (by omega) (by omega); omega) below
  have g14 : P (9483517 + 3^15 * t) ↔ P (256054916 + 3^18 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 798367636) (A := 27) (e := 2) (K := 1207959552) (t := t)
      (M1 := 9483517) (o1 := 13) (M2 := 256054916) (o2 := 14) (x1 := 15) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (798367636 + 1207959552 * t) (by omega) (by omega); omega) below
  have g15 : P (4337 + 3^8 * t) ↔ P (256054916 + 3^18 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 6386941108) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 4337) (o1 := 6) (M2 := 256054916) (o2 := 14) (x1 := 8) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (6386941108 + 9663676416 * t) (by omega) (by omega); omega) below
  have g16 : P (4337 + 3^8 * t) ↔ P (1053314 + 3^13 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 36532) (A := 11) (e := 3) (K := 55296) (t := t)
      (M1 := 4337) (o1 := 5) (M2 := 1053314) (o2 := 8) (x1 := 8) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (36532 + 55296 * t) (by omega) (by omega) (by omega); omega) below
  have g17 : P (1053314 + 3^13 * t) ↔ P (255955292 + 3^18 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 2394171028) (A := 27) (e := 3) (K := 3623878656) (t := t)
      (M1 := 1053314) (o1 := 10) (M2 := 255955292) (o2 := 13) (x1 := 13) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (2394171028 + 3623878656 * t) (by omega) (by omega); omega) below
  have g18 : P (9479828 + 3^15 * t) ↔ P (255955292 + 3^18 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 4040163604) (A := 23) (e := 6) (K := 6115295232) (t := t)
      (M1 := 9479828) (o1 := 9) (M2 := 255955292) (o2 := 10) (x1 := 15) (x2 := 18)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (4040163604 + 6115295232 * t) (by omega) (by omega); omega) below
  have g19 : P (13004 + 3^9 * t) ↔ P (9479828 + 3^15 * t) :=
    gate hp (b := 1522 + 2304 * t) (c0 := 399028564) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 13004) (o1 := 7) (M2 := 9479828) (o2 := 11) (x1 := 9) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (399028564 + 603979776 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3.symm).trans g4.symm).trans g5).trans g6.symm).trans g7).trans g8.symm).trans g9).trans g10.symm).trans g11).trans g12).trans g13).trans g14).trans g15.symm).trans g16).trans g17).trans g18.symm).trans g19.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownTwoSix_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (946 + 4608 * t)) :
    P (946 + 4608 * t) ↔ P (9 * (946 + 4608 * t) - 1) := by
  have hb := callerTwoSix hc t
  have arm0 : P (946 + 4608 * t) ↔ P (50 + 3^5 * t) := by
    have h := affine_run hp 9 946 (9 * t)
    rw [show shortcutStep^[9] 946 = 50 by decide +kernel, show oddc 9 946 = 3 by decide +kernel] at h
    have e1 : 946 + 2^9 * (9 * t) = 946 + 4608 * t := by ring
    have e2 : 50 + 3^3 * (9 * t) = 50 + 3^5 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (946 + 4608 * t) - 1) ↔ P (449 + 3^7 * t) := by
    have h := affine_run hp 9 8513 (81 * t)
    rw [show shortcutStep^[9] 8513 = 449 by decide +kernel, show oddc 9 8513 = 3 by decide +kernel] at h
    have e1 : 8513 + 2^9 * (81 * t) = 9 * (946 + 4608 * t) - 1 := by norm_num <;> omega
    have e2 : 449 + 3^3 * (81 * t) = 449 + 3^7 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (50 + 3^5 * t) ↔ P (1346 + 3^8 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 2836) (A := 9) (e := 3) (K := 13824) (t := t)
      (M1 := 50) (o1 := 2) (M2 := 1346) (o2 := 3) (x1 := 5) (x2 := 8)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (2836 + 13824 * t) (by omega) (by omega); omega) below
  have g1 : P (1346 + 3^8 * t) ↔ P (8831101 + 3^16 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 23232628) (A := 22) (e := 3) (K := 113246208) (t := t)
      (M1 := 1346) (o1 := 5) (M2 := 8831101) (o2 := 11) (x1 := 8) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (23232628 + 113246208 * t) (by omega) (by omega) (by omega); omega) below
  have g2 : P (8831101 + 3^16 * t) ↔ P (8831099 + 3^16 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 22582114516) (A := 24) (e := 8) (K := 110075314176) (t := t)
      (M1 := 8831101) (o1 := 8) (M2 := 8831099) (o2 := 6) (x1 := 16) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (22582114516 + 110075314176 * t) (by omega) (by omega) (by omega); omega) below
  have g3 : P (8831099 + 3^16 * t) ↔ P (8831098 + 3^16 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 1982517364) (A := 30) (e := 2) (K := 9663676416) (t := t)
      (M1 := 8831099) (o1 := 14) (M2 := 8831098) (o2 := 12) (x1 := 16) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (1982517364 + 9663676416 * t) (by omega) (by omega); omega) below
  have g4 : P (109028 + 3^12 * t) ↔ P (8831098 + 3^16 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 743444020) (A := 27) (e := 3) (K := 3623878656) (t := t)
      (M1 := 109028) (o1 := 9) (M2 := 8831098) (o2 := 11) (x1 := 12) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (743444020 + 3623878656 * t) (by omega) (by omega) (by omega); omega) below
  have g5 : P (109028 + 3^12 * t) ↔ P (26493803 + 3^17 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 2973832948) (A := 29) (e := 3) (K := 14495514624) (t := t)
      (M1 := 109028) (o1 := 9) (M2 := 26493803) (o2 := 12) (x1 := 12) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (2973832948 + 14495514624 * t) (by omega) (by omega) (by omega); omega) below
  have g6 : P (36344 + 3^11 * t) ↔ P (26493803 + 3^17 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 2178100) (A := 17) (e := 4) (K := 10616832) (t := t)
      (M1 := 36344) (o1 := 7) (M2 := 26493803) (o2 := 11) (x1 := 11) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (2178100 + 10616832 * t) (by omega) (by omega) (by omega); omega) below
  have g7 : P (4040 + 3^9 * t) ↔ P (36344 + 3^11 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 30977812) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 4040) (o1 := 7) (M2 := 36344) (o2 := 7) (x1 := 9) (x2 := 11)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (30977812 + 150994944 * t) (by omega) (by omega); omega) below
  have g8 : P (4040 + 3^9 * t) ↔ P (26506372 + 3^17 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 209196820) (A := 22) (e := 5) (K := 1019215872) (t := t)
      (M1 := 4040) (o1 := 4) (M2 := 26506372) (o2 := 10) (x1 := 9) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (209196820 + 1019215872 * t) (by omega) (by omega) (by omega); omega) below
  have g9 : P (26506372 + 3^17 * t) ↔ P (327239 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 371905300) (A := 26) (e := 3) (K := 1811939328) (t := t)
      (M1 := 26506372) (o1 := 14) (M2 := 327239) (o2 := 8) (x1 := 17) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (371905300 + 1811939328 * t) (by omega) (by omega) (by omega); omega) below
  have g10 : P (981715 + 3^14 * t) ↔ P (327239 + 3^13 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 139463956) (A := 23) (e := 4) (K := 679477248) (t := t)
      (M1 := 981715) (o1 := 10) (M2 := 327239) (o2 := 7) (x1 := 14) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (139463956 + 679477248 * t) (by omega) (by omega) (by omega); omega) below
  have g11 : P (12122 + 3^10 * t) ↔ P (981715 + 3^14 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 968500) (A := 19) (e := 2) (K := 4718592) (t := t)
      (M1 := 12122) (o1 := 8) (M2 := 981715) (o2 := 10) (x1 := 10) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (968500 + 4718592 * t) (by omega) (by omega); omega) below
  have g12 : P (449 + 3^7 * t) ↔ P (12122 + 3^10 * t) :=
    gate hp (b := 946 + 4608 * t) (c0 := 2905876) (A := 19) (e := 3) (K := 14155776) (t := t)
      (M1 := 449) (o1 := 4) (M2 := 12122) (o2 := 5) (x1 := 7) (x2 := 10)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (2905876 + 14155776 * t) (by omega) (by omega); omega) below
  exact ((((((((((((((arm0).trans g0).trans g1).trans g2).trans g3).trans g4.symm).trans g5).trans g6.symm).trans g7.symm).trans g8).trans g9).trans g10.symm).trans g11.symm).trans g12.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem ownTwoFive_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (hsp : (2098 + 2304 * t) % 9437184 ≠ 6010930)
    (below : TriplingAgreementBelowWith W P (2098 + 2304 * t)) :
    P (2098 + 2304 * t) ↔ P (9 * (2098 + 2304 * t) - 1) := by
  have hb := callerTwoFive hc t hsp
  have arm0 : P (2098 + 2304 * t) ↔ P (665 + 3^6 * t) := by
    have h := affine_run hp 8 2098 (9 * t)
    rw [show shortcutStep^[8] 2098 = 665 by decide +kernel, show oddc 8 2098 = 4 by decide +kernel] at h
    have e1 : 2098 + 2^8 * (9 * t) = 2098 + 2304 * t := by ring
    have e2 : 665 + 3^4 * (9 * t) = 665 + 3^6 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (2098 + 2304 * t) - 1) ↔ P (5975 + 3^8 * t) := by
    have h := affine_run hp 8 18881 (81 * t)
    rw [show shortcutStep^[8] 18881 = 5975 by decide +kernel, show oddc 8 18881 = 4 by decide +kernel] at h
    have e1 : 18881 + 2^8 * (81 * t) = 9 * (2098 + 2304 * t) - 1 := by norm_num <;> omega
    have e2 : 5975 + 3^4 * (81 * t) = 5975 + 3^8 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (665 + 3^6 * t) ↔ P (39210374 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 4298068) (A := 19) (e := 2) (K := 4718592) (t := t)
      (M1 := 665) (o1 := 4) (M2 := 39210374) (o2 := 12) (x1 := 6) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (4298068 + 4718592 * t) (by omega) (by omega); omega) below
  have g1 : P (39210374 + 3^16 * t) ↔ P (117631115 + 3^17 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 79221992212) (A := 30) (e := 4) (K := 86973087744) (t := t)
      (M1 := 39210374) (o1 := 12) (M2 := 117631115) (o2 := 11) (x1 := 16) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (79221992212 + 86973087744 * t) (by omega) (by omega) (by omega); omega) below
  have g2 : P (4356709 + 3^14 * t) ↔ P (117631115 + 3^17 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 13203665236) (A := 29) (e := 3) (K := 14495514624) (t := t)
      (M1 := 4356709) (o1 := 11) (M2 := 117631115) (o2 := 12) (x1 := 14) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (13203665236 + 14495514624 * t) (by omega) (by omega) (by omega); omega) below
  have g3 : P (4356709 + 3^14 * t) ↔ P (13070116 + 3^15 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 137538100) (A := 24) (e := 2) (K := 150994944) (t := t)
      (M1 := 4356709) (o1 := 12) (M2 := 13070116) (o2 := 11) (x1 := 14) (x2 := 15)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (137538100 + 150994944 * t) (by omega) (by omega); omega) below
  have g4 : P (13070116 + 3^15 * t) ↔ P (39210347 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 7427057140) (A := 25) (e := 5) (K := 8153726976) (t := t)
      (M1 := 13070116) (o1 := 10) (M2 := 39210347) (o2 := 9) (x1 := 15) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (7427057140 + 8153726976 * t) (by omega) (by omega) (by omega); omega) below
  have g5 : P (161360 + 3^11 * t) ↔ P (39210347 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 48957652) (A := 13) (e := 8) (K := 53747712) (t := t)
      (M1 := 161360) (o1 := 3) (M2 := 39210347) (o2 := 6) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (48957652 + 53747712 * t) (by omega) (by omega) (by omega); omega) below
  have g6 : P (161360 + 3^11 * t) ↔ P (39210470 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 3300924628) (A := 27) (e := 3) (K := 3623878656) (t := t)
      (M1 := 161360) (o1 := 8) (M2 := 39210470) (o2 := 11) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (3300924628 + 3623878656 * t) (by omega) (by omega) (by omega); omega) below
  have g7 : P (17929 + 3^9 * t) ↔ P (39210470 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 825231124) (A := 25) (e := 3) (K := 905969664) (t := t)
      (M1 := 17929) (o1 := 6) (M2 := 39210470) (o2 := 11) (x1 := 9) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (825231124 + 905969664 * t) (by omega) (by omega) (by omega); omega) below
  have g8 : P (17929 + 3^9 * t) ↔ P (39208306 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 550123732) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 17929) (o1 := 7) (M2 := 39208306) (o2 := 12) (x1 := 9) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (550123732 + 603979776 * t) (by omega) (by omega); omega) below
  have g9 : P (39208306 + 3^16 * t) ↔ P (117624899 + 3^17 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 206296372) (A := 23) (e := 3) (K := 226492416) (t := t)
      (M1 := 39208306) (o1 := 13) (M2 := 117624899) (o2 := 12) (x1 := 16) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (206296372 + 226492416 * t) (by omega) (by omega) (by omega); omega) below
  have g10 : P (4356479 + 3^14 * t) ↔ P (117624899 + 3^17 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 293730580) (A := 14) (e := 9) (K := 322486272) (t := t)
      (M1 := 4356479) (o1 := 5) (M2 := 117624899) (o2 := 6) (x1 := 14) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (293730580 + 322486272 * t) (by omega) (by omega) (by omega); omega) below
  have g11 : P (1452161 + 3^13 * t) ↔ P (4356479 + 3^14 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 26405940628) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 1452161) (o1 := 10) (M2 := 4356479) (o2 := 9) (x1 := 13) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (26405940628 + 28991029248 * t) (by omega) (by omega); omega) below
  have g12 : P (1452161 + 3^13 * t) ↔ P (1452158 + 3^13 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 43515604) (A := 16) (e := 6) (K := 47775744) (t := t)
      (M1 := 1452161) (o1 := 7) (M2 := 1452158) (o2 := 5) (x1 := 13) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (43515604 + 47775744 * t) (by omega) (by omega) (by omega); omega) below
  have g13 : P (484055 + 3^12 * t) ↔ P (1452158 + 3^13 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 32636692) (A := 14) (e := 7) (K := 35831808) (t := t)
      (M1 := 484055) (o1 := 5) (M2 := 1452158) (o2 := 4) (x1 := 12) (x2 := 13)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (32636692 + 35831808 * t) (by omega) (by omega) (by omega); omega) below
  have g14 : P (13069511 + 3^15 * t) ↔ P (484055 + 3^12 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 412593940) (A := 24) (e := 3) (K := 452984832) (t := t)
      (M1 := 13069511) (o1 := 12) (M2 := 484055) (o2 := 7) (x1 := 15) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (412593940 + 452984832 * t) (by omega) (by omega); omega) below
  have g15 : P (13069511 + 3^15 * t) ↔ P (4356499 + 3^14 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 9902272276) (A := 27) (e := 4) (K := 10871635968) (t := t)
      (M1 := 13069511) (o1 := 11) (M2 := 4356499) (o2 := 8) (x1 := 15) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (9902272276 + 10871635968 * t) (by omega) (by omega); omega) below
  have g16 : P (664 + 3^6 * t) ↔ P (4356499 + 3^14 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 906580) (A := 12) (e := 5) (K := 995328) (t := t)
      (M1 := 664) (o1 := 1) (M2 := 4356499) (o2 := 7) (x1 := 6) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (906580 + 995328 * t) (by omega) (by omega) (by omega); omega) below
  have g17 : P (664 + 3^6 * t) ↔ P (483965 + 3^12 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 50356) (A := 11) (e := 3) (K := 55296) (t := t)
      (M1 := 664) (o1 := 3) (M2 := 483965) (o2 := 7) (x1 := 6) (x2 := 12)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (50356 + 55296 * t) (by omega) (by omega) (by omega); omega) below
  have g18 : P (483965 + 3^12 * t) ↔ P (39201164 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 26401128724) (A := 30) (e := 3) (K := 28991029248) (t := t)
      (M1 := 483965) (o1 := 9) (M2 := 39201164) (o2 := 11) (x1 := 12) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (26401128724 + 28991029248 * t) (by omega) (by omega) (by omega); omega) below
  have g19 : P (161324 + 3^11 * t) ↔ P (39201164 + 3^16 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 550023508) (A := 26) (e := 2) (K := 603979776) (t := t)
      (M1 := 161324) (o1 := 9) (M2 := 39201164) (o2 := 12) (x1 := 11) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (550023508 + 603979776 * t) (by omega) (by omega); omega) below
  have g20 : P (161324 + 3^11 * t) ↔ P (117605185 + 3^17 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 59403398356) (A := 28) (e := 5) (K := 65229815808) (t := t)
      (M1 := 161324) (o1 := 6) (M2 := 117605185) (o2 := 10) (x1 := 11) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (59403398356 + 65229815808 * t) (by omega) (by omega) (by omega); omega) below
  have g21 : P (5975 + 3^8 * t) ↔ P (117605185 + 3^17 * t) :=
    gate hp (b := 2098 + 2304 * t) (c0 := 4400251732) (A := 29) (e := 2) (K := 4831838208) (t := t)
      (M1 := 5975) (o1 := 6) (M2 := 117605185) (o2 := 13) (x1 := 8) (x2 := 17)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (4400251732 + 4831838208 * t) (by omega) (by omega); omega) below
  exact (((((((((((((((((((((((arm0).trans g0).trans g1).trans g2.symm).trans g3).trans g4).trans g5.symm).trans g6).trans g7.symm).trans g8).trans g9).trans g10.symm).trans g11.symm).trans g12).trans g13.symm).trans g14.symm).trans g15).trans g16.symm).trans g17).trans g18).trans g19.symm).trans g20).trans g21.symm).trans arm1.symm

set_option maxHeartbeats 8000000 in
theorem special_stopped {W : ℕ → ℕ} (hl : LowOK W) (hc : CallerOK W) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (6010930 + 9437184 * t)) :
    P (6010930 + 9437184 * t) ↔ P (9 * (6010930 + 9437184 * t) - 1) := by
  have hb := callerSpecial hc t
  have arm0 : P (6010930 + 9437184 * t) ↔ P (1015492 + 3^13 * t) := by
    have h := affine_run hp 20 6010930 (9 * t)
    rw [show shortcutStep^[20] 6010930 = 1015492 by decide +kernel, show oddc 20 6010930 = 11 by decide +kernel] at h
    have e1 : 6010930 + 2^20 * (9 * t) = 6010930 + 9437184 * t := by ring
    have e2 : 1015492 + 3^11 * (9 * t) = 1015492 + 3^13 * t := by ring
    rw [e1, e2] at h
    exact h
  have arm1 : P (9 * (6010930 + 9437184 * t) - 1) ↔ P (1015490 + 3^13 * t) := by
    have h := affine_run hp 20 54098369 (81 * t)
    rw [show shortcutStep^[20] 54098369 = 1015490 by decide +kernel, show oddc 20 54098369 = 9 by decide +kernel] at h
    have e1 : 54098369 + 2^20 * (81 * t) = 9 * (6010930 + 9437184 * t) - 1 := by norm_num <;> omega
    have e2 : 1015490 + 3^9 * (81 * t) = 1015490 + 3^13 * t := by ring
    rw [e1, e2] at h
    exact h
  have g0 : P (1015492 + 3^13 * t) ↔ P (27418223 + 3^16 * t) :=
    gate hp (b := 6010930 + 9437184 * t) (c0 := 18032788) (A := 20) (e := 3) (K := 28311552) (t := t)
      (M1 := 1015492) (o1 := 10) (M2 := 27418223) (o2 := 11) (x1 := 13) (x2 := 16)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224 hl (18032788 + 28311552 * t) (by omega) (by omega); omega) below
  have g1 : P (27418223 + 3^16 * t) ↔ P (3046469 + 3^14 * t) :=
    gate hp (b := 6010930 + 9437184 * t) (c0 := 486885268) (A := 20) (e := 6) (K := 764411904) (t := t)
      (M1 := 27418223) (o1 := 10) (M2 := 3046469) (o2 := 6) (x1 := 16) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (486885268 + 764411904 * t) (by omega) (by omega) (by omega); omega) below
  have g2 : P (1015490 + 3^13 * t) ↔ P (3046469 + 3^14 * t) :=
    gate hp (b := 6010930 + 9437184 * t) (c0 := 1154098324) (A := 26) (e := 3) (K := 1811939328) (t := t)
      (M1 := 1015490) (o1 := 10) (M2 := 3046469) (o2 := 9) (x1 := 13) (x2 := 14)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by have h1 := price224w hl (1154098324 + 1811939328 * t) (by omega) (by omega) (by omega); omega) below
  exact ((((arm0).trans g0).trans g1).trans g2.symm).trans arm1.symm

#print axioms ownThree_stopped
#print axioms ownTwoSix_stopped
#print axioms ownTwoFive_stopped
#print axioms special_stopped

end CollatzConjecture.ThreeRow314BaseArmsB
