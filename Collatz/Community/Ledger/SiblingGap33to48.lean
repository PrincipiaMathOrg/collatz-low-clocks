import Mathlib
import Collatz.Community.Ledger.SiblingClockParametric
import Collatz.Community.Ledger.SiblingGap17to32

/- Sibling gap hypotheses 33 <= a <= 48 (lean-f successor prep).
   Extremal-t exact bounds, same pattern as SiblingGapBounded.
   Absorption NOT asserted; SplitMu Gamma NOT Lean-established. -/

namespace Collatz.Community.Ledger.SiblingGap33to48

open SiblingClockParametric


theorem hpos_33_48 {a t : ℕ} (ha33 : 33 ≤ a) (ha48 : a ≤ 48)
    (hlt : (3 : ℤ) ^ a < (2 : ℤ) ^ t) :
    5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 33, t >= 53
    have ht : 53 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 4503599627370496 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 52 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (9007199254740992 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 34, t >= 54
    have ht : 54 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 9007199254740992 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 53 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (18014398509481984 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 35, t >= 56
    have ht : 56 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 36028797018963968 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 55 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (72057594037927936 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 36, t >= 58
    have ht : 58 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 144115188075855872 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 57 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (288230376151711744 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 37, t >= 59
    have ht : 59 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 288230376151711744 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 58 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (576460752303423488 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 38, t >= 61
    have ht : 61 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 1152921504606846976 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 60 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (2305843009213693952 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 39, t >= 62
    have ht : 62 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2305843009213693952 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 61 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (4611686018427387904 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 40, t >= 64
    have ht : 64 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 9223372036854775808 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 63 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (18446744073709551616 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 41, t >= 65
    have ht : 65 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 18446744073709551616 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 64 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (36893488147419103232 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 42, t >= 67
    have ht : 67 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 73786976294838206464 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 66 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (147573952589676412928 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 43, t >= 69
    have ht : 69 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 295147905179352825856 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 68 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (590295810358705651712 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 44, t >= 70
    have ht : 70 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 590295810358705651712 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 69 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (1180591620717411303424 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 45, t >= 72
    have ht : 72 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 2361183241434822606848 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 71 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (4722366482869645213696 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 46, t >= 73
    have ht : 73 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 4722366482869645213696 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 72 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (9444732965739290427392 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 47, t >= 75
    have ht : 75 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 18889465931478580854784 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 74 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (37778931862957161709568 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]
  · -- a = 48, t >= 77
    have ht : 77 ≤ t := by
      by_contra hcon
      push_neg at hcon
      have hle : (2 : ℤ) ^ t ≤ 75557863725914323419136 := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show t ≤ 76 by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hge : (151115727451828646838272 : ℤ) ≤ (2 : ℤ) ^ t := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hge]

theorem hneg_33_48 {a t : ℕ} (ha33 : 33 ≤ a) (ha48 : a ≤ 48)
    (hlt : (2 : ℤ) ^ t < (3 : ℤ) ^ a) :
    13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a := by
  interval_cases a <;> simp_all
  · -- a = 33, t <= 52
    have ht : t ≤ 52 := by
      by_contra hcon
      push_neg at hcon
      have hge : (9007199254740992 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 53 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 4503599627370496 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 34, t <= 53
    have ht : t ≤ 53 := by
      by_contra hcon
      push_neg at hcon
      have hge : (18014398509481984 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 54 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 9007199254740992 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 35, t <= 55
    have ht : t ≤ 55 := by
      by_contra hcon
      push_neg at hcon
      have hge : (72057594037927936 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 56 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 36028797018963968 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 36, t <= 57
    have ht : t ≤ 57 := by
      by_contra hcon
      push_neg at hcon
      have hge : (288230376151711744 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 58 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 144115188075855872 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 37, t <= 58
    have ht : t ≤ 58 := by
      by_contra hcon
      push_neg at hcon
      have hge : (576460752303423488 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 59 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 288230376151711744 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 38, t <= 60
    have ht : t ≤ 60 := by
      by_contra hcon
      push_neg at hcon
      have hge : (2305843009213693952 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 61 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 1152921504606846976 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 39, t <= 61
    have ht : t ≤ 61 := by
      by_contra hcon
      push_neg at hcon
      have hge : (4611686018427387904 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 62 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2305843009213693952 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 40, t <= 63
    have ht : t ≤ 63 := by
      by_contra hcon
      push_neg at hcon
      have hge : (18446744073709551616 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 64 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 9223372036854775808 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 41, t <= 64
    have ht : t ≤ 64 := by
      by_contra hcon
      push_neg at hcon
      have hge : (36893488147419103232 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 65 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 18446744073709551616 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 42, t <= 66
    have ht : t ≤ 66 := by
      by_contra hcon
      push_neg at hcon
      have hge : (147573952589676412928 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 67 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 73786976294838206464 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 43, t <= 68
    have ht : t ≤ 68 := by
      by_contra hcon
      push_neg at hcon
      have hge : (590295810358705651712 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 69 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 295147905179352825856 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 44, t <= 69
    have ht : t ≤ 69 := by
      by_contra hcon
      push_neg at hcon
      have hge : (1180591620717411303424 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 70 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 590295810358705651712 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 45, t <= 71
    have ht : t ≤ 71 := by
      by_contra hcon
      push_neg at hcon
      have hge : (4722366482869645213696 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 72 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 2361183241434822606848 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 46, t <= 72
    have ht : t ≤ 72 := by
      by_contra hcon
      push_neg at hcon
      have hge : (9444732965739290427392 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 73 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 4722366482869645213696 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 47, t <= 74
    have ht : t ≤ 74 := by
      by_contra hcon
      push_neg at hcon
      have hge : (37778931862957161709568 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 75 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 18889465931478580854784 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]
  · -- a = 48, t <= 76
    have ht : t ≤ 76 := by
      by_contra hcon
      push_neg at hcon
      have hge : (151115727451828646838272 : ℤ) ≤ (2 : ℤ) ^ t := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num)
          (show 77 ≤ t by omega)
        norm_num at this
        exact this
      norm_num at hlt
      linarith
    have hle : (2 : ℤ) ^ t ≤ 75557863725914323419136 := by
      have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) ht
      norm_num at this
      exact this
    norm_num
    linarith [hle]

theorem full_range_a49 {P h m d p q : ℕ} {B w : ℤ}
    (hP : 8 ≤ P) (htup : SiblingClockTuple P h m d p q B w)
    (hHpos49 : ∀ a t : ℕ, 49 ≤ a → a ∉ ({3, 5} : Finset ℕ) →
      (3 : ℤ) ^ a < (2 : ℤ) ^ t →
      5 * (3 : ℤ) ^ a < 2 * ((2 : ℤ) ^ t - (3 : ℤ) ^ a) * (2 : ℤ) ^ a)
    (hHneg49 : ∀ a t : ℕ, 49 ≤ a → a ∉ ({2, 3, 4} : Finset ℕ) →
      (2 : ℤ) ^ t < (3 : ℤ) ^ a →
      13 * (3 : ℤ) ^ a < 2 * ((3 : ℤ) ^ a - (2 : ℤ) ^ t) * (2 : ℤ) ^ a) :
    -(((5 * 2 ^ (P - 2) + 55) / 17 : ℕ) : ℤ) ≤ w
      ∧ w ≤ (((19 * 2 ^ (P - 3) + 229) / 13 : ℕ) : ℤ) := by
  apply SiblingGap17to32.full_range_a33 hP htup
  · intro a t ha33 ha hlt
    by_cases ha48 : a ≤ 48
    · exact hpos_33_48 ha33 ha48 hlt
    · exact hHpos49 a t (by omega) ha hlt
  · intro a t ha33 ha hlt
    by_cases ha48 : a ≤ 48
    · exact hneg_33_48 ha33 ha48 hlt
    · exact hHneg49 a t (by omega) ha hlt

end Collatz.Community.Ledger.SiblingGap33to48
