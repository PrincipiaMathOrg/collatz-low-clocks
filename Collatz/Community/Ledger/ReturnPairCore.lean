import Collatz.Community.Ledger.FirstGateClassificationCore

/- Second-terminal return_pair + terminal_merge: exact integer shortcut-T
   dynamics core. NOT established here: the avoiding class
   (v2(J+8819) maximal-return analysis) or identification with
   Row314CommonRank.Paid / WalletBoundedPaid.exhaust /
   OriginalMarkedOwner.tariff interfaces. Collatz is not proved. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000

namespace CollatzConjecture.ReturnPairCore

/-- Integer shortcut map. -/
def Tz (x : ℤ) : ℤ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

theorem Tz_apply (y : ℤ) : Tz y = if y % 2 = 1 then (3 * y + 1) / 2 else y / 2 := rfl

/-- Centre -8820 reaches -1 in 32 steps (16 odd, 16 even steps). -/
theorem centre_reaches : Tz^[32] (-8820) = -1 := by decide

private theorem base32_centre {x u : ℤ} (h : x + 8820 = 2 ^ 32 * u) :
    2 ^ 32 * Tz^[ 32 ] x = 3 ^ 16 * (x + 8820) + (-4294967296) := by
  have h0 : 2 ^ 0 * Tz^[ 0 ] x = 3 ^ 0 * (x + 8820) + (-8820) := by simp only [Function.iterate_zero, id_eq]; omega
  have h1 : 2 ^ 1 * Tz^[ 1 ] x = 3 ^ 0 * (x + 8820) + (-8820) := by
    have hpar : (Tz^[ 0 ] x) % 2 = 0 := by omega
    show 2 ^ 1 * Tz (Tz^[ 0 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h2 : 2 ^ 2 * Tz^[ 2 ] x = 3 ^ 0 * (x + 8820) + (-8820) := by
    have hpar : (Tz^[ 1 ] x) % 2 = 0 := by omega
    show 2 ^ 2 * Tz (Tz^[ 1 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h3 : 2 ^ 3 * Tz^[ 3 ] x = 3 ^ 1 * (x + 8820) + (-26456) := by
    have hpar : (Tz^[ 2 ] x) % 2 = 1 := by omega
    show 2 ^ 3 * Tz (Tz^[ 2 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h4 : 2 ^ 4 * Tz^[ 4 ] x = 3 ^ 2 * (x + 8820) + (-79360) := by
    have hpar : (Tz^[ 3 ] x) % 2 = 1 := by omega
    show 2 ^ 4 * Tz (Tz^[ 3 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h5 : 2 ^ 5 * Tz^[ 5 ] x = 3 ^ 2 * (x + 8820) + (-79360) := by
    have hpar : (Tz^[ 4 ] x) % 2 = 0 := by omega
    show 2 ^ 5 * Tz (Tz^[ 4 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h6 : 2 ^ 6 * Tz^[ 6 ] x = 3 ^ 2 * (x + 8820) + (-79360) := by
    have hpar : (Tz^[ 5 ] x) % 2 = 0 := by omega
    show 2 ^ 6 * Tz (Tz^[ 5 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h7 : 2 ^ 7 * Tz^[ 7 ] x = 3 ^ 2 * (x + 8820) + (-79360) := by
    have hpar : (Tz^[ 6 ] x) % 2 = 0 := by omega
    show 2 ^ 7 * Tz (Tz^[ 6 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h8 : 2 ^ 8 * Tz^[ 8 ] x = 3 ^ 2 * (x + 8820) + (-79360) := by
    have hpar : (Tz^[ 7 ] x) % 2 = 0 := by omega
    show 2 ^ 8 * Tz (Tz^[ 7 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h9 : 2 ^ 9 * Tz^[ 9 ] x = 3 ^ 2 * (x + 8820) + (-79360) := by
    have hpar : (Tz^[ 8 ] x) % 2 = 0 := by omega
    show 2 ^ 9 * Tz (Tz^[ 8 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h10 : 2 ^ 10 * Tz^[ 10 ] x = 3 ^ 3 * (x + 8820) + (-237568) := by
    have hpar : (Tz^[ 9 ] x) % 2 = 1 := by omega
    show 2 ^ 10 * Tz (Tz^[ 9 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h11 : 2 ^ 11 * Tz^[ 11 ] x = 3 ^ 3 * (x + 8820) + (-237568) := by
    have hpar : (Tz^[ 10 ] x) % 2 = 0 := by omega
    show 2 ^ 11 * Tz (Tz^[ 10 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h12 : 2 ^ 12 * Tz^[ 12 ] x = 3 ^ 3 * (x + 8820) + (-237568) := by
    have hpar : (Tz^[ 11 ] x) % 2 = 0 := by omega
    show 2 ^ 12 * Tz (Tz^[ 11 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h13 : 2 ^ 13 * Tz^[ 13 ] x = 3 ^ 3 * (x + 8820) + (-237568) := by
    have hpar : (Tz^[ 12 ] x) % 2 = 0 := by omega
    show 2 ^ 13 * Tz (Tz^[ 12 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h14 : 2 ^ 14 * Tz^[ 14 ] x = 3 ^ 4 * (x + 8820) + (-704512) := by
    have hpar : (Tz^[ 13 ] x) % 2 = 1 := by omega
    show 2 ^ 14 * Tz (Tz^[ 13 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h15 : 2 ^ 15 * Tz^[ 15 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 14 ] x) % 2 = 1 := by omega
    show 2 ^ 15 * Tz (Tz^[ 14 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h16 : 2 ^ 16 * Tz^[ 16 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 15 ] x) % 2 = 0 := by omega
    show 2 ^ 16 * Tz (Tz^[ 15 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h17 : 2 ^ 17 * Tz^[ 17 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 16 ] x) % 2 = 0 := by omega
    show 2 ^ 17 * Tz (Tz^[ 16 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h18 : 2 ^ 18 * Tz^[ 18 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 17 ] x) % 2 = 0 := by omega
    show 2 ^ 18 * Tz (Tz^[ 17 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h19 : 2 ^ 19 * Tz^[ 19 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 18 ] x) % 2 = 0 := by omega
    show 2 ^ 19 * Tz (Tz^[ 18 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h20 : 2 ^ 20 * Tz^[ 20 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 19 ] x) % 2 = 0 := by omega
    show 2 ^ 20 * Tz (Tz^[ 19 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h21 : 2 ^ 21 * Tz^[ 21 ] x = 3 ^ 5 * (x + 8820) + (-2097152) := by
    have hpar : (Tz^[ 20 ] x) % 2 = 0 := by omega
    show 2 ^ 21 * Tz (Tz^[ 20 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h22 : 2 ^ 22 * Tz^[ 22 ] x = 3 ^ 6 * (x + 8820) + (-4194304) := by
    have hpar : (Tz^[ 21 ] x) % 2 = 1 := by omega
    show 2 ^ 22 * Tz (Tz^[ 21 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h23 : 2 ^ 23 * Tz^[ 23 ] x = 3 ^ 7 * (x + 8820) + (-8388608) := by
    have hpar : (Tz^[ 22 ] x) % 2 = 1 := by omega
    show 2 ^ 23 * Tz (Tz^[ 22 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h24 : 2 ^ 24 * Tz^[ 24 ] x = 3 ^ 8 * (x + 8820) + (-16777216) := by
    have hpar : (Tz^[ 23 ] x) % 2 = 1 := by omega
    show 2 ^ 24 * Tz (Tz^[ 23 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h25 : 2 ^ 25 * Tz^[ 25 ] x = 3 ^ 9 * (x + 8820) + (-33554432) := by
    have hpar : (Tz^[ 24 ] x) % 2 = 1 := by omega
    show 2 ^ 25 * Tz (Tz^[ 24 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h26 : 2 ^ 26 * Tz^[ 26 ] x = 3 ^ 10 * (x + 8820) + (-67108864) := by
    have hpar : (Tz^[ 25 ] x) % 2 = 1 := by omega
    show 2 ^ 26 * Tz (Tz^[ 25 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h27 : 2 ^ 27 * Tz^[ 27 ] x = 3 ^ 11 * (x + 8820) + (-134217728) := by
    have hpar : (Tz^[ 26 ] x) % 2 = 1 := by omega
    show 2 ^ 27 * Tz (Tz^[ 26 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h28 : 2 ^ 28 * Tz^[ 28 ] x = 3 ^ 12 * (x + 8820) + (-268435456) := by
    have hpar : (Tz^[ 27 ] x) % 2 = 1 := by omega
    show 2 ^ 28 * Tz (Tz^[ 27 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h29 : 2 ^ 29 * Tz^[ 29 ] x = 3 ^ 13 * (x + 8820) + (-536870912) := by
    have hpar : (Tz^[ 28 ] x) % 2 = 1 := by omega
    show 2 ^ 29 * Tz (Tz^[ 28 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h30 : 2 ^ 30 * Tz^[ 30 ] x = 3 ^ 14 * (x + 8820) + (-1073741824) := by
    have hpar : (Tz^[ 29 ] x) % 2 = 1 := by omega
    show 2 ^ 30 * Tz (Tz^[ 29 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h31 : 2 ^ 31 * Tz^[ 31 ] x = 3 ^ 15 * (x + 8820) + (-2147483648) := by
    have hpar : (Tz^[ 30 ] x) % 2 = 1 := by omega
    show 2 ^ 31 * Tz (Tz^[ 30 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h32 : 2 ^ 32 * Tz^[ 32 ] x = 3 ^ 16 * (x + 8820) + (-4294967296) := by
    have hpar : (Tz^[ 31 ] x) % 2 = 1 := by omega
    show 2 ^ 32 * Tz (Tz^[ 31 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  omega

private theorem base32_centre81 {x u : ℤ} (h : 81 * x + 8900 = 2 ^ 32 * u) :
    81 * 2 ^ 32 * Tz^[ 32 ] x = 3 ^ 16 * (81 * x + 8900) + (-347892350976) := by
  have h0 : 81 * 2 ^ 0 * Tz^[ 0 ] x = 3 ^ 0 * (81 * x + 8900) + (-8900) := by simp only [Function.iterate_zero, id_eq]; omega
  have h1 : 81 * 2 ^ 1 * Tz^[ 1 ] x = 3 ^ 0 * (81 * x + 8900) + (-8900) := by
    have hpar : (Tz^[ 0 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 1 * Tz (Tz^[ 0 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h2 : 81 * 2 ^ 2 * Tz^[ 2 ] x = 3 ^ 0 * (81 * x + 8900) + (-8900) := by
    have hpar : (Tz^[ 1 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 2 * Tz (Tz^[ 1 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h3 : 81 * 2 ^ 3 * Tz^[ 3 ] x = 3 ^ 1 * (81 * x + 8900) + (-26376) := by
    have hpar : (Tz^[ 2 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 3 * Tz (Tz^[ 2 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h4 : 81 * 2 ^ 4 * Tz^[ 4 ] x = 3 ^ 2 * (81 * x + 8900) + (-78480) := by
    have hpar : (Tz^[ 3 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 4 * Tz (Tz^[ 3 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h5 : 81 * 2 ^ 5 * Tz^[ 5 ] x = 3 ^ 3 * (81 * x + 8900) + (-234144) := by
    have hpar : (Tz^[ 4 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 5 * Tz (Tz^[ 4 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h6 : 81 * 2 ^ 6 * Tz^[ 6 ] x = 3 ^ 4 * (81 * x + 8900) + (-699840) := by
    have hpar : (Tz^[ 5 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 6 * Tz (Tz^[ 5 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h7 : 81 * 2 ^ 7 * Tz^[ 7 ] x = 3 ^ 5 * (81 * x + 8900) + (-2094336) := by
    have hpar : (Tz^[ 6 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 7 * Tz (Tz^[ 6 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h8 : 81 * 2 ^ 8 * Tz^[ 8 ] x = 3 ^ 5 * (81 * x + 8900) + (-2094336) := by
    have hpar : (Tz^[ 7 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 8 * Tz (Tz^[ 7 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h9 : 81 * 2 ^ 9 * Tz^[ 9 ] x = 3 ^ 6 * (81 * x + 8900) + (-6262272) := by
    have hpar : (Tz^[ 8 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 9 * Tz (Tz^[ 8 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h10 : 81 * 2 ^ 10 * Tz^[ 10 ] x = 3 ^ 7 * (81 * x + 8900) + (-18745344) := by
    have hpar : (Tz^[ 9 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 10 * Tz (Tz^[ 9 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h11 : 81 * 2 ^ 11 * Tz^[ 11 ] x = 3 ^ 7 * (81 * x + 8900) + (-18745344) := by
    have hpar : (Tz^[ 10 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 11 * Tz (Tz^[ 10 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h12 : 81 * 2 ^ 12 * Tz^[ 12 ] x = 3 ^ 8 * (81 * x + 8900) + (-56070144) := by
    have hpar : (Tz^[ 11 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 12 * Tz (Tz^[ 11 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h13 : 81 * 2 ^ 13 * Tz^[ 13 ] x = 3 ^ 9 * (81 * x + 8900) + (-167878656) := by
    have hpar : (Tz^[ 12 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 13 * Tz (Tz^[ 12 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h14 : 81 * 2 ^ 14 * Tz^[ 14 ] x = 3 ^ 10 * (81 * x + 8900) + (-502972416) := by
    have hpar : (Tz^[ 13 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 14 * Tz (Tz^[ 13 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h15 : 81 * 2 ^ 15 * Tz^[ 15 ] x = 3 ^ 11 * (81 * x + 8900) + (-1507590144) := by
    have hpar : (Tz^[ 14 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 15 * Tz (Tz^[ 14 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h16 : 81 * 2 ^ 16 * Tz^[ 16 ] x = 3 ^ 11 * (81 * x + 8900) + (-1507590144) := by
    have hpar : (Tz^[ 15 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 16 * Tz (Tz^[ 15 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h17 : 81 * 2 ^ 17 * Tz^[ 17 ] x = 3 ^ 11 * (81 * x + 8900) + (-1507590144) := by
    have hpar : (Tz^[ 16 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 17 * Tz (Tz^[ 16 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h18 : 81 * 2 ^ 18 * Tz^[ 18 ] x = 3 ^ 11 * (81 * x + 8900) + (-1507590144) := by
    have hpar : (Tz^[ 17 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 18 * Tz (Tz^[ 17 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h19 : 81 * 2 ^ 19 * Tz^[ 19 ] x = 3 ^ 12 * (81 * x + 8900) + (-4501536768) := by
    have hpar : (Tz^[ 18 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 19 * Tz (Tz^[ 18 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h20 : 81 * 2 ^ 20 * Tz^[ 20 ] x = 3 ^ 12 * (81 * x + 8900) + (-4501536768) := by
    have hpar : (Tz^[ 19 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 20 * Tz (Tz^[ 19 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h21 : 81 * 2 ^ 21 * Tz^[ 21 ] x = 3 ^ 13 * (81 * x + 8900) + (-13419675648) := by
    have hpar : (Tz^[ 20 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 21 * Tz (Tz^[ 20 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h22 : 81 * 2 ^ 22 * Tz^[ 22 ] x = 3 ^ 14 * (81 * x + 8900) + (-40089157632) := by
    have hpar : (Tz^[ 21 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 22 * Tz (Tz^[ 21 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h23 : 81 * 2 ^ 23 * Tz^[ 23 ] x = 3 ^ 14 * (81 * x + 8900) + (-40089157632) := by
    have hpar : (Tz^[ 22 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 23 * Tz (Tz^[ 22 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h24 : 81 * 2 ^ 24 * Tz^[ 24 ] x = 3 ^ 15 * (81 * x + 8900) + (-119587995648) := by
    have hpar : (Tz^[ 23 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 24 * Tz (Tz^[ 23 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h25 : 81 * 2 ^ 25 * Tz^[ 25 ] x = 3 ^ 15 * (81 * x + 8900) + (-119587995648) := by
    have hpar : (Tz^[ 24 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 25 * Tz (Tz^[ 24 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h26 : 81 * 2 ^ 26 * Tz^[ 26 ] x = 3 ^ 15 * (81 * x + 8900) + (-119587995648) := by
    have hpar : (Tz^[ 25 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 26 * Tz (Tz^[ 25 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h27 : 81 * 2 ^ 27 * Tz^[ 27 ] x = 3 ^ 15 * (81 * x + 8900) + (-119587995648) := by
    have hpar : (Tz^[ 26 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 27 * Tz (Tz^[ 26 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h28 : 81 * 2 ^ 28 * Tz^[ 28 ] x = 3 ^ 16 * (81 * x + 8900) + (-347892350976) := by
    have hpar : (Tz^[ 27 ] x) % 2 = 1 := by omega
    show 81 * 2 ^ 28 * Tz (Tz^[ 27 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h29 : 81 * 2 ^ 29 * Tz^[ 29 ] x = 3 ^ 16 * (81 * x + 8900) + (-347892350976) := by
    have hpar : (Tz^[ 28 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 29 * Tz (Tz^[ 28 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h30 : 81 * 2 ^ 30 * Tz^[ 30 ] x = 3 ^ 16 * (81 * x + 8900) + (-347892350976) := by
    have hpar : (Tz^[ 29 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 30 * Tz (Tz^[ 29 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h31 : 81 * 2 ^ 31 * Tz^[ 31 ] x = 3 ^ 16 * (81 * x + 8900) + (-347892350976) := by
    have hpar : (Tz^[ 30 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 31 * Tz (Tz^[ 30 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  have h32 : 81 * 2 ^ 32 * Tz^[ 32 ] x = 3 ^ 16 * (81 * x + 8900) + (-347892350976) := by
    have hpar : (Tz^[ 31 ] x) % 2 = 0 := by omega
    show 81 * 2 ^ 32 * Tz (Tz^[ 31 ] x) = _
    rw [Tz_apply]; split_ifs with hif <;> omega
  omega

/-- Affine formula for all n ≥ 32 at the -8820 centre. -/
theorem affine_centre {n : ℕ} (hn : 32 ≤ n) {x u : ℤ}
    (h : x + 8820 = 2 ^ n * u) :
    2 ^ n * Tz^[n] x = 3 ^ (n - 16) * (x + 8820) - 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 32 + m := ⟨n - 32, by omega⟩
  induction m generalizing u with
  | zero =>
    have h' : x + 8820 = 2 ^ 32 * u := by simpa using h
    have hb := base32_centre h'
    show 2 ^ 32 * Tz^[32] x = 3 ^ 16 * (x + 8820) - 2 ^ 32
    omega
  | succ m ih =>
    have hdiv : x + 8820 = 2 ^ (32 + m) * (2 * u) := by
      rw [h]
      have he : (32 + (m + 1) : ℕ) = (32 + m) + 1 := by omega
      rw [he, pow_succ]; ring
    have ih' := ih (by omega) hdiv
    have hpar : (Tz^[32 + m] x) % 2 = 1 := by
      have hpow : (2 : ℤ) ^ (32 + m) ≠ 0 := by positivity
      have e : 2 ^ (32 + m) * Tz^[32 + m] x
          = 2 ^ (32 + m) * (3 ^ (32 + m - 16) * (2 * u) - 1) := by
        rw [ih', hdiv]; ring
      have heq : Tz^[32 + m] x = 3 ^ (32 + m - 16) * (2 * u) - 1 :=
        mul_left_cancel₀ hpow e
      rw [heq]
      have hrw : 3 ^ (32 + m - 16) * (2 * u) - 1 = 2 * (3 ^ (32 + m - 16) * u) - 1 := by ring
      rw [hrw]; omega
    have he : (32 + (m + 1) : ℕ) = (32 + m) + 1 := by omega
    rw [he, Function.iterate_succ_apply', Tz_apply]
    split_ifs with hif
    · have e1 : (32 + m) + 1 - 16 = (32 + m - 16) + 1 := by omega
      have hpow : (2 : ℤ) ^ ((32 + m) + 1) = 2 * 2 ^ (32 + m) := by
        rw [pow_succ]; ring
      rw [hpow, e1, pow_succ]
      have hy : 2 * ((3 * Tz^[32 + m] x + 1) / 2) = 3 * Tz^[32 + m] x + 1 := by omega
      calc 2 * 2 ^ (32 + m) * ((3 * Tz^[32 + m] x + 1) / 2)
          = 2 ^ (32 + m) * (2 * ((3 * Tz^[32 + m] x + 1) / 2)) := by ring
        _ = 2 ^ (32 + m) * (3 * Tz^[32 + m] x + 1) := by rw [hy]
        _ = 3 * (2 ^ (32 + m) * Tz^[32 + m] x) + 2 ^ (32 + m) := by ring
        _ = 3 * (3 ^ (32 + m - 16) * (x + 8820) - 2 ^ (32 + m)) + 2 ^ (32 + m) := by rw [ih']
        _ = 3 ^ (32 + m - 16) * 3 * (x + 8820) - 2 * 2 ^ (32 + m) := by ring

/-- Affine formula for all n ≥ 32 at the -8900/81 centre (scaled by 81). -/
theorem affine_centre81 {n : ℕ} (hn : 32 ≤ n) {x u : ℤ}
    (h : 81 * x + 8900 = 2 ^ n * u) :
    81 * 2 ^ n * Tz^[n] x = 3 ^ (n - 16) * (81 * x + 8900) - 81 * 2 ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 32 + m := ⟨n - 32, by omega⟩
  induction m generalizing u with
  | zero =>
    have h' : 81 * x + 8900 = 2 ^ 32 * u := by simpa using h
    have hb := base32_centre81 h'
    show 81 * 2 ^ 32 * Tz^[32] x = 3 ^ 16 * (81 * x + 8900) - 81 * 2 ^ 32
    omega
  | succ m ih =>
    have hdiv : 81 * x + 8900 = 2 ^ (32 + m) * (2 * u) := by
      rw [h]
      have he : (32 + (m + 1) : ℕ) = (32 + m) + 1 := by omega
      rw [he, pow_succ]; ring
    have ih' := ih (by omega) hdiv
    have hpar : (Tz^[32 + m] x) % 2 = 1 := by
      have h3 : ∃ v : ℤ, 3 ^ (32 + m - 16) = 81 * v := by
        refine ⟨3 ^ (28 + m - 16), ?_⟩
        have e16 : 32 + m - 16 = 4 + (28 + m - 16) := by omega
        rw [e16, pow_add]; norm_num
      obtain ⟨v, hv⟩ := h3
      have hpow : (81 * 2 ^ (32 + m) : ℤ) ≠ 0 := by positivity
      have e : 81 * 2 ^ (32 + m) * Tz^[32 + m] x
          = 81 * 2 ^ (32 + m) * (v * (2 * u) - 1) := by
        rw [ih', hdiv, hv]; ring
      have heq : Tz^[32 + m] x = v * (2 * u) - 1 := mul_left_cancel₀ hpow e
      rw [heq]
      have hrw : v * (2 * u) - 1 = 2 * (v * u) - 1 := by ring
      rw [hrw]; omega
    have he : (32 + (m + 1) : ℕ) = (32 + m) + 1 := by omega
    rw [he, Function.iterate_succ_apply', Tz_apply]
    split_ifs with hif
    · have e1 : (32 + m) + 1 - 16 = (32 + m - 16) + 1 := by omega
      have hpow : (2 : ℤ) ^ ((32 + m) + 1) = 2 * 2 ^ (32 + m) := by
        rw [pow_succ]; ring
      rw [hpow, e1, pow_succ]
      have hy : 2 * ((3 * Tz^[32 + m] x + 1) / 2) = 3 * Tz^[32 + m] x + 1 := by omega
      calc 81 * (2 * 2 ^ (32 + m)) * ((3 * Tz^[32 + m] x + 1) / 2)
          = 81 * 2 ^ (32 + m) * (2 * ((3 * Tz^[32 + m] x + 1) / 2)) := by ring
        _ = 81 * 2 ^ (32 + m) * (3 * Tz^[32 + m] x + 1) := by rw [hy]
        _ = 3 * (81 * 2 ^ (32 + m) * Tz^[32 + m] x) + 81 * 2 ^ (32 + m) := by ring
        _ = 3 * (3 ^ (32 + m - 16) * (81 * x + 8900) - 81 * 2 ^ (32 + m))
            + 81 * 2 ^ (32 + m) := by rw [ih']
        _ = 3 ^ (32 + m - 16) * 3 * (81 * x + 8900) - 81 * (2 * 2 ^ (32 + m)) := by ring

/-- Return pair, first identity: J + 8819 = 2^n * u, n ≥ 32, gives
    T^n (J - 1) = J' - 1 with J' = 3^(n-16) * u. -/
theorem return_pair_first {n : ℕ} (hn : 32 ≤ n) {J u : ℤ}
    (h : J + 8819 = 2 ^ n * u) :
    Tz^[n] (J - 1) = 3 ^ (n - 16) * u - 1 := by
  have h' : (J - 1) + 8820 = 2 ^ n * u := by omega
  have hf := affine_centre hn h'
  have hpow : (2 : ℤ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ hpow
  rw [hf, h']
  ring

/-- Return pair, second identity: with J = 81 * w and J + 8819 = 2^n * u,
    81 * T^n (w - 1) = J' - 81 where J' = 3^(n-16) * u, i.e.
    T^n (J/81 - 1) = J'/81 - 1. -/
theorem return_pair_second {n : ℕ} (hn : 32 ≤ n) {w u : ℤ}
    (h : 81 * w + 8819 = 2 ^ n * u) :
    81 * Tz^[n] (w - 1) = 3 ^ (n - 16) * u - 81 := by
  have h' : 81 * (w - 1) + 8900 = 2 ^ n * u := by omega
  have hf := affine_centre81 hn h'
  have hpow : (2 : ℤ) ^ n ≠ 0 := by positivity
  have e : 2 ^ n * (81 * Tz^[n] (w - 1)) = 2 ^ n * (3 ^ (n - 16) * u - 81) := by
    have hrw : 81 * 2 ^ n * Tz^[n] (w - 1) = 2 ^ n * (81 * Tz^[n] (w - 1)) := by ring
    rw [← hrw, hf, h']
    ring
  exact mul_left_cancel₀ hpow e


/-- Terminal merge clock 14, J = 303 + 16384k: T^14 (J - 1) = 81 * k + 2. -/
theorem terminal_merge_303 (k : ℤ) : Tz^[14] (302 + 16384 * k) = 81 * k + 2 := by
  have h0 : Tz^[0] (302 + 16384 * k) = 16384 * k + 302 := by simp; ring
  have h1 : Tz^[ 1 ] (302 + 16384 * k) = 8192 * k + 151 := by
    show Tz (Tz^[ 0 ] (302 + 16384 * k)) = _
    rw [h0]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h2 : Tz^[ 2 ] (302 + 16384 * k) = 12288 * k + 227 := by
    show Tz (Tz^[ 1 ] (302 + 16384 * k)) = _
    rw [h1]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h3 : Tz^[ 3 ] (302 + 16384 * k) = 18432 * k + 341 := by
    show Tz (Tz^[ 2 ] (302 + 16384 * k)) = _
    rw [h2]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h4 : Tz^[ 4 ] (302 + 16384 * k) = 27648 * k + 512 := by
    show Tz (Tz^[ 3 ] (302 + 16384 * k)) = _
    rw [h3]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h5 : Tz^[ 5 ] (302 + 16384 * k) = 13824 * k + 256 := by
    show Tz (Tz^[ 4 ] (302 + 16384 * k)) = _
    rw [h4]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h6 : Tz^[ 6 ] (302 + 16384 * k) = 6912 * k + 128 := by
    show Tz (Tz^[ 5 ] (302 + 16384 * k)) = _
    rw [h5]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h7 : Tz^[ 7 ] (302 + 16384 * k) = 3456 * k + 64 := by
    show Tz (Tz^[ 6 ] (302 + 16384 * k)) = _
    rw [h6]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h8 : Tz^[ 8 ] (302 + 16384 * k) = 1728 * k + 32 := by
    show Tz (Tz^[ 7 ] (302 + 16384 * k)) = _
    rw [h7]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h9 : Tz^[ 9 ] (302 + 16384 * k) = 864 * k + 16 := by
    show Tz (Tz^[ 8 ] (302 + 16384 * k)) = _
    rw [h8]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h10 : Tz^[ 10 ] (302 + 16384 * k) = 432 * k + 8 := by
    show Tz (Tz^[ 9 ] (302 + 16384 * k)) = _
    rw [h9]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h11 : Tz^[ 11 ] (302 + 16384 * k) = 216 * k + 4 := by
    show Tz (Tz^[ 10 ] (302 + 16384 * k)) = _
    rw [h10]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h12 : Tz^[ 12 ] (302 + 16384 * k) = 108 * k + 2 := by
    show Tz (Tz^[ 11 ] (302 + 16384 * k)) = _
    rw [h11]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h13 : Tz^[ 13 ] (302 + 16384 * k) = 54 * k + 1 := by
    show Tz (Tz^[ 12 ] (302 + 16384 * k)) = _
    rw [h12]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h14 : Tz^[ 14 ] (302 + 16384 * k) = 81 * k + 2 := by
    show Tz (Tz^[ 13 ] (302 + 16384 * k)) = _
    rw [h13]; rw [Tz_apply]; split_ifs with hif <;> omega
  omega

/-- Terminal merge clock 14, J = 8193 + 16384k: T^14 (J - 1) = 3 * k + 2. -/
theorem terminal_merge_8193 (k : ℤ) : Tz^[14] (8192 + 16384 * k) = 3 * k + 2 := by
  have h0 : Tz^[0] (8192 + 16384 * k) = 16384 * k + 8192 := by simp; ring
  have h1 : Tz^[ 1 ] (8192 + 16384 * k) = 8192 * k + 4096 := by
    show Tz (Tz^[ 0 ] (8192 + 16384 * k)) = _
    rw [h0]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h2 : Tz^[ 2 ] (8192 + 16384 * k) = 4096 * k + 2048 := by
    show Tz (Tz^[ 1 ] (8192 + 16384 * k)) = _
    rw [h1]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h3 : Tz^[ 3 ] (8192 + 16384 * k) = 2048 * k + 1024 := by
    show Tz (Tz^[ 2 ] (8192 + 16384 * k)) = _
    rw [h2]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h4 : Tz^[ 4 ] (8192 + 16384 * k) = 1024 * k + 512 := by
    show Tz (Tz^[ 3 ] (8192 + 16384 * k)) = _
    rw [h3]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h5 : Tz^[ 5 ] (8192 + 16384 * k) = 512 * k + 256 := by
    show Tz (Tz^[ 4 ] (8192 + 16384 * k)) = _
    rw [h4]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h6 : Tz^[ 6 ] (8192 + 16384 * k) = 256 * k + 128 := by
    show Tz (Tz^[ 5 ] (8192 + 16384 * k)) = _
    rw [h5]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h7 : Tz^[ 7 ] (8192 + 16384 * k) = 128 * k + 64 := by
    show Tz (Tz^[ 6 ] (8192 + 16384 * k)) = _
    rw [h6]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h8 : Tz^[ 8 ] (8192 + 16384 * k) = 64 * k + 32 := by
    show Tz (Tz^[ 7 ] (8192 + 16384 * k)) = _
    rw [h7]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h9 : Tz^[ 9 ] (8192 + 16384 * k) = 32 * k + 16 := by
    show Tz (Tz^[ 8 ] (8192 + 16384 * k)) = _
    rw [h8]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h10 : Tz^[ 10 ] (8192 + 16384 * k) = 16 * k + 8 := by
    show Tz (Tz^[ 9 ] (8192 + 16384 * k)) = _
    rw [h9]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h11 : Tz^[ 11 ] (8192 + 16384 * k) = 8 * k + 4 := by
    show Tz (Tz^[ 10 ] (8192 + 16384 * k)) = _
    rw [h10]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h12 : Tz^[ 12 ] (8192 + 16384 * k) = 4 * k + 2 := by
    show Tz (Tz^[ 11 ] (8192 + 16384 * k)) = _
    rw [h11]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h13 : Tz^[ 13 ] (8192 + 16384 * k) = 2 * k + 1 := by
    show Tz (Tz^[ 12 ] (8192 + 16384 * k)) = _
    rw [h12]; rw [Tz_apply]; split_ifs with hif <;> omega
  have h14 : Tz^[ 14 ] (8192 + 16384 * k) = 3 * k + 2 := by
    show Tz (Tz^[ 13 ] (8192 + 16384 * k)) = _
    rw [h13]; rw [Tz_apply]; split_ifs with hif <;> omega
  omega

end CollatzConjecture.ReturnPairCore
