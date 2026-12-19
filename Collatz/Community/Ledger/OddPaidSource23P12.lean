import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard1

/-! OddPaidSource23P12 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P12

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P12_of_mod {q : ℕ}
    (hq : q % 32768 = 13661 ∨
      q % 32768 = 13769 ∨
      q % 32768 = 14070 ∨
      q % 32768 = 14110 ∨
      q % 32768 = 14129 ∨
      q % 32768 = 14451 ∨
      q % 32768 = 16118 ∨
      q % 32768 = 16158 ∨
      q % 32768 = 16529 ∨
      q % 32768 = 16718 ∨
      q % 32768 = 16809 ∨
      q % 32768 = 16814 ∨
      q % 32768 = 17357 ∨
      q % 32768 = 17441 ∨
      q % 32768 = 17449 ∨
      q % 32768 = 17566 ∨
      q % 32768 = 17585 ∨
      q % 32768 = 17757 ∨
      q % 32768 = 17865 ∨
      q % 32768 = 18166 ∨
      q % 32768 = 18206 ∨
      q % 32768 = 18225 ∨
      q % 32768 = 18547 ∨
      q % 32768 = 20214 ∨
      q % 32768 = 20254 ∨
      q % 32768 = 20625 ∨
      q % 32768 = 20814 ∨
      q % 32768 = 20905 ∨
      q % 32768 = 20910 ∨
      q % 32768 = 21453 ∨
      q % 32768 = 21537 ∨
      q % 32768 = 21545 ∨
      q % 32768 = 21662 ∨
      q % 32768 = 21681 ∨
      q % 32768 = 21853 ∨
      q % 32768 = 21961 ∨
      q % 32768 = 22262 ∨
      q % 32768 = 22302 ∨
      q % 32768 = 22321 ∨
      q % 32768 = 22643 ∨
      q % 32768 = 24310 ∨
      q % 32768 = 24350 ∨
      q % 32768 = 24721 ∨
      q % 32768 = 24910 ∨
      q % 32768 = 25001 ∨
      q % 32768 = 25006 ∨
      q % 32768 = 25549 ∨
      q % 32768 = 25633 ∨
      q % 32768 = 25641 ∨
      q % 32768 = 25758 ∨
      q % 32768 = 25777 ∨
      q % 32768 = 25949 ∨
      q % 32768 = 26057 ∨
      q % 32768 = 26358 ∨
      q % 32768 = 26398 ∨
      q % 32768 = 26417 ∨
      q % 32768 = 26739 ∨
      q % 32768 = 28406 ∨
      q % 32768 = 28446 ∨
      q % 32768 = 28817) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 1373 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1373 k).1, (OddMeeting23Shard1.meet20_1373 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1481 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1481 k).1, (OddMeeting23Shard1.meet20_1481 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1841 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1841 k).1, (OddMeeting23Shard1.meet20_1841 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2163 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_2163 k).1, (OddMeeting23Shard1.meet20_2163 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 145 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_145 k).1, (OddMeeting23Shard1.meet20_145 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_334 k).1, (OddMeeting23Shard1.meet20_334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 425 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_425 k).1, (OddMeeting23Shard1.meet20_425 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 430 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_430 k).1, (OddMeeting23Shard1.meet20_430 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 973 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_973 k).1, (OddMeeting23Shard1.meet20_973 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1057 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1057 k).1, (OddMeeting23Shard1.meet20_1057 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1065 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1065 k).1, (OddMeeting23Shard1.meet20_1065 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1182 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1182 k).1, (OddMeeting23Shard1.meet20_1182 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1201 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1201 k).1, (OddMeeting23Shard1.meet20_1201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1373 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1373 k).1, (OddMeeting23Shard1.meet20_1373 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1481 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1481 k).1, (OddMeeting23Shard1.meet20_1481 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1841 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1841 k).1, (OddMeeting23Shard1.meet20_1841 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2163 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_2163 k).1, (OddMeeting23Shard1.meet20_2163 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 145 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_145 k).1, (OddMeeting23Shard1.meet20_145 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_334 k).1, (OddMeeting23Shard1.meet20_334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 425 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_425 k).1, (OddMeeting23Shard1.meet20_425 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 430 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_430 k).1, (OddMeeting23Shard1.meet20_430 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 973 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_973 k).1, (OddMeeting23Shard1.meet20_973 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1057 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1057 k).1, (OddMeeting23Shard1.meet20_1057 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1065 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1065 k).1, (OddMeeting23Shard1.meet20_1065 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1182 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1182 k).1, (OddMeeting23Shard1.meet20_1182 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1201 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1201 k).1, (OddMeeting23Shard1.meet20_1201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1373 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1373 k).1, (OddMeeting23Shard1.meet20_1373 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1481 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1481 k).1, (OddMeeting23Shard1.meet20_1481 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1841 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1841 k).1, (OddMeeting23Shard1.meet20_1841 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2163 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_2163 k).1, (OddMeeting23Shard1.meet20_2163 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 145 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_145 k).1, (OddMeeting23Shard1.meet20_145 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_334 k).1, (OddMeeting23Shard1.meet20_334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 425 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_425 k).1, (OddMeeting23Shard1.meet20_425 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 430 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_430 k).1, (OddMeeting23Shard1.meet20_430 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 973 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_973 k).1, (OddMeeting23Shard1.meet20_973 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1057 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1057 k).1, (OddMeeting23Shard1.meet20_1057 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1065 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1065 k).1, (OddMeeting23Shard1.meet20_1065 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1182 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1182 k).1, (OddMeeting23Shard1.meet20_1182 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1201 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1201 k).1, (OddMeeting23Shard1.meet20_1201 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1373 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1373 k).1, (OddMeeting23Shard1.meet20_1373 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1481 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1481 k).1, (OddMeeting23Shard1.meet20_1481 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1841 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_1841 k).1, (OddMeeting23Shard1.meet20_1841 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2163 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_2163 k).1, (OddMeeting23Shard1.meet20_2163 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1782 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1782 k).1, (OddMeeting23Shard1.meet19_1782 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1822 + 2048 * k := ⟨q / 2048, by omega⟩
    rw [hk]
    exact ⟨19, by rw [(OddMeeting23Shard1.meet19_1822 k).1, (OddMeeting23Shard1.meet19_1822 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 145 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard1.meet20_145 k).1, (OddMeeting23Shard1.meet20_145 k).2]⟩

theorem paid23P12_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 13661 ∨
      q % 32768 = 13769 ∨
      q % 32768 = 14070 ∨
      q % 32768 = 14110 ∨
      q % 32768 = 14129 ∨
      q % 32768 = 14451 ∨
      q % 32768 = 16118 ∨
      q % 32768 = 16158 ∨
      q % 32768 = 16529 ∨
      q % 32768 = 16718 ∨
      q % 32768 = 16809 ∨
      q % 32768 = 16814 ∨
      q % 32768 = 17357 ∨
      q % 32768 = 17441 ∨
      q % 32768 = 17449 ∨
      q % 32768 = 17566 ∨
      q % 32768 = 17585 ∨
      q % 32768 = 17757 ∨
      q % 32768 = 17865 ∨
      q % 32768 = 18166 ∨
      q % 32768 = 18206 ∨
      q % 32768 = 18225 ∨
      q % 32768 = 18547 ∨
      q % 32768 = 20214 ∨
      q % 32768 = 20254 ∨
      q % 32768 = 20625 ∨
      q % 32768 = 20814 ∨
      q % 32768 = 20905 ∨
      q % 32768 = 20910 ∨
      q % 32768 = 21453 ∨
      q % 32768 = 21537 ∨
      q % 32768 = 21545 ∨
      q % 32768 = 21662 ∨
      q % 32768 = 21681 ∨
      q % 32768 = 21853 ∨
      q % 32768 = 21961 ∨
      q % 32768 = 22262 ∨
      q % 32768 = 22302 ∨
      q % 32768 = 22321 ∨
      q % 32768 = 22643 ∨
      q % 32768 = 24310 ∨
      q % 32768 = 24350 ∨
      q % 32768 = 24721 ∨
      q % 32768 = 24910 ∨
      q % 32768 = 25001 ∨
      q % 32768 = 25006 ∨
      q % 32768 = 25549 ∨
      q % 32768 = 25633 ∨
      q % 32768 = 25641 ∨
      q % 32768 = 25758 ∨
      q % 32768 = 25777 ∨
      q % 32768 = 25949 ∨
      q % 32768 = 26057 ∨
      q % 32768 = 26358 ∨
      q % 32768 = 26398 ∨
      q % 32768 = 26417 ∨
      q % 32768 = 26739 ∨
      q % 32768 = 28406 ∨
      q % 32768 = 28446 ∨
      q % 32768 = 28817) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P12_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P12_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 13661 ∨
      q % 32768 = 13769 ∨
      q % 32768 = 14070 ∨
      q % 32768 = 14110 ∨
      q % 32768 = 14129 ∨
      q % 32768 = 14451 ∨
      q % 32768 = 16118 ∨
      q % 32768 = 16158 ∨
      q % 32768 = 16529 ∨
      q % 32768 = 16718 ∨
      q % 32768 = 16809 ∨
      q % 32768 = 16814 ∨
      q % 32768 = 17357 ∨
      q % 32768 = 17441 ∨
      q % 32768 = 17449 ∨
      q % 32768 = 17566 ∨
      q % 32768 = 17585 ∨
      q % 32768 = 17757 ∨
      q % 32768 = 17865 ∨
      q % 32768 = 18166 ∨
      q % 32768 = 18206 ∨
      q % 32768 = 18225 ∨
      q % 32768 = 18547 ∨
      q % 32768 = 20214 ∨
      q % 32768 = 20254 ∨
      q % 32768 = 20625 ∨
      q % 32768 = 20814 ∨
      q % 32768 = 20905 ∨
      q % 32768 = 20910 ∨
      q % 32768 = 21453 ∨
      q % 32768 = 21537 ∨
      q % 32768 = 21545 ∨
      q % 32768 = 21662 ∨
      q % 32768 = 21681 ∨
      q % 32768 = 21853 ∨
      q % 32768 = 21961 ∨
      q % 32768 = 22262 ∨
      q % 32768 = 22302 ∨
      q % 32768 = 22321 ∨
      q % 32768 = 22643 ∨
      q % 32768 = 24310 ∨
      q % 32768 = 24350 ∨
      q % 32768 = 24721 ∨
      q % 32768 = 24910 ∨
      q % 32768 = 25001 ∨
      q % 32768 = 25006 ∨
      q % 32768 = 25549 ∨
      q % 32768 = 25633 ∨
      q % 32768 = 25641 ∨
      q % 32768 = 25758 ∨
      q % 32768 = 25777 ∨
      q % 32768 = 25949 ∨
      q % 32768 = 26057 ∨
      q % 32768 = 26358 ∨
      q % 32768 = 26398 ∨
      q % 32768 = 26417 ∨
      q % 32768 = 26739 ∨
      q % 32768 = 28406 ∨
      q % 32768 = 28446 ∨
      q % 32768 = 28817) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P12_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P12
