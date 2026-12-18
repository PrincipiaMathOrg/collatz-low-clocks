import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard1

/-! OddPaidSource23P11 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P11

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P11_of_mod {q : ℕ}
    (hq : q % 32768 = 145 ∨
      q % 32768 = 334 ∨
      q % 32768 = 425 ∨
      q % 32768 = 430 ∨
      q % 32768 = 973 ∨
      q % 32768 = 1057 ∨
      q % 32768 = 1065 ∨
      q % 32768 = 1182 ∨
      q % 32768 = 1201 ∨
      q % 32768 = 1373 ∨
      q % 32768 = 1481 ∨
      q % 32768 = 1782 ∨
      q % 32768 = 1822 ∨
      q % 32768 = 1841 ∨
      q % 32768 = 2163 ∨
      q % 32768 = 3830 ∨
      q % 32768 = 3870 ∨
      q % 32768 = 4241 ∨
      q % 32768 = 4430 ∨
      q % 32768 = 4521 ∨
      q % 32768 = 4526 ∨
      q % 32768 = 5069 ∨
      q % 32768 = 5153 ∨
      q % 32768 = 5161 ∨
      q % 32768 = 5278 ∨
      q % 32768 = 5297 ∨
      q % 32768 = 5469 ∨
      q % 32768 = 5577 ∨
      q % 32768 = 5878 ∨
      q % 32768 = 5918 ∨
      q % 32768 = 5937 ∨
      q % 32768 = 6259 ∨
      q % 32768 = 7926 ∨
      q % 32768 = 7966 ∨
      q % 32768 = 8337 ∨
      q % 32768 = 8526 ∨
      q % 32768 = 8617 ∨
      q % 32768 = 8622 ∨
      q % 32768 = 9165 ∨
      q % 32768 = 9249 ∨
      q % 32768 = 9257 ∨
      q % 32768 = 9374 ∨
      q % 32768 = 9393 ∨
      q % 32768 = 9565 ∨
      q % 32768 = 9673 ∨
      q % 32768 = 9974 ∨
      q % 32768 = 10014 ∨
      q % 32768 = 10033 ∨
      q % 32768 = 10355 ∨
      q % 32768 = 12022 ∨
      q % 32768 = 12062 ∨
      q % 32768 = 12433 ∨
      q % 32768 = 12622 ∨
      q % 32768 = 12713 ∨
      q % 32768 = 12718 ∨
      q % 32768 = 13261 ∨
      q % 32768 = 13345 ∨
      q % 32768 = 13353 ∨
      q % 32768 = 13470 ∨
      q % 32768 = 13489) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P11_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 145 ∨
      q % 32768 = 334 ∨
      q % 32768 = 425 ∨
      q % 32768 = 430 ∨
      q % 32768 = 973 ∨
      q % 32768 = 1057 ∨
      q % 32768 = 1065 ∨
      q % 32768 = 1182 ∨
      q % 32768 = 1201 ∨
      q % 32768 = 1373 ∨
      q % 32768 = 1481 ∨
      q % 32768 = 1782 ∨
      q % 32768 = 1822 ∨
      q % 32768 = 1841 ∨
      q % 32768 = 2163 ∨
      q % 32768 = 3830 ∨
      q % 32768 = 3870 ∨
      q % 32768 = 4241 ∨
      q % 32768 = 4430 ∨
      q % 32768 = 4521 ∨
      q % 32768 = 4526 ∨
      q % 32768 = 5069 ∨
      q % 32768 = 5153 ∨
      q % 32768 = 5161 ∨
      q % 32768 = 5278 ∨
      q % 32768 = 5297 ∨
      q % 32768 = 5469 ∨
      q % 32768 = 5577 ∨
      q % 32768 = 5878 ∨
      q % 32768 = 5918 ∨
      q % 32768 = 5937 ∨
      q % 32768 = 6259 ∨
      q % 32768 = 7926 ∨
      q % 32768 = 7966 ∨
      q % 32768 = 8337 ∨
      q % 32768 = 8526 ∨
      q % 32768 = 8617 ∨
      q % 32768 = 8622 ∨
      q % 32768 = 9165 ∨
      q % 32768 = 9249 ∨
      q % 32768 = 9257 ∨
      q % 32768 = 9374 ∨
      q % 32768 = 9393 ∨
      q % 32768 = 9565 ∨
      q % 32768 = 9673 ∨
      q % 32768 = 9974 ∨
      q % 32768 = 10014 ∨
      q % 32768 = 10033 ∨
      q % 32768 = 10355 ∨
      q % 32768 = 12022 ∨
      q % 32768 = 12062 ∨
      q % 32768 = 12433 ∨
      q % 32768 = 12622 ∨
      q % 32768 = 12713 ∨
      q % 32768 = 12718 ∨
      q % 32768 = 13261 ∨
      q % 32768 = 13345 ∨
      q % 32768 = 13353 ∨
      q % 32768 = 13470 ∨
      q % 32768 = 13489) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P11_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P11_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 145 ∨
      q % 32768 = 334 ∨
      q % 32768 = 425 ∨
      q % 32768 = 430 ∨
      q % 32768 = 973 ∨
      q % 32768 = 1057 ∨
      q % 32768 = 1065 ∨
      q % 32768 = 1182 ∨
      q % 32768 = 1201 ∨
      q % 32768 = 1373 ∨
      q % 32768 = 1481 ∨
      q % 32768 = 1782 ∨
      q % 32768 = 1822 ∨
      q % 32768 = 1841 ∨
      q % 32768 = 2163 ∨
      q % 32768 = 3830 ∨
      q % 32768 = 3870 ∨
      q % 32768 = 4241 ∨
      q % 32768 = 4430 ∨
      q % 32768 = 4521 ∨
      q % 32768 = 4526 ∨
      q % 32768 = 5069 ∨
      q % 32768 = 5153 ∨
      q % 32768 = 5161 ∨
      q % 32768 = 5278 ∨
      q % 32768 = 5297 ∨
      q % 32768 = 5469 ∨
      q % 32768 = 5577 ∨
      q % 32768 = 5878 ∨
      q % 32768 = 5918 ∨
      q % 32768 = 5937 ∨
      q % 32768 = 6259 ∨
      q % 32768 = 7926 ∨
      q % 32768 = 7966 ∨
      q % 32768 = 8337 ∨
      q % 32768 = 8526 ∨
      q % 32768 = 8617 ∨
      q % 32768 = 8622 ∨
      q % 32768 = 9165 ∨
      q % 32768 = 9249 ∨
      q % 32768 = 9257 ∨
      q % 32768 = 9374 ∨
      q % 32768 = 9393 ∨
      q % 32768 = 9565 ∨
      q % 32768 = 9673 ∨
      q % 32768 = 9974 ∨
      q % 32768 = 10014 ∨
      q % 32768 = 10033 ∨
      q % 32768 = 10355 ∨
      q % 32768 = 12022 ∨
      q % 32768 = 12062 ∨
      q % 32768 = 12433 ∨
      q % 32768 = 12622 ∨
      q % 32768 = 12713 ∨
      q % 32768 = 12718 ∨
      q % 32768 = 13261 ∨
      q % 32768 = 13345 ∨
      q % 32768 = 13353 ∨
      q % 32768 = 13470 ∨
      q % 32768 = 13489) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P11_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P11
