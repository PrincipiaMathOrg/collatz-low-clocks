import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard2

/-! OddPaidSource23P14 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P14

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P14_of_mod {q : ℕ}
    (hq : q % 32768 = 41 ∨
      q % 32768 = 349 ∨
      q % 32768 = 730 ∨
      q % 32768 = 1270 ∨
      q % 32768 = 1310 ∨
      q % 32768 = 1393 ∨
      q % 32768 = 1763 ∨
      q % 32768 = 1881 ∨
      q % 32768 = 2081 ∨
      q % 32768 = 2294 ∨
      q % 32768 = 2334 ∨
      q % 32768 = 2581 ∨
      q % 32768 = 2621 ∨
      q % 32768 = 2717 ∨
      q % 32768 = 2905 ∨
      q % 32768 = 6390 ∨
      q % 32768 = 6430 ∨
      q % 32768 = 6677 ∨
      q % 32768 = 6717 ∨
      q % 32768 = 6813 ∨
      q % 32768 = 7001 ∨
      q % 32768 = 8233 ∨
      q % 32768 = 8541 ∨
      q % 32768 = 8922 ∨
      q % 32768 = 9462 ∨
      q % 32768 = 9502 ∨
      q % 32768 = 9585 ∨
      q % 32768 = 9955 ∨
      q % 32768 = 10073 ∨
      q % 32768 = 10273 ∨
      q % 32768 = 10486 ∨
      q % 32768 = 10526 ∨
      q % 32768 = 10773 ∨
      q % 32768 = 10813 ∨
      q % 32768 = 10909 ∨
      q % 32768 = 11097 ∨
      q % 32768 = 14582 ∨
      q % 32768 = 14622 ∨
      q % 32768 = 14869 ∨
      q % 32768 = 14909 ∨
      q % 32768 = 15005 ∨
      q % 32768 = 15193 ∨
      q % 32768 = 16425 ∨
      q % 32768 = 16733 ∨
      q % 32768 = 17114 ∨
      q % 32768 = 17654 ∨
      q % 32768 = 17694 ∨
      q % 32768 = 17777 ∨
      q % 32768 = 18147 ∨
      q % 32768 = 18265 ∨
      q % 32768 = 18465 ∨
      q % 32768 = 18678 ∨
      q % 32768 = 18718 ∨
      q % 32768 = 18965 ∨
      q % 32768 = 19005 ∨
      q % 32768 = 19101 ∨
      q % 32768 = 19289 ∨
      q % 32768 = 22774 ∨
      q % 32768 = 22814 ∨
      q % 32768 = 23061) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 41 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_41 k).1, (OddMeeting23Shard2.meet21_41 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 349 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_349 k).1, (OddMeeting23Shard2.meet21_349 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 730 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_730 k).1, (OddMeeting23Shard2.meet21_730 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1270 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1270 k).1, (OddMeeting23Shard2.meet21_1270 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1310 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1310 k).1, (OddMeeting23Shard2.meet21_1310 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1393 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1393 k).1, (OddMeeting23Shard2.meet21_1393 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1763 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1763 k).1, (OddMeeting23Shard2.meet21_1763 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1881 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1881 k).1, (OddMeeting23Shard2.meet21_1881 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2081 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_2081 k).1, (OddMeeting23Shard2.meet21_2081 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2294 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2294 k).1, (OddMeeting23Shard2.meet20_2294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2334 k).1, (OddMeeting23Shard2.meet20_2334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2581 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2581 k).1, (OddMeeting23Shard2.meet20_2581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2621 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2621 k).1, (OddMeeting23Shard2.meet20_2621 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2717 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2717 k).1, (OddMeeting23Shard2.meet20_2717 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2905 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2905 k).1, (OddMeeting23Shard2.meet20_2905 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2294 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2294 k).1, (OddMeeting23Shard2.meet20_2294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2334 k).1, (OddMeeting23Shard2.meet20_2334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2581 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2581 k).1, (OddMeeting23Shard2.meet20_2581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2621 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2621 k).1, (OddMeeting23Shard2.meet20_2621 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2717 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2717 k).1, (OddMeeting23Shard2.meet20_2717 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2905 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2905 k).1, (OddMeeting23Shard2.meet20_2905 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 41 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_41 k).1, (OddMeeting23Shard2.meet21_41 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 349 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_349 k).1, (OddMeeting23Shard2.meet21_349 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 730 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_730 k).1, (OddMeeting23Shard2.meet21_730 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1270 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1270 k).1, (OddMeeting23Shard2.meet21_1270 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1310 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1310 k).1, (OddMeeting23Shard2.meet21_1310 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1393 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1393 k).1, (OddMeeting23Shard2.meet21_1393 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1763 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1763 k).1, (OddMeeting23Shard2.meet21_1763 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1881 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1881 k).1, (OddMeeting23Shard2.meet21_1881 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2081 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_2081 k).1, (OddMeeting23Shard2.meet21_2081 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2294 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2294 k).1, (OddMeeting23Shard2.meet20_2294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2334 k).1, (OddMeeting23Shard2.meet20_2334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2581 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2581 k).1, (OddMeeting23Shard2.meet20_2581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2621 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2621 k).1, (OddMeeting23Shard2.meet20_2621 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2717 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2717 k).1, (OddMeeting23Shard2.meet20_2717 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2905 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2905 k).1, (OddMeeting23Shard2.meet20_2905 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2294 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2294 k).1, (OddMeeting23Shard2.meet20_2294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2334 k).1, (OddMeeting23Shard2.meet20_2334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2581 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2581 k).1, (OddMeeting23Shard2.meet20_2581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2621 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2621 k).1, (OddMeeting23Shard2.meet20_2621 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2717 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2717 k).1, (OddMeeting23Shard2.meet20_2717 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2905 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2905 k).1, (OddMeeting23Shard2.meet20_2905 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 41 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_41 k).1, (OddMeeting23Shard2.meet21_41 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 349 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_349 k).1, (OddMeeting23Shard2.meet21_349 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 730 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_730 k).1, (OddMeeting23Shard2.meet21_730 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1270 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1270 k).1, (OddMeeting23Shard2.meet21_1270 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1310 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1310 k).1, (OddMeeting23Shard2.meet21_1310 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1393 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1393 k).1, (OddMeeting23Shard2.meet21_1393 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1763 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1763 k).1, (OddMeeting23Shard2.meet21_1763 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1881 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_1881 k).1, (OddMeeting23Shard2.meet21_1881 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2081 + 8192 * k := ⟨q / 8192, by omega⟩
    rw [hk]
    exact ⟨21, by rw [(OddMeeting23Shard2.meet21_2081 k).1, (OddMeeting23Shard2.meet21_2081 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2294 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2294 k).1, (OddMeeting23Shard2.meet20_2294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2334 k).1, (OddMeeting23Shard2.meet20_2334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2581 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2581 k).1, (OddMeeting23Shard2.meet20_2581 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2621 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2621 k).1, (OddMeeting23Shard2.meet20_2621 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2717 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2717 k).1, (OddMeeting23Shard2.meet20_2717 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2905 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2905 k).1, (OddMeeting23Shard2.meet20_2905 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2294 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2294 k).1, (OddMeeting23Shard2.meet20_2294 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2334 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2334 k).1, (OddMeeting23Shard2.meet20_2334 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2581 + 4096 * k := ⟨q / 4096, by omega⟩
    rw [hk]
    exact ⟨20, by rw [(OddMeeting23Shard2.meet20_2581 k).1, (OddMeeting23Shard2.meet20_2581 k).2]⟩

theorem paid23P14_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 41 ∨
      q % 32768 = 349 ∨
      q % 32768 = 730 ∨
      q % 32768 = 1270 ∨
      q % 32768 = 1310 ∨
      q % 32768 = 1393 ∨
      q % 32768 = 1763 ∨
      q % 32768 = 1881 ∨
      q % 32768 = 2081 ∨
      q % 32768 = 2294 ∨
      q % 32768 = 2334 ∨
      q % 32768 = 2581 ∨
      q % 32768 = 2621 ∨
      q % 32768 = 2717 ∨
      q % 32768 = 2905 ∨
      q % 32768 = 6390 ∨
      q % 32768 = 6430 ∨
      q % 32768 = 6677 ∨
      q % 32768 = 6717 ∨
      q % 32768 = 6813 ∨
      q % 32768 = 7001 ∨
      q % 32768 = 8233 ∨
      q % 32768 = 8541 ∨
      q % 32768 = 8922 ∨
      q % 32768 = 9462 ∨
      q % 32768 = 9502 ∨
      q % 32768 = 9585 ∨
      q % 32768 = 9955 ∨
      q % 32768 = 10073 ∨
      q % 32768 = 10273 ∨
      q % 32768 = 10486 ∨
      q % 32768 = 10526 ∨
      q % 32768 = 10773 ∨
      q % 32768 = 10813 ∨
      q % 32768 = 10909 ∨
      q % 32768 = 11097 ∨
      q % 32768 = 14582 ∨
      q % 32768 = 14622 ∨
      q % 32768 = 14869 ∨
      q % 32768 = 14909 ∨
      q % 32768 = 15005 ∨
      q % 32768 = 15193 ∨
      q % 32768 = 16425 ∨
      q % 32768 = 16733 ∨
      q % 32768 = 17114 ∨
      q % 32768 = 17654 ∨
      q % 32768 = 17694 ∨
      q % 32768 = 17777 ∨
      q % 32768 = 18147 ∨
      q % 32768 = 18265 ∨
      q % 32768 = 18465 ∨
      q % 32768 = 18678 ∨
      q % 32768 = 18718 ∨
      q % 32768 = 18965 ∨
      q % 32768 = 19005 ∨
      q % 32768 = 19101 ∨
      q % 32768 = 19289 ∨
      q % 32768 = 22774 ∨
      q % 32768 = 22814 ∨
      q % 32768 = 23061) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P14_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P14_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 41 ∨
      q % 32768 = 349 ∨
      q % 32768 = 730 ∨
      q % 32768 = 1270 ∨
      q % 32768 = 1310 ∨
      q % 32768 = 1393 ∨
      q % 32768 = 1763 ∨
      q % 32768 = 1881 ∨
      q % 32768 = 2081 ∨
      q % 32768 = 2294 ∨
      q % 32768 = 2334 ∨
      q % 32768 = 2581 ∨
      q % 32768 = 2621 ∨
      q % 32768 = 2717 ∨
      q % 32768 = 2905 ∨
      q % 32768 = 6390 ∨
      q % 32768 = 6430 ∨
      q % 32768 = 6677 ∨
      q % 32768 = 6717 ∨
      q % 32768 = 6813 ∨
      q % 32768 = 7001 ∨
      q % 32768 = 8233 ∨
      q % 32768 = 8541 ∨
      q % 32768 = 8922 ∨
      q % 32768 = 9462 ∨
      q % 32768 = 9502 ∨
      q % 32768 = 9585 ∨
      q % 32768 = 9955 ∨
      q % 32768 = 10073 ∨
      q % 32768 = 10273 ∨
      q % 32768 = 10486 ∨
      q % 32768 = 10526 ∨
      q % 32768 = 10773 ∨
      q % 32768 = 10813 ∨
      q % 32768 = 10909 ∨
      q % 32768 = 11097 ∨
      q % 32768 = 14582 ∨
      q % 32768 = 14622 ∨
      q % 32768 = 14869 ∨
      q % 32768 = 14909 ∨
      q % 32768 = 15005 ∨
      q % 32768 = 15193 ∨
      q % 32768 = 16425 ∨
      q % 32768 = 16733 ∨
      q % 32768 = 17114 ∨
      q % 32768 = 17654 ∨
      q % 32768 = 17694 ∨
      q % 32768 = 17777 ∨
      q % 32768 = 18147 ∨
      q % 32768 = 18265 ∨
      q % 32768 = 18465 ∨
      q % 32768 = 18678 ∨
      q % 32768 = 18718 ∨
      q % 32768 = 18965 ∨
      q % 32768 = 19005 ∨
      q % 32768 = 19101 ∨
      q % 32768 = 19289 ∨
      q % 32768 = 22774 ∨
      q % 32768 = 22814 ∨
      q % 32768 = 23061) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P14_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P14
