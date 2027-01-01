import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard2

/-! OddPaidSource23P15 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P15

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P15_of_mod {q : ℕ}
    (hq : q % 32768 = 23101 ∨
      q % 32768 = 23197 ∨
      q % 32768 = 23385 ∨
      q % 32768 = 24617 ∨
      q % 32768 = 24925 ∨
      q % 32768 = 25306 ∨
      q % 32768 = 25846 ∨
      q % 32768 = 25886 ∨
      q % 32768 = 25969 ∨
      q % 32768 = 26339 ∨
      q % 32768 = 26457 ∨
      q % 32768 = 26657 ∨
      q % 32768 = 26870 ∨
      q % 32768 = 26910 ∨
      q % 32768 = 27157 ∨
      q % 32768 = 27197 ∨
      q % 32768 = 27293 ∨
      q % 32768 = 27481 ∨
      q % 32768 = 30966 ∨
      q % 32768 = 31006 ∨
      q % 32768 = 31253 ∨
      q % 32768 = 31293 ∨
      q % 32768 = 31389 ∨
      q % 32768 = 31577) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P15_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 23101 ∨
      q % 32768 = 23197 ∨
      q % 32768 = 23385 ∨
      q % 32768 = 24617 ∨
      q % 32768 = 24925 ∨
      q % 32768 = 25306 ∨
      q % 32768 = 25846 ∨
      q % 32768 = 25886 ∨
      q % 32768 = 25969 ∨
      q % 32768 = 26339 ∨
      q % 32768 = 26457 ∨
      q % 32768 = 26657 ∨
      q % 32768 = 26870 ∨
      q % 32768 = 26910 ∨
      q % 32768 = 27157 ∨
      q % 32768 = 27197 ∨
      q % 32768 = 27293 ∨
      q % 32768 = 27481 ∨
      q % 32768 = 30966 ∨
      q % 32768 = 31006 ∨
      q % 32768 = 31253 ∨
      q % 32768 = 31293 ∨
      q % 32768 = 31389 ∨
      q % 32768 = 31577) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P15_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P15_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 23101 ∨
      q % 32768 = 23197 ∨
      q % 32768 = 23385 ∨
      q % 32768 = 24617 ∨
      q % 32768 = 24925 ∨
      q % 32768 = 25306 ∨
      q % 32768 = 25846 ∨
      q % 32768 = 25886 ∨
      q % 32768 = 25969 ∨
      q % 32768 = 26339 ∨
      q % 32768 = 26457 ∨
      q % 32768 = 26657 ∨
      q % 32768 = 26870 ∨
      q % 32768 = 26910 ∨
      q % 32768 = 27157 ∨
      q % 32768 = 27197 ∨
      q % 32768 = 27293 ∨
      q % 32768 = 27481 ∨
      q % 32768 = 30966 ∨
      q % 32768 = 31006 ∨
      q % 32768 = 31253 ∨
      q % 32768 = 31293 ∨
      q % 32768 = 31389 ∨
      q % 32768 = 31577) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P15_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P15
