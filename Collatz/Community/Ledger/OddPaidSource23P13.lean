import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard1

/-! OddPaidSource23P13 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P13

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P13_of_mod {q : ℕ}
    (hq : q % 32768 = 29006 ∨
      q % 32768 = 29097 ∨
      q % 32768 = 29102 ∨
      q % 32768 = 29645 ∨
      q % 32768 = 29729 ∨
      q % 32768 = 29737 ∨
      q % 32768 = 29854 ∨
      q % 32768 = 29873 ∨
      q % 32768 = 30045 ∨
      q % 32768 = 30153 ∨
      q % 32768 = 30454 ∨
      q % 32768 = 30494 ∨
      q % 32768 = 30513 ∨
      q % 32768 = 30835 ∨
      q % 32768 = 32502 ∨
      q % 32768 = 32542) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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

theorem paid23P13_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 29006 ∨
      q % 32768 = 29097 ∨
      q % 32768 = 29102 ∨
      q % 32768 = 29645 ∨
      q % 32768 = 29729 ∨
      q % 32768 = 29737 ∨
      q % 32768 = 29854 ∨
      q % 32768 = 29873 ∨
      q % 32768 = 30045 ∨
      q % 32768 = 30153 ∨
      q % 32768 = 30454 ∨
      q % 32768 = 30494 ∨
      q % 32768 = 30513 ∨
      q % 32768 = 30835 ∨
      q % 32768 = 32502 ∨
      q % 32768 = 32542) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P13_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P13_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 29006 ∨
      q % 32768 = 29097 ∨
      q % 32768 = 29102 ∨
      q % 32768 = 29645 ∨
      q % 32768 = 29729 ∨
      q % 32768 = 29737 ∨
      q % 32768 = 29854 ∨
      q % 32768 = 29873 ∨
      q % 32768 = 30045 ∨
      q % 32768 = 30153 ∨
      q % 32768 = 30454 ∨
      q % 32768 = 30494 ∨
      q % 32768 = 30513 ∨
      q % 32768 = 30835 ∨
      q % 32768 = 32502 ∨
      q % 32768 = 32542) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P13_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P13
