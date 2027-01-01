import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard20

/-! OddPaidSource23P33 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P33

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P33_of_mod {q : ℕ}
    (hq : q % 32768 = 29902 ∨
      q % 32768 = 30369 ∨
      q % 32768 = 30390 ∨
      q % 32768 = 30497 ∨
      q % 32768 = 30673 ∨
      q % 32768 = 30937 ∨
      q % 32768 = 31025 ∨
      q % 32768 = 32510 ∨
      q % 32768 = 32533 ∨
      q % 32768 = 32717 ∨
      q % 32768 = 32730) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 29902 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_29902 k).1, (OddMeeting23Shard20.meet23_29902 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30369 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_30369 k).1, (OddMeeting23Shard20.meet23_30369 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30390 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_30390 k).1, (OddMeeting23Shard20.meet23_30390 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30497 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_30497 k).1, (OddMeeting23Shard20.meet23_30497 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30673 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_30673 k).1, (OddMeeting23Shard20.meet23_30673 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 30937 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_30937 k).1, (OddMeeting23Shard20.meet23_30937 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 31025 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_31025 k).1, (OddMeeting23Shard20.meet23_31025 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 32510 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_32510 k).1, (OddMeeting23Shard20.meet23_32510 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 32533 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_32533 k).1, (OddMeeting23Shard20.meet23_32533 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 32717 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_32717 k).1, (OddMeeting23Shard20.meet23_32717 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 32730 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard20.meet23_32730 k).1, (OddMeeting23Shard20.meet23_32730 k).2]⟩

theorem paid23P33_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 29902 ∨
      q % 32768 = 30369 ∨
      q % 32768 = 30390 ∨
      q % 32768 = 30497 ∨
      q % 32768 = 30673 ∨
      q % 32768 = 30937 ∨
      q % 32768 = 31025 ∨
      q % 32768 = 32510 ∨
      q % 32768 = 32533 ∨
      q % 32768 = 32717 ∨
      q % 32768 = 32730) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P33_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P33_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 29902 ∨
      q % 32768 = 30369 ∨
      q % 32768 = 30390 ∨
      q % 32768 = 30497 ∨
      q % 32768 = 30673 ∨
      q % 32768 = 30937 ∨
      q % 32768 = 31025 ∨
      q % 32768 = 32510 ∨
      q % 32768 = 32533 ∨
      q % 32768 = 32717 ∨
      q % 32768 = 32730) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P33_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P33
