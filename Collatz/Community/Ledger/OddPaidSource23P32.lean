import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard19

/-! OddPaidSource23P32 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P32

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P32_of_mod {q : ℕ}
    (hq : q % 32768 = 26921 ∨
      q % 32768 = 27187 ∨
      q % 32768 = 27219 ∨
      q % 32768 = 27245 ∨
      q % 32768 = 27329 ∨
      q % 32768 = 27425 ∨
      q % 32768 = 27441 ∨
      q % 32768 = 27585 ∨
      q % 32768 = 27726 ∨
      q % 32768 = 27877 ∨
      q % 32768 = 28275 ∨
      q % 32768 = 28894 ∨
      q % 32768 = 28992 ∨
      q % 32768 = 29166 ∨
      q % 32768 = 29366) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 26921 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_26921 k).1, (OddMeeting23Shard19.meet23_26921 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27187 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27187 k).1, (OddMeeting23Shard19.meet23_27187 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27219 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27219 k).1, (OddMeeting23Shard19.meet23_27219 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27245 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27245 k).1, (OddMeeting23Shard19.meet23_27245 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27329 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27329 k).1, (OddMeeting23Shard19.meet23_27329 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27425 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27425 k).1, (OddMeeting23Shard19.meet23_27425 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27441 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27441 k).1, (OddMeeting23Shard19.meet23_27441 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27585 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27585 k).1, (OddMeeting23Shard19.meet23_27585 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27726 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27726 k).1, (OddMeeting23Shard19.meet23_27726 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 27877 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_27877 k).1, (OddMeeting23Shard19.meet23_27877 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 28275 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_28275 k).1, (OddMeeting23Shard19.meet23_28275 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 28894 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_28894 k).1, (OddMeeting23Shard19.meet23_28894 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 28992 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_28992 k).1, (OddMeeting23Shard19.meet23_28992 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 29166 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_29166 k).1, (OddMeeting23Shard19.meet23_29166 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 29366 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard19.meet23_29366 k).1, (OddMeeting23Shard19.meet23_29366 k).2]⟩

theorem paid23P32_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 26921 ∨
      q % 32768 = 27187 ∨
      q % 32768 = 27219 ∨
      q % 32768 = 27245 ∨
      q % 32768 = 27329 ∨
      q % 32768 = 27425 ∨
      q % 32768 = 27441 ∨
      q % 32768 = 27585 ∨
      q % 32768 = 27726 ∨
      q % 32768 = 27877 ∨
      q % 32768 = 28275 ∨
      q % 32768 = 28894 ∨
      q % 32768 = 28992 ∨
      q % 32768 = 29166 ∨
      q % 32768 = 29366) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P32_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P32_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 26921 ∨
      q % 32768 = 27187 ∨
      q % 32768 = 27219 ∨
      q % 32768 = 27245 ∨
      q % 32768 = 27329 ∨
      q % 32768 = 27425 ∨
      q % 32768 = 27441 ∨
      q % 32768 = 27585 ∨
      q % 32768 = 27726 ∨
      q % 32768 = 27877 ∨
      q % 32768 = 28275 ∨
      q % 32768 = 28894 ∨
      q % 32768 = 28992 ∨
      q % 32768 = 29166 ∨
      q % 32768 = 29366) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P32_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P32
