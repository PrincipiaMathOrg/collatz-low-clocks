import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard14

/-! OddPaidSource23P27 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P27

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P27_of_mod {q : ℕ}
    (hq : q % 32768 = 13401 ∨
      q % 32768 = 13453 ∨
      q % 32768 = 13537 ∨
      q % 32768 = 13929 ∨
      q % 32768 = 14134 ∨
      q % 32768 = 14195 ∨
      q % 32768 = 14241 ∨
      q % 32768 = 15142 ∨
      q % 32768 = 15226 ∨
      q % 32768 = 15381 ∨
      q % 32768 = 15409 ∨
      q % 32768 = 15430 ∨
      q % 32768 = 15482 ∨
      q % 32768 = 15646 ∨
      q % 32768 = 15694) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 13401 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_13401 k).1, (OddMeeting23Shard14.meet23_13401 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13453 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_13453 k).1, (OddMeeting23Shard14.meet23_13453 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13537 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_13537 k).1, (OddMeeting23Shard14.meet23_13537 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 13929 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_13929 k).1, (OddMeeting23Shard14.meet23_13929 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14134 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_14134 k).1, (OddMeeting23Shard14.meet23_14134 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14195 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_14195 k).1, (OddMeeting23Shard14.meet23_14195 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 14241 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_14241 k).1, (OddMeeting23Shard14.meet23_14241 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15142 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15142 k).1, (OddMeeting23Shard14.meet23_15142 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15226 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15226 k).1, (OddMeeting23Shard14.meet23_15226 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15381 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15381 k).1, (OddMeeting23Shard14.meet23_15381 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15409 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15409 k).1, (OddMeeting23Shard14.meet23_15409 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15430 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15430 k).1, (OddMeeting23Shard14.meet23_15430 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15482 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15482 k).1, (OddMeeting23Shard14.meet23_15482 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15646 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15646 k).1, (OddMeeting23Shard14.meet23_15646 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15694 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard14.meet23_15694 k).1, (OddMeeting23Shard14.meet23_15694 k).2]⟩

theorem paid23P27_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 13401 ∨
      q % 32768 = 13453 ∨
      q % 32768 = 13537 ∨
      q % 32768 = 13929 ∨
      q % 32768 = 14134 ∨
      q % 32768 = 14195 ∨
      q % 32768 = 14241 ∨
      q % 32768 = 15142 ∨
      q % 32768 = 15226 ∨
      q % 32768 = 15381 ∨
      q % 32768 = 15409 ∨
      q % 32768 = 15430 ∨
      q % 32768 = 15482 ∨
      q % 32768 = 15646 ∨
      q % 32768 = 15694) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P27_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P27_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 13401 ∨
      q % 32768 = 13453 ∨
      q % 32768 = 13537 ∨
      q % 32768 = 13929 ∨
      q % 32768 = 14134 ∨
      q % 32768 = 14195 ∨
      q % 32768 = 14241 ∨
      q % 32768 = 15142 ∨
      q % 32768 = 15226 ∨
      q % 32768 = 15381 ∨
      q % 32768 = 15409 ∨
      q % 32768 = 15430 ∨
      q % 32768 = 15482 ∨
      q % 32768 = 15646 ∨
      q % 32768 = 15694) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P27_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P27
