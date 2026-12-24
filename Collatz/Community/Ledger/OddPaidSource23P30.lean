import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard17

/-! OddPaidSource23P30 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P30

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P30_of_mod {q : ℕ}
    (hq : q % 32768 = 21741 ∨
      q % 32768 = 21821 ∨
      q % 32768 = 21905 ∨
      q % 32768 = 22702 ∨
      q % 32768 = 22726 ∨
      q % 32768 = 22806 ∨
      q % 32768 = 22989 ∨
      q % 32768 = 23145 ∨
      q % 32768 = 23293 ∨
      q % 32768 = 23577 ∨
      q % 32768 = 23762 ∨
      q % 32768 = 23830 ∨
      q % 32768 = 24081 ∨
      q % 32768 = 24165 ∨
      q % 32768 = 24337) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 21741 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_21741 k).1, (OddMeeting23Shard17.meet23_21741 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 21821 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_21821 k).1, (OddMeeting23Shard17.meet23_21821 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 21905 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_21905 k).1, (OddMeeting23Shard17.meet23_21905 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 22702 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_22702 k).1, (OddMeeting23Shard17.meet23_22702 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 22726 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_22726 k).1, (OddMeeting23Shard17.meet23_22726 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 22806 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_22806 k).1, (OddMeeting23Shard17.meet23_22806 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 22989 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_22989 k).1, (OddMeeting23Shard17.meet23_22989 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 23145 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_23145 k).1, (OddMeeting23Shard17.meet23_23145 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 23293 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_23293 k).1, (OddMeeting23Shard17.meet23_23293 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 23577 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_23577 k).1, (OddMeeting23Shard17.meet23_23577 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 23762 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_23762 k).1, (OddMeeting23Shard17.meet23_23762 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 23830 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_23830 k).1, (OddMeeting23Shard17.meet23_23830 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 24081 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_24081 k).1, (OddMeeting23Shard17.meet23_24081 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 24165 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_24165 k).1, (OddMeeting23Shard17.meet23_24165 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 24337 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard17.meet23_24337 k).1, (OddMeeting23Shard17.meet23_24337 k).2]⟩

theorem paid23P30_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 21741 ∨
      q % 32768 = 21821 ∨
      q % 32768 = 21905 ∨
      q % 32768 = 22702 ∨
      q % 32768 = 22726 ∨
      q % 32768 = 22806 ∨
      q % 32768 = 22989 ∨
      q % 32768 = 23145 ∨
      q % 32768 = 23293 ∨
      q % 32768 = 23577 ∨
      q % 32768 = 23762 ∨
      q % 32768 = 23830 ∨
      q % 32768 = 24081 ∨
      q % 32768 = 24165 ∨
      q % 32768 = 24337) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P30_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P30_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 21741 ∨
      q % 32768 = 21821 ∨
      q % 32768 = 21905 ∨
      q % 32768 = 22702 ∨
      q % 32768 = 22726 ∨
      q % 32768 = 22806 ∨
      q % 32768 = 22989 ∨
      q % 32768 = 23145 ∨
      q % 32768 = 23293 ∨
      q % 32768 = 23577 ∨
      q % 32768 = 23762 ∨
      q % 32768 = 23830 ∨
      q % 32768 = 24081 ∨
      q % 32768 = 24165 ∨
      q % 32768 = 24337) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P30_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P30
