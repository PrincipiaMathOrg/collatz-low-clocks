import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard16

/-! OddPaidSource23P29 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P29

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P29_of_mod {q : ℕ}
    (hq : q % 32768 = 19054 ∨
      q % 32768 = 19182 ∨
      q % 32768 = 19358 ∨
      q % 32768 = 19446 ∨
      q % 32768 = 19587 ∨
      q % 32768 = 19811 ∨
      q % 32768 = 19869 ∨
      q % 32768 = 20195 ∨
      q % 32768 = 20329 ∨
      q % 32768 = 20513 ∨
      q % 32768 = 20599 ∨
      q % 32768 = 20723 ∨
      q % 32768 = 20886 ∨
      q % 32768 = 21213 ∨
      q % 32768 = 21491) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 19054 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19054 k).1, (OddMeeting23Shard16.meet23_19054 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 19182 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19182 k).1, (OddMeeting23Shard16.meet23_19182 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 19358 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19358 k).1, (OddMeeting23Shard16.meet23_19358 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 19446 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19446 k).1, (OddMeeting23Shard16.meet23_19446 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 19587 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19587 k).1, (OddMeeting23Shard16.meet23_19587 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 19811 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19811 k).1, (OddMeeting23Shard16.meet23_19811 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 19869 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_19869 k).1, (OddMeeting23Shard16.meet23_19869 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 20195 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_20195 k).1, (OddMeeting23Shard16.meet23_20195 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 20329 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_20329 k).1, (OddMeeting23Shard16.meet23_20329 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 20513 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_20513 k).1, (OddMeeting23Shard16.meet23_20513 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 20599 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_20599 k).1, (OddMeeting23Shard16.meet23_20599 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 20723 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_20723 k).1, (OddMeeting23Shard16.meet23_20723 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 20886 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_20886 k).1, (OddMeeting23Shard16.meet23_20886 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 21213 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_21213 k).1, (OddMeeting23Shard16.meet23_21213 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 21491 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard16.meet23_21491 k).1, (OddMeeting23Shard16.meet23_21491 k).2]⟩

theorem paid23P29_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 19054 ∨
      q % 32768 = 19182 ∨
      q % 32768 = 19358 ∨
      q % 32768 = 19446 ∨
      q % 32768 = 19587 ∨
      q % 32768 = 19811 ∨
      q % 32768 = 19869 ∨
      q % 32768 = 20195 ∨
      q % 32768 = 20329 ∨
      q % 32768 = 20513 ∨
      q % 32768 = 20599 ∨
      q % 32768 = 20723 ∨
      q % 32768 = 20886 ∨
      q % 32768 = 21213 ∨
      q % 32768 = 21491) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P29_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P29_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 19054 ∨
      q % 32768 = 19182 ∨
      q % 32768 = 19358 ∨
      q % 32768 = 19446 ∨
      q % 32768 = 19587 ∨
      q % 32768 = 19811 ∨
      q % 32768 = 19869 ∨
      q % 32768 = 20195 ∨
      q % 32768 = 20329 ∨
      q % 32768 = 20513 ∨
      q % 32768 = 20599 ∨
      q % 32768 = 20723 ∨
      q % 32768 = 20886 ∨
      q % 32768 = 21213 ∨
      q % 32768 = 21491) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P29_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P29
