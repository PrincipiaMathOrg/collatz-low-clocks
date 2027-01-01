import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard6

/-! OddPaidSource23P19 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P19

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P19_of_mod {q : ℕ}
    (hq : q % 32768 = 3358 ∨
      q % 32768 = 3596 ∨
      q % 32768 = 3857 ∨
      q % 32768 = 3929 ∨
      q % 32768 = 4109 ∨
      q % 32768 = 4157 ∨
      q % 32768 = 4237 ∨
      q % 32768 = 4961 ∨
      q % 32768 = 5073 ∨
      q % 32768 = 5236 ∨
      q % 32768 = 5265 ∨
      q % 32768 = 5529 ∨
      q % 32768 = 5673 ∨
      q % 32768 = 5678 ∨
      q % 32768 = 5693 ∨
      q % 32768 = 19742 ∨
      q % 32768 = 19980 ∨
      q % 32768 = 20241 ∨
      q % 32768 = 20313 ∨
      q % 32768 = 20493 ∨
      q % 32768 = 20541 ∨
      q % 32768 = 20621 ∨
      q % 32768 = 21345 ∨
      q % 32768 = 21457 ∨
      q % 32768 = 21620 ∨
      q % 32768 = 21649 ∨
      q % 32768 = 21913 ∨
      q % 32768 = 22057 ∨
      q % 32768 = 22062 ∨
      q % 32768 = 22077) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 3358 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3358 k).1, (OddMeeting23Shard6.meet22_3358 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3596 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3596 k).1, (OddMeeting23Shard6.meet22_3596 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3857 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3857 k).1, (OddMeeting23Shard6.meet22_3857 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3929 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3929 k).1, (OddMeeting23Shard6.meet22_3929 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4109 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4109 k).1, (OddMeeting23Shard6.meet22_4109 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4157 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4157 k).1, (OddMeeting23Shard6.meet22_4157 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4237 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4237 k).1, (OddMeeting23Shard6.meet22_4237 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4961 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4961 k).1, (OddMeeting23Shard6.meet22_4961 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5073 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5073 k).1, (OddMeeting23Shard6.meet22_5073 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5236 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5236 k).1, (OddMeeting23Shard6.meet22_5236 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5265 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5265 k).1, (OddMeeting23Shard6.meet22_5265 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5529 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5529 k).1, (OddMeeting23Shard6.meet22_5529 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5673 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5673 k).1, (OddMeeting23Shard6.meet22_5673 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5678 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5678 k).1, (OddMeeting23Shard6.meet22_5678 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5693 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5693 k).1, (OddMeeting23Shard6.meet22_5693 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3358 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3358 k).1, (OddMeeting23Shard6.meet22_3358 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3596 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3596 k).1, (OddMeeting23Shard6.meet22_3596 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3857 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3857 k).1, (OddMeeting23Shard6.meet22_3857 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 3929 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_3929 k).1, (OddMeeting23Shard6.meet22_3929 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4109 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4109 k).1, (OddMeeting23Shard6.meet22_4109 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4157 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4157 k).1, (OddMeeting23Shard6.meet22_4157 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4237 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4237 k).1, (OddMeeting23Shard6.meet22_4237 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 4961 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_4961 k).1, (OddMeeting23Shard6.meet22_4961 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5073 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5073 k).1, (OddMeeting23Shard6.meet22_5073 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5236 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5236 k).1, (OddMeeting23Shard6.meet22_5236 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5265 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5265 k).1, (OddMeeting23Shard6.meet22_5265 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5529 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5529 k).1, (OddMeeting23Shard6.meet22_5529 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5673 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5673 k).1, (OddMeeting23Shard6.meet22_5673 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5678 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5678 k).1, (OddMeeting23Shard6.meet22_5678 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 5693 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard6.meet22_5693 k).1, (OddMeeting23Shard6.meet22_5693 k).2]⟩

theorem paid23P19_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 3358 ∨
      q % 32768 = 3596 ∨
      q % 32768 = 3857 ∨
      q % 32768 = 3929 ∨
      q % 32768 = 4109 ∨
      q % 32768 = 4157 ∨
      q % 32768 = 4237 ∨
      q % 32768 = 4961 ∨
      q % 32768 = 5073 ∨
      q % 32768 = 5236 ∨
      q % 32768 = 5265 ∨
      q % 32768 = 5529 ∨
      q % 32768 = 5673 ∨
      q % 32768 = 5678 ∨
      q % 32768 = 5693 ∨
      q % 32768 = 19742 ∨
      q % 32768 = 19980 ∨
      q % 32768 = 20241 ∨
      q % 32768 = 20313 ∨
      q % 32768 = 20493 ∨
      q % 32768 = 20541 ∨
      q % 32768 = 20621 ∨
      q % 32768 = 21345 ∨
      q % 32768 = 21457 ∨
      q % 32768 = 21620 ∨
      q % 32768 = 21649 ∨
      q % 32768 = 21913 ∨
      q % 32768 = 22057 ∨
      q % 32768 = 22062 ∨
      q % 32768 = 22077) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P19_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P19_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 3358 ∨
      q % 32768 = 3596 ∨
      q % 32768 = 3857 ∨
      q % 32768 = 3929 ∨
      q % 32768 = 4109 ∨
      q % 32768 = 4157 ∨
      q % 32768 = 4237 ∨
      q % 32768 = 4961 ∨
      q % 32768 = 5073 ∨
      q % 32768 = 5236 ∨
      q % 32768 = 5265 ∨
      q % 32768 = 5529 ∨
      q % 32768 = 5673 ∨
      q % 32768 = 5678 ∨
      q % 32768 = 5693 ∨
      q % 32768 = 19742 ∨
      q % 32768 = 19980 ∨
      q % 32768 = 20241 ∨
      q % 32768 = 20313 ∨
      q % 32768 = 20493 ∨
      q % 32768 = 20541 ∨
      q % 32768 = 20621 ∨
      q % 32768 = 21345 ∨
      q % 32768 = 21457 ∨
      q % 32768 = 21620 ∨
      q % 32768 = 21649 ∨
      q % 32768 = 21913 ∨
      q % 32768 = 22057 ∨
      q % 32768 = 22062 ∨
      q % 32768 = 22077) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P19_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P19
