import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty
import Collatz.Community.Ledger.OddMeeting23Shard10

/-! OddPaidSource23P23 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P23

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P23_of_mod {q : ℕ}
    (hq : q % 32768 = 61 ∨
      q % 32768 = 841 ∨
      q % 32768 = 977 ∨
      q % 32768 = 1121 ∨
      q % 32768 = 1169 ∨
      q % 32768 = 1941 ∨
      q % 32768 = 2197 ∨
      q % 32768 = 2417 ∨
      q % 32768 = 2718 ∨
      q % 32768 = 2750 ∨
      q % 32768 = 2778 ∨
      q % 32768 = 15893 ∨
      q % 32768 = 15987 ∨
      q % 32768 = 16099 ∨
      q % 32768 = 16157 ∨
      q % 32768 = 32277 ∨
      q % 32768 = 32371 ∨
      q % 32768 = 32483 ∨
      q % 32768 = 32541) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 61 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_61 k).1, (OddMeeting23Shard10.meet23_61 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 841 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_841 k).1, (OddMeeting23Shard10.meet23_841 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 977 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_977 k).1, (OddMeeting23Shard10.meet23_977 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1121 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_1121 k).1, (OddMeeting23Shard10.meet23_1121 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1169 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_1169 k).1, (OddMeeting23Shard10.meet23_1169 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 1941 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_1941 k).1, (OddMeeting23Shard10.meet23_1941 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2197 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_2197 k).1, (OddMeeting23Shard10.meet23_2197 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2417 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_2417 k).1, (OddMeeting23Shard10.meet23_2417 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2718 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_2718 k).1, (OddMeeting23Shard10.meet23_2718 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2750 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_2750 k).1, (OddMeeting23Shard10.meet23_2750 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 2778 + 32768 * k := ⟨q / 32768, by omega⟩
    rw [hk]
    exact ⟨23, by rw [(OddMeeting23Shard10.meet23_2778 k).1, (OddMeeting23Shard10.meet23_2778 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15893 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_15893 k).1, (OddMeeting23Shard10.meet22_15893 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15987 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_15987 k).1, (OddMeeting23Shard10.meet22_15987 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16099 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_16099 k).1, (OddMeeting23Shard10.meet22_16099 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16157 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_16157 k).1, (OddMeeting23Shard10.meet22_16157 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15893 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_15893 k).1, (OddMeeting23Shard10.meet22_15893 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 15987 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_15987 k).1, (OddMeeting23Shard10.meet22_15987 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16099 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_16099 k).1, (OddMeeting23Shard10.meet22_16099 k).2]⟩
  · obtain ⟨k, hk⟩ : ∃ k, q = 16157 + 16384 * k := ⟨q / 16384, by omega⟩
    rw [hk]
    exact ⟨22, by rw [(OddMeeting23Shard10.meet22_16157 k).1, (OddMeeting23Shard10.meet22_16157 k).2]⟩

theorem paid23P23_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 61 ∨
      q % 32768 = 841 ∨
      q % 32768 = 977 ∨
      q % 32768 = 1121 ∨
      q % 32768 = 1169 ∨
      q % 32768 = 1941 ∨
      q % 32768 = 2197 ∨
      q % 32768 = 2417 ∨
      q % 32768 = 2718 ∨
      q % 32768 = 2750 ∨
      q % 32768 = 2778 ∨
      q % 32768 = 15893 ∨
      q % 32768 = 15987 ∨
      q % 32768 = 16099 ∨
      q % 32768 = 16157 ∨
      q % 32768 = 32277 ∨
      q % 32768 = 32371 ∨
      q % 32768 = 32483 ∨
      q % 32768 = 32541) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P23_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P23_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 61 ∨
      q % 32768 = 841 ∨
      q % 32768 = 977 ∨
      q % 32768 = 1121 ∨
      q % 32768 = 1169 ∨
      q % 32768 = 1941 ∨
      q % 32768 = 2197 ∨
      q % 32768 = 2417 ∨
      q % 32768 = 2718 ∨
      q % 32768 = 2750 ∨
      q % 32768 = 2778 ∨
      q % 32768 = 15893 ∨
      q % 32768 = 15987 ∨
      q % 32768 = 16099 ∨
      q % 32768 = 16157 ∨
      q % 32768 = 32277 ∨
      q % 32768 = 32371 ∨
      q % 32768 = 32483 ∨
      q % 32768 = 32541) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P23_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P23
