import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty

/-! OddPaidSource23P03 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P03

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P03_of_mod {q : ℕ}
    (hq : q % 32768 = 30857 ∨
      q % 32768 = 31113 ∨
      q % 32768 = 31369 ∨
      q % 32768 = 31625 ∨
      q % 32768 = 31881 ∨
      q % 32768 = 32137 ∨
      q % 32768 = 32393 ∨
      q % 32768 = 32649) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k

theorem paid23P03_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 30857 ∨
      q % 32768 = 31113 ∨
      q % 32768 = 31369 ∨
      q % 32768 = 31625 ∨
      q % 32768 = 31881 ∨
      q % 32768 = 32137 ∨
      q % 32768 = 32393 ∨
      q % 32768 = 32649) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P03_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P03_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 30857 ∨
      q % 32768 = 31113 ∨
      q % 32768 = 31369 ∨
      q % 32768 = 31625 ∨
      q % 32768 = 31881 ∨
      q % 32768 = 32137 ∨
      q % 32768 = 32393 ∨
      q % 32768 = 32649) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P03_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P03
