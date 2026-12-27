import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty

/-! OddPaidSource23P01 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P01

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P01_of_mod {q : ℕ}
    (hq : q % 32768 = 137 ∨
      q % 32768 = 393 ∨
      q % 32768 = 649 ∨
      q % 32768 = 905 ∨
      q % 32768 = 1161 ∨
      q % 32768 = 1417 ∨
      q % 32768 = 1673 ∨
      q % 32768 = 1929 ∨
      q % 32768 = 2185 ∨
      q % 32768 = 2441 ∨
      q % 32768 = 2697 ∨
      q % 32768 = 2953 ∨
      q % 32768 = 3209 ∨
      q % 32768 = 3465 ∨
      q % 32768 = 3721 ∨
      q % 32768 = 3977 ∨
      q % 32768 = 4233 ∨
      q % 32768 = 4489 ∨
      q % 32768 = 4745 ∨
      q % 32768 = 5001 ∨
      q % 32768 = 5257 ∨
      q % 32768 = 5513 ∨
      q % 32768 = 5769 ∨
      q % 32768 = 6025 ∨
      q % 32768 = 6281 ∨
      q % 32768 = 6537 ∨
      q % 32768 = 6793 ∨
      q % 32768 = 7049 ∨
      q % 32768 = 7305 ∨
      q % 32768 = 7561 ∨
      q % 32768 = 7817 ∨
      q % 32768 = 8073 ∨
      q % 32768 = 8329 ∨
      q % 32768 = 8585 ∨
      q % 32768 = 8841 ∨
      q % 32768 = 9097 ∨
      q % 32768 = 9353 ∨
      q % 32768 = 9609 ∨
      q % 32768 = 9865 ∨
      q % 32768 = 10121 ∨
      q % 32768 = 10377 ∨
      q % 32768 = 10633 ∨
      q % 32768 = 10889 ∨
      q % 32768 = 11145 ∨
      q % 32768 = 11401 ∨
      q % 32768 = 11657 ∨
      q % 32768 = 11913 ∨
      q % 32768 = 12169 ∨
      q % 32768 = 12425 ∨
      q % 32768 = 12681 ∨
      q % 32768 = 12937 ∨
      q % 32768 = 13193 ∨
      q % 32768 = 13449 ∨
      q % 32768 = 13705 ∨
      q % 32768 = 13961 ∨
      q % 32768 = 14217 ∨
      q % 32768 = 14473 ∨
      q % 32768 = 14729 ∨
      q % 32768 = 14985 ∨
      q % 32768 = 15241) :
    OriginalPaidRayResidual.Merged (2098 + 2304 * q) := by
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq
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
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k
  · obtain ⟨k, hk⟩ : ∃ k, q = 137 + 256 * k := ⟨q / 256, by omega⟩
    rw [hk]; exact OddPaidSource23Meet16.merged_137 k

theorem paid23P01_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 137 ∨
      q % 32768 = 393 ∨
      q % 32768 = 649 ∨
      q % 32768 = 905 ∨
      q % 32768 = 1161 ∨
      q % 32768 = 1417 ∨
      q % 32768 = 1673 ∨
      q % 32768 = 1929 ∨
      q % 32768 = 2185 ∨
      q % 32768 = 2441 ∨
      q % 32768 = 2697 ∨
      q % 32768 = 2953 ∨
      q % 32768 = 3209 ∨
      q % 32768 = 3465 ∨
      q % 32768 = 3721 ∨
      q % 32768 = 3977 ∨
      q % 32768 = 4233 ∨
      q % 32768 = 4489 ∨
      q % 32768 = 4745 ∨
      q % 32768 = 5001 ∨
      q % 32768 = 5257 ∨
      q % 32768 = 5513 ∨
      q % 32768 = 5769 ∨
      q % 32768 = 6025 ∨
      q % 32768 = 6281 ∨
      q % 32768 = 6537 ∨
      q % 32768 = 6793 ∨
      q % 32768 = 7049 ∨
      q % 32768 = 7305 ∨
      q % 32768 = 7561 ∨
      q % 32768 = 7817 ∨
      q % 32768 = 8073 ∨
      q % 32768 = 8329 ∨
      q % 32768 = 8585 ∨
      q % 32768 = 8841 ∨
      q % 32768 = 9097 ∨
      q % 32768 = 9353 ∨
      q % 32768 = 9609 ∨
      q % 32768 = 9865 ∨
      q % 32768 = 10121 ∨
      q % 32768 = 10377 ∨
      q % 32768 = 10633 ∨
      q % 32768 = 10889 ∨
      q % 32768 = 11145 ∨
      q % 32768 = 11401 ∨
      q % 32768 = 11657 ∨
      q % 32768 = 11913 ∨
      q % 32768 = 12169 ∨
      q % 32768 = 12425 ∨
      q % 32768 = 12681 ∨
      q % 32768 = 12937 ∨
      q % 32768 = 13193 ∨
      q % 32768 = 13449 ∨
      q % 32768 = 13705 ∨
      q % 32768 = 13961 ∨
      q % 32768 = 14217 ∨
      q % 32768 = 14473 ∨
      q % 32768 = 14729 ∨
      q % 32768 = 14985 ∨
      q % 32768 = 15241) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P01_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P01_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 137 ∨
      q % 32768 = 393 ∨
      q % 32768 = 649 ∨
      q % 32768 = 905 ∨
      q % 32768 = 1161 ∨
      q % 32768 = 1417 ∨
      q % 32768 = 1673 ∨
      q % 32768 = 1929 ∨
      q % 32768 = 2185 ∨
      q % 32768 = 2441 ∨
      q % 32768 = 2697 ∨
      q % 32768 = 2953 ∨
      q % 32768 = 3209 ∨
      q % 32768 = 3465 ∨
      q % 32768 = 3721 ∨
      q % 32768 = 3977 ∨
      q % 32768 = 4233 ∨
      q % 32768 = 4489 ∨
      q % 32768 = 4745 ∨
      q % 32768 = 5001 ∨
      q % 32768 = 5257 ∨
      q % 32768 = 5513 ∨
      q % 32768 = 5769 ∨
      q % 32768 = 6025 ∨
      q % 32768 = 6281 ∨
      q % 32768 = 6537 ∨
      q % 32768 = 6793 ∨
      q % 32768 = 7049 ∨
      q % 32768 = 7305 ∨
      q % 32768 = 7561 ∨
      q % 32768 = 7817 ∨
      q % 32768 = 8073 ∨
      q % 32768 = 8329 ∨
      q % 32768 = 8585 ∨
      q % 32768 = 8841 ∨
      q % 32768 = 9097 ∨
      q % 32768 = 9353 ∨
      q % 32768 = 9609 ∨
      q % 32768 = 9865 ∨
      q % 32768 = 10121 ∨
      q % 32768 = 10377 ∨
      q % 32768 = 10633 ∨
      q % 32768 = 10889 ∨
      q % 32768 = 11145 ∨
      q % 32768 = 11401 ∨
      q % 32768 = 11657 ∨
      q % 32768 = 11913 ∨
      q % 32768 = 12169 ∨
      q % 32768 = 12425 ∨
      q % 32768 = 12681 ∨
      q % 32768 = 12937 ∨
      q % 32768 = 13193 ∨
      q % 32768 = 13449 ∨
      q % 32768 = 13705 ∨
      q % 32768 = 13961 ∨
      q % 32768 = 14217 ∨
      q % 32768 = 14473 ∨
      q % 32768 = 14729 ∨
      q % 32768 = 14985 ∨
      q % 32768 = 15241) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P01_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P01
