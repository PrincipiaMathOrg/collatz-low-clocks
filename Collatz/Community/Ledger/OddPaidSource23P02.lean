import Mathlib
import Collatz.Community.Ledger.OddPaidSource23Meet16
import Collatz.Community.Ledger.PaidSourceEmpty

/-! OddPaidSource23P02 (lean-i, 2026-12-16, lean-a7f73cb203c8).
Odd-branch t23 Paid/Source-empty packaging; see delegate goal
and OddPaidSource23 assembly manifest. Sorry-free. -/

namespace CollatzConjecture.OddPaidSource23P02

open CollatzConjecture

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem merged23P02_of_mod {q : ℕ}
    (hq : q % 32768 = 15497 ∨
      q % 32768 = 15753 ∨
      q % 32768 = 16009 ∨
      q % 32768 = 16265 ∨
      q % 32768 = 16521 ∨
      q % 32768 = 16777 ∨
      q % 32768 = 17033 ∨
      q % 32768 = 17289 ∨
      q % 32768 = 17545 ∨
      q % 32768 = 17801 ∨
      q % 32768 = 18057 ∨
      q % 32768 = 18313 ∨
      q % 32768 = 18569 ∨
      q % 32768 = 18825 ∨
      q % 32768 = 19081 ∨
      q % 32768 = 19337 ∨
      q % 32768 = 19593 ∨
      q % 32768 = 19849 ∨
      q % 32768 = 20105 ∨
      q % 32768 = 20361 ∨
      q % 32768 = 20617 ∨
      q % 32768 = 20873 ∨
      q % 32768 = 21129 ∨
      q % 32768 = 21385 ∨
      q % 32768 = 21641 ∨
      q % 32768 = 21897 ∨
      q % 32768 = 22153 ∨
      q % 32768 = 22409 ∨
      q % 32768 = 22665 ∨
      q % 32768 = 22921 ∨
      q % 32768 = 23177 ∨
      q % 32768 = 23433 ∨
      q % 32768 = 23689 ∨
      q % 32768 = 23945 ∨
      q % 32768 = 24201 ∨
      q % 32768 = 24457 ∨
      q % 32768 = 24713 ∨
      q % 32768 = 24969 ∨
      q % 32768 = 25225 ∨
      q % 32768 = 25481 ∨
      q % 32768 = 25737 ∨
      q % 32768 = 25993 ∨
      q % 32768 = 26249 ∨
      q % 32768 = 26505 ∨
      q % 32768 = 26761 ∨
      q % 32768 = 27017 ∨
      q % 32768 = 27273 ∨
      q % 32768 = 27529 ∨
      q % 32768 = 27785 ∨
      q % 32768 = 28041 ∨
      q % 32768 = 28297 ∨
      q % 32768 = 28553 ∨
      q % 32768 = 28809 ∨
      q % 32768 = 29065 ∨
      q % 32768 = 29321 ∨
      q % 32768 = 29577 ∨
      q % 32768 = 29833 ∨
      q % 32768 = 30089 ∨
      q % 32768 = 30345 ∨
      q % 32768 = 30601) :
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

theorem paid23P02_of_mod (W : ℕ → ℕ) {q : ℕ}
    (hq : q % 32768 = 15497 ∨
      q % 32768 = 15753 ∨
      q % 32768 = 16009 ∨
      q % 32768 = 16265 ∨
      q % 32768 = 16521 ∨
      q % 32768 = 16777 ∨
      q % 32768 = 17033 ∨
      q % 32768 = 17289 ∨
      q % 32768 = 17545 ∨
      q % 32768 = 17801 ∨
      q % 32768 = 18057 ∨
      q % 32768 = 18313 ∨
      q % 32768 = 18569 ∨
      q % 32768 = 18825 ∨
      q % 32768 = 19081 ∨
      q % 32768 = 19337 ∨
      q % 32768 = 19593 ∨
      q % 32768 = 19849 ∨
      q % 32768 = 20105 ∨
      q % 32768 = 20361 ∨
      q % 32768 = 20617 ∨
      q % 32768 = 20873 ∨
      q % 32768 = 21129 ∨
      q % 32768 = 21385 ∨
      q % 32768 = 21641 ∨
      q % 32768 = 21897 ∨
      q % 32768 = 22153 ∨
      q % 32768 = 22409 ∨
      q % 32768 = 22665 ∨
      q % 32768 = 22921 ∨
      q % 32768 = 23177 ∨
      q % 32768 = 23433 ∨
      q % 32768 = 23689 ∨
      q % 32768 = 23945 ∨
      q % 32768 = 24201 ∨
      q % 32768 = 24457 ∨
      q % 32768 = 24713 ∨
      q % 32768 = 24969 ∨
      q % 32768 = 25225 ∨
      q % 32768 = 25481 ∨
      q % 32768 = 25737 ∨
      q % 32768 = 25993 ∨
      q % 32768 = 26249 ∨
      q % 32768 = 26505 ∨
      q % 32768 = 26761 ∨
      q % 32768 = 27017 ∨
      q % 32768 = 27273 ∨
      q % 32768 = 27529 ∨
      q % 32768 = 27785 ∨
      q % 32768 = 28041 ∨
      q % 32768 = 28297 ∨
      q % 32768 = 28553 ∨
      q % 32768 = 28809 ∨
      q % 32768 = 29065 ∨
      q % 32768 = 29321 ∨
      q % 32768 = 29577 ∨
      q % 32768 = 29833 ∨
      q % 32768 = 30089 ∨
      q % 32768 = 30345 ∨
      q % 32768 = 30601) :
    Row314CommonRank.Paid W (7 + 8 * q) := by
  have hm := merged23P02_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.paid_of_merged W (7 + 8 * q) (hpar ▸ hm)

theorem not_source23P02_of_mod (L : ℕ) {q : ℕ}
    (hq : q % 32768 = 15497 ∨
      q % 32768 = 15753 ∨
      q % 32768 = 16009 ∨
      q % 32768 = 16265 ∨
      q % 32768 = 16521 ∨
      q % 32768 = 16777 ∨
      q % 32768 = 17033 ∨
      q % 32768 = 17289 ∨
      q % 32768 = 17545 ∨
      q % 32768 = 17801 ∨
      q % 32768 = 18057 ∨
      q % 32768 = 18313 ∨
      q % 32768 = 18569 ∨
      q % 32768 = 18825 ∨
      q % 32768 = 19081 ∨
      q % 32768 = 19337 ∨
      q % 32768 = 19593 ∨
      q % 32768 = 19849 ∨
      q % 32768 = 20105 ∨
      q % 32768 = 20361 ∨
      q % 32768 = 20617 ∨
      q % 32768 = 20873 ∨
      q % 32768 = 21129 ∨
      q % 32768 = 21385 ∨
      q % 32768 = 21641 ∨
      q % 32768 = 21897 ∨
      q % 32768 = 22153 ∨
      q % 32768 = 22409 ∨
      q % 32768 = 22665 ∨
      q % 32768 = 22921 ∨
      q % 32768 = 23177 ∨
      q % 32768 = 23433 ∨
      q % 32768 = 23689 ∨
      q % 32768 = 23945 ∨
      q % 32768 = 24201 ∨
      q % 32768 = 24457 ∨
      q % 32768 = 24713 ∨
      q % 32768 = 24969 ∨
      q % 32768 = 25225 ∨
      q % 32768 = 25481 ∨
      q % 32768 = 25737 ∨
      q % 32768 = 25993 ∨
      q % 32768 = 26249 ∨
      q % 32768 = 26505 ∨
      q % 32768 = 26761 ∨
      q % 32768 = 27017 ∨
      q % 32768 = 27273 ∨
      q % 32768 = 27529 ∨
      q % 32768 = 27785 ∨
      q % 32768 = 28041 ∨
      q % 32768 = 28297 ∨
      q % 32768 = 28553 ∨
      q % 32768 = 28809 ∨
      q % 32768 = 29065 ∨
      q % 32768 = 29321 ∨
      q % 32768 = 29577 ∨
      q % 32768 = 29833 ∨
      q % 32768 = 30089 ∨
      q % 32768 = 30345 ∨
      q % 32768 = 30601) :
    ¬ Row314BinaryOutside.Source L (7 + 8 * q) := by
  have hm := merged23P02_of_mod hq
  have hpar : 82 + 288 * (7 + 8 * q) = 2098 + 2304 * q := by ring
  exact PaidSourceEmpty.not_source_of_merged L (7 + 8 * q) (hpar ▸ hm)

end CollatzConjecture.OddPaidSource23P02
