import Mathlib
import Collatz.Community.Ledger.OddStepCertificate

/-! # Odd-step certificates at `m = 2^29 + 1` for `0 < e < 47468`

`OddStepCertificate.test 536870913 e` holds for every `0 < e < 47468` (`cert`), checked in
ten kernel runs. So a shortcut cycle whose points all exceed `2^29` has at least `47468` odd steps
(`OddStepCertificate.odd_steps_ge`). The test first fails at `e = 47468` (`K = 75235`). -/

namespace CollatzConjecture.OddStepCertificateTwoPow29

open CollatzConjecture OddStepCertificate

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk0 : ∀ j < 5000, test 536870913 (1 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk1 : ∀ j < 5000, test 536870913 (5001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk2 : ∀ j < 5000, test 536870913 (10001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk3 : ∀ j < 5000, test 536870913 (15001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk4 : ∀ j < 5000, test 536870913 (20001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk5 : ∀ j < 5000, test 536870913 (25001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk6 : ∀ j < 5000, test 536870913 (30001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk7 : ∀ j < 5000, test 536870913 (35001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk8 : ∀ j < 5000, test 536870913 (40001 + j) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem chunk9 : ∀ j < 2467, test 536870913 (45001 + j) = true := by
  decide +kernel

theorem of_chunk {a n e : ℕ} (h : ∀ j < n, test 536870913 (a + j) = true) (ha : a ≤ e)
    (hb : e < a + n) : test 536870913 e = true := by
  have := h (e - a) (by omega)
  rwa [show a + (e - a) = e by omega] at this

theorem cert (e : ℕ) (h0 : 0 < e) (h1 : e < 47468) : test 536870913 e = true := by
  rcases Nat.lt_or_ge e 5001 with h | h
  · exact of_chunk chunk0 (by omega) (by omega)
  rcases Nat.lt_or_ge e 10001 with h | h
  · exact of_chunk chunk1 (by omega) (by omega)
  rcases Nat.lt_or_ge e 15001 with h | h
  · exact of_chunk chunk2 (by omega) (by omega)
  rcases Nat.lt_or_ge e 20001 with h | h
  · exact of_chunk chunk3 (by omega) (by omega)
  rcases Nat.lt_or_ge e 25001 with h | h
  · exact of_chunk chunk4 (by omega) (by omega)
  rcases Nat.lt_or_ge e 30001 with h | h
  · exact of_chunk chunk5 (by omega) (by omega)
  rcases Nat.lt_or_ge e 35001 with h | h
  · exact of_chunk chunk6 (by omega) (by omega)
  rcases Nat.lt_or_ge e 40001 with h | h
  · exact of_chunk chunk7 (by omega) (by omega)
  rcases Nat.lt_or_ge e 45001 with h | h
  · exact of_chunk chunk8 (by omega) (by omega)
  · exact of_chunk chunk9 (by omega) (by omega)

end CollatzConjecture.OddStepCertificateTwoPow29
