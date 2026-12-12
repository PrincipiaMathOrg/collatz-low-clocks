import Collatz.Community.Ledger.TriplingBandForwardTrace

namespace CollatzConjecture.TriplingSubWalletTraceData

open TriplingBandForwardTrace
open TriplingOrbitComponentResidual (upper)

/-- The square cap suffices in the finite range except at these two parents. -/
def testedCap (B : ℕ) : ℕ :=
  if B = 10 ∨ B = 72154 then 3 * B ^ 2 else B ^ 2

theorem testedCap_le_tripled (B : ℕ) : testedCap B ≤ 3 * B ^ 2 := by
  unfold testedCap
  split <;> omega

theorem testedCap_eq_square {B : ℕ} (h₁ : B ≠ 10) (h₂ : B ≠ 72154) :
    testedCap B = B ^ 2 := ite_eq_right (by simp [h₁, h₂])

private def checkOne (k : ℕ) : Bool :=
  let B := 10 + 144 * k
  hitWithin (testedCap B) 1 260 B && hitWithin (testedCap B) 1 260 (upper B)

private def checkRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne start && checkRange (start + 1) n

private theorem range_sound {start n k : ℕ} (done : checkRange start n = true)
    (lo : start ≤ k) (hi : k < start+n) : checkOne k = true := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    have both := Bool.and_eq_true_iff.mp done
    by_cases he : k = start
    · simpa only [he] using both.1
    · exact ih both.2 (by omega) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block0 : checkRange 0 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block1 : checkRange 256 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block2 : checkRange 512 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block3 : checkRange 768 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block4 : checkRange 1024 256 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block5 : checkRange 1280 86 = true := by decide +kernel

private theorem checked {k : ℕ} (hk : k < 1366) : checkOne k = true := by
  by_cases h0 : k < 256
  · exact range_sound block0 (by omega) (by omega)
  by_cases h1 : k < 512
  · exact range_sound block1 (by omega) (by omega)
  by_cases h2 : k < 768
  · exact range_sound block2 (by omega) (by omega)
  by_cases h3 : k < 1024
  · exact range_sound block3 (by omega) (by omega)
  by_cases h4 : k < 1280
  · exact range_sound block4 (by omega) (by omega)
  exact range_sound block5 (by omega) (by omega)

/-- Both arms have a checked ordinary trace to 1 for each index below the wallet threshold. -/
theorem indexed_hits {k : ℕ} (hk : k < 1366) :
    let B := 10 + 144 * k
    hitWithin (testedCap B) 1 260 B = true ∧
      hitWithin (testedCap B) 1 260 (upper B) = true :=
  Bool.and_eq_true_iff.mp (checked hk)

#print axioms indexed_hits

end CollatzConjecture.TriplingSubWalletTraceData
