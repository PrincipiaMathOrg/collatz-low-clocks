import Mathlib.Data.Nat.Log
import Collatz.Community.Ledger.DeepSliceSignedShort

/-! Detecting the integer checkpoints of the single-merge obstruction.
The logarithm finds the only possible interval, and the signed parent
test checks membership in the actual signed inverse tree. -/

namespace CollatzConjecture.DeepSliceMergeCheckpoint

open DeepSliceSignedShort

def centre (h : ℕ) : ℕ := 9593 * 3 ^ h

theorem separated (h : ℕ) : centre h ≤ centre (h + 1) - 2 ^ (h + 1) := by
  have hw : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by decide) _
  simp only [centre, pow_succ]
  omega

def bad (y : ℕ) : Bool :=
  if y = 9592 then true
  else if y < 9593 then false
  else
    let h := Nat.log 3 (y / 9593) + 1
    let c := centre h
    if c - 2 ^ h ≤ y ∧ y < c then endpointTest (4 * h) (c - y) h else false

theorem bad_of_checkpoint {y h v : ℕ} (hv : 0 < v) (hw : v ≤ 2 ^ h)
    (hy : y + v = centre h) (htest : endpointTest (4 * h) v h = true) :
    bad y = true := by
  cases h with
  | zero =>
    have hval : y = 9592 := by
      norm_num [centre] at hy hw
      omega
    simp [bad, hval]
  | succ h =>
    have hlow : centre h ≤ y := by have hg := separated h; omega
    have hc : 9593 ≤ centre h := by
      have hp : 0 < (3 : ℕ) ^ h := by positivity
      unfold centre
      omega
    have hlo : 3 ^ h ≤ y / 9593 := by
      apply (Nat.le_div_iff_mul_le (by decide)).2
      simpa [centre, Nat.mul_comm] using hlow
    have hhi : y / 9593 < 3 ^ (h + 1) := by
      apply (Nat.div_lt_iff_lt_mul (by decide)).2
      have hc' : y < centre (h + 1) := by omega
      simpa [centre, Nat.mul_comm] using hc'
    have hlog := Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
    have hy0 : y ≠ 9592 := by omega
    have hy1 : ¬ y < 9593 := by omega
    have hin : centre (h + 1) - 2 ^ (h + 1) ≤ y ∧ y < centre (h + 1) := by omega
    have hgap : centre (h + 1) - y = v := by omega
    simp [bad, hy0, hy1, hlog, hin, hgap, htest]

theorem bad_of_signed_prefix {k p y} (hp : Reach k p) (hy : y + p.value = centre p.doubles) :
    bad y = true := by
  obtain ⟨hv, _, _, hw, _⟩ := reach_bounds hp
  have hl := reach_length hp
  exact bad_of_checkpoint (by omega) hw hy (endpointTest_of_reach hp _ (by omega))

theorem zero_height_bad : bad 9592 = true := rfl

theorem residue_iff (m : ℕ) :
    (m % 243 = 67 ∧ (m + 1) % 2048 = 0) ↔ m % 497664 = 20479 := by omega

theorem cap_value : (5308443 * 9593 - 1) / 4 = 12730973424 := by norm_num

theorem candidate_count (j : ℕ) : 20479 + 497664 * j ≤ 12730973424 ↔ j < 25582 := by omega

#print axioms bad_of_signed_prefix

end CollatzConjecture.DeepSliceMergeCheckpoint
