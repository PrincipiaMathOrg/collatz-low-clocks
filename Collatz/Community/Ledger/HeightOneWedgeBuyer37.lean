import Collatz.Community.Ledger.OneFamilyComponentMinimum
import Collatz.Community.Ledger.Row314AffineWordReplay

/-! The two ordinary paths for the buyer phase of the archived two-anchor wedge. -/
namespace CollatzConjecture.HeightOneWedgeBuyer37

open Function
open TriplingOneFamilySparseRequests (Q)

def buyer (k : ℕ) : ℕ := 22012002746 + 34359738368*k
def upperRep (k : ℕ) : ℕ := 20103761062 + 31381059609*k

set_option maxRecDepth 4096 in
theorem paths (k : ℕ) :
    shortcutStep^[1] (buyer k) = buyer k / 2 ∧
    shortcutStep^[2] (4*buyer k-1) = 9*buyer k-1 ∧
    shortcutStep^[37] (4*buyer k-1) = upperRep k ∧
    shortcutStep^[35] (9*buyer k-1) = upperRep k := by
  have half : buyer k / 2 = 11006001373+17179869184*k := by unfold buyer; omega
  have four : 4*buyer k-1 = 88048010983+137438953472*k := by unfold buyer; omega
  have nine : 9*buyer k-1 = 198108024713+309237645312*k := by unfold buyer; omega
  rw [half, four, nine]
  exact ⟨Row314AffineWordReplay.sound 1 22012002746 34359738368 11006001373 17179869184
      (by decide +kernel) k,
    Row314AffineWordReplay.sound 2 88048010983 137438953472 198108024713 309237645312
      (by decide +kernel) k,
    Row314AffineWordReplay.sound 37 88048010983 137438953472 20103761062 31381059609
      (by decide +kernel) k,
    Row314AffineWordReplay.sound 35 198108024713 309237645312 20103761062 31381059609
      (by decide +kernel) k⟩

theorem smaller (k : ℕ) :
    0 < buyer k/2 ∧ buyer k/2 < buyer k ∧
    0 < upperRep k ∧ upperRep k < buyer k := by
  unfold buyer upperRep
  omega

/-- Both original labels are determined below the same candidate minimum. -/
theorem original (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
    (m k : ℕ) (bound : buyer k ≤ m)
    (prior : ∀ z, 0 < z → z < m → (P z ↔ P 1)) : Q P (buyer k) := by
  obtain ⟨lo, _, _, hi⟩ := paths k
  obtain ⟨p, a, q, b⟩ := smaller k
  have left := OneFamilyComponentMinimum.label_iterate inv 1 (buyer k)
  have right := OneFamilyComponentMinimum.label_iterate inv 35 (9*buyer k-1)
  rw [lo] at left
  rw [hi] at right
  exact (left.trans (prior _ p (lt_of_lt_of_le a bound))).trans
    (right.trans (prior _ q (lt_of_lt_of_le b bound))).symm

theorem at_residue (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
    (m B : ℕ) (phase : B % 34359738368 = 22012002746) (bound : B ≤ m)
    (prior : ∀ z, 0 < z → z < m → (P z ↔ P 1)) : Q P B := by
  have coord : buyer (B / 34359738368) = B := by
    unfold buyer
    simpa only [phase] using Nat.mod_add_div B 34359738368
  have inside : buyer (B / 34359738368) ≤ m := by
    rw [coord]
    exact bound
  simpa only [coord] using original P inv m (B / 34359738368) inside prior

#print axioms paths
#print axioms smaller
#print axioms original
#print axioms at_residue

end CollatzConjecture.HeightOneWedgeBuyer37
