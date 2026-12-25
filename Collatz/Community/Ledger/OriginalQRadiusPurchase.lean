import Collatz.Community.Ledger.BoundedTriplingRadius
import Collatz.Community.Ledger.Row314OriginalLinearPrice
import Collatz.Community.Ledger.Row314OriginalUniversalFloor

namespace CollatzConjecture.OriginalQRadiusPurchase
open Function
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open ThreeLowPairRank (Q)
set_option exponentiation.threshold 4096
set_option maxRecDepth 10000

private theorem combine (y : ℕ) : 2^2121 * (2^78*y) = 2^2199*y :=
  (Nat.mul_assoc _ _ _).symm.trans
    (congrArg (fun z : ℕ => z*y) (pow_add (2:ℕ) 2121 78).symm)

/-- A small positive endpoint is linked to 1 using the given buyer's original Below. -/
theorem label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b y : ℕ} (below : Below old P b) (yp : 0 < y)
    (funded : 2^2199*y < old b) : P y ↔ P 1 := by
  apply LocalQRadius.original inv y yp
  intro c cp cr limit
  apply Row314OriginalLinearPrice.below_funds below cp cr
  exact (Nat.mul_le_mul_left (2^2121) limit).trans_lt ((combine y).le.trans_lt funded)

private theorem orbit_pos {x : ℕ} (pos : 0 < x) (j : ℕ) : 0 < shortcutStep^[j] x := by
  obtain ⟨k,hk⟩ := exists_collatzIterate_eq_shortcutIterate j x
  rw [← hk]
  exact iterate_collatzStep_pos pos k

private theorem orbit_label {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)

/-- The two ordinary clocks can be chosen independently at the unchanged original price. -/
theorem original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (below : Below old P b) (bp : 0 < b) (i j : ℕ)
    (left : 2^2199 * shortcutStep^[i] b < old b)
    (right : 2^2199 * shortcutStep^[j] (9*b-1) < old b) : Q P b := by
  have h₁ := (orbit_label inv i b).trans (label inv below (orbit_pos bp i) left)
  have hp : 0 < 9*b-1 := by omega
  have h₂ := (orbit_label inv j (9*b-1)).trans (label inv below (orbit_pos hp j) right)
  exact h₁.trans h₂.symm

/-- Literal buyer size suffices, including at an original terminal discount. -/
theorem of_face {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (below : Below old P b) (bp : 0 < b) (i j : ℕ)
    (left : 2^2199 * shortcutStep^[i] b < b)
    (right : 2^2199 * shortcutStep^[j] (9*b-1) < b) : Q P b :=
  original inv below bp i j (left.trans_le (Row314OriginalUniversalFloor.original_floor b))
    (right.trans_le (Row314OriginalUniversalFloor.original_floor b))

#print axioms label
#print axioms original
#print axioms of_face
end CollatzConjecture.OriginalQRadiusPurchase
