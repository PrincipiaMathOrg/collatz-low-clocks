import Mathlib
import Collatz.Community.Ledger.TriplingGatesKernel

/-! Ordinary early exits for full-price gates.  The factor 152 = 4 * 38
is the one already used by the charged-rank construction.  These lemmas
are independent of the mark list, the induction predicate, and the fee
oracle.  They do not apply to a discounted 235 gate merely because its
discounted price is affordable. -/
namespace CollatzConjecture.TriplingFullPricePruning
open TriplingGatesKernel

/-- Two ordinary inverses replace a reverse tripling gate, with a different
endpoint: 9p-1 -> 6p-1 -> 4p-1. No paid comparison occurs. -/
theorem reverse_pair (afford : Form → Bool) (p q : Nat) (pos : 0<p) :
    follow afford (9*p-1,9*q) [3,3] = some (4*p-1,4*q) := by
  have first : stepForm afford (9*p-1,9*q) 3 = some (6*p-1,6*q) := by
    change (if (9*p-1)%3=2 ∧ (9*q)%3=0 then
      some ((2*(9*p-1)-1)/3,2*(9*q)/3) else none) = _
    have guard : (9*p-1)%3=2 ∧ (9*q)%3=0 := by omega
    have a : (2*(9*p-1)-1)/3=6*p-1 := by omega
    have s : 2*(9*q)/3=6*q := by omega
    rw [if_pos guard,a,s]
  have second : stepForm afford (6*p-1,6*q) 3 = some (4*p-1,4*q) := by
    change (if (6*p-1)%3=2 ∧ (6*q)%3=0 then
      some ((2*(6*p-1)-1)/3,2*(6*q)/3) else none) = _
    have guard : (6*p-1)%3=2 ∧ (6*q)%3=0 := by omega
    have a : (2*(6*p-1)-1)/3=4*p-1 := by omega
    have s : 2*(6*q)/3=4*q := by omega
    rw [if_pos guard,a,s]
  change (stepForm afford (9*p-1,9*q) 3).bind
    (fun x => (stepForm afford x 3).bind (fun y => some y)) = _
  rw [first]
  change (stepForm afford (6*p-1,6*q) 3).bind (fun y => some y) = _
  rw [second]
  rfl

/-- A full-price helper that fits the 38-wallet is already a smaller
positive endpoint. The non-strict boundary is allowed because p>0. -/
theorem forward_finishes (A S p q : Nat) (pos : 0<p)
    (intercept : 152*p ≤ 38*A) (slope : 152*q ≤ 38*S) :
    finish (38*A) (38*S) 38 (some (p,q)) = true := by
  change decide (0<p) && decide (38*p<38*A ∧ 38*q≤38*S) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- Replacing a full-price reverse gate by II gives an accepted ordinary
tail under the SAME original affine wallet. This is uniform in every
cofactor and independent of which classes are marked. -/
theorem reverse_finishes (afford : Form → Bool) (A S p q : Nat) (pos : 0<p)
    (intercept : 152*p ≤ 38*A) (slope : 152*q ≤ 38*S) :
    finish (38*A) (38*S) 38 (follow afford (9*p-1,9*q) [3,3]) = true := by
  rw [reverse_pair afford p q pos]
  change decide (0<4*p-1) &&
    decide (38*(4*p-1)<38*A ∧ 38*(4*q)≤38*S) = true
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  omega

/-- Pointwise form of the same algebra, usable before choosing an affine
partition. Strict affordability is stronger than the condition needed. -/
theorem pointwise (n c : Nat) (pos : 0<c) (fee : 152*c ≤ 38*n) :
    0<c ∧ c<n ∧ 0<4*c-1 ∧ 4*c-1<n := by omega

/-- Exact all-cofactor affordability of affine forms needs just the
intercept and slope checks, rather than any finite sampling of cofactors. -/
theorem affine_le_all_iff (a b c d : Nat) :
    (∀ k : Nat, a+b*k ≤ c+d*k) ↔ a≤c ∧ b≤d := by
  constructor
  · intro h
    constructor
    · simpa using h 0
    · by_contra! bad
      have slope : d+1≤b := by omega
      have product := Nat.mul_le_mul_right (c+1) slope
      have sample := h (c+1)
      nlinarith
  · rintro ⟨intercept,slope⟩ k
    exact Nat.add_le_add intercept (Nat.mul_le_mul_right k slope)

theorem full_price_all_iff (A S p q : Nat) :
    (∀ k : Nat, 152*(p+q*k) ≤ 38*(A+S*k)) ↔
      152*p≤38*A ∧ 152*q≤38*S := by
  simpa only [Nat.mul_add,Nat.mul_assoc] using
    affine_le_all_iff (152*p) (152*q) (38*A) (38*S)

/-- Composing an existing valid prefix with a new ordinary suffix does
not change the affine wallet attached to the beginning of the proof. -/
theorem follow_append (afford : Form → Bool) (pre tail : List Nat) (x : Form) :
    follow afford x (pre++tail) =
      (follow afford x pre).bind (fun y => follow afford y tail) := by
  induction pre generalizing x with
  | nil => rfl
  | cons op rest ih =>
      change (stepForm afford x op).bind
        (fun y => follow afford y (rest++tail)) =
        ((stepForm afford x op).bind (fun y => follow afford y rest)).bind
          (fun y => follow afford y tail)
      cases step : stepForm afford x op with
      | none => rfl
      | some y => exact ih y

theorem reverse_after_prefix (afford : Form → Bool) (x : Form)
    (pre : List Nat) (A S p q : Nat)
    (trace : follow afford x pre = some (9*p-1,9*q))
    (pos : 0<p) (intercept : 152*p≤38*A) (slope : 152*q≤38*S) :
    finish (38*A) (38*S) 38 (follow afford x (pre++[3,3])) = true := by
  rw [follow_append,trace]
  exact reverse_finishes afford A S p q pos intercept slope

/-- The normalized word is accepted by the EXISTING checker. The entire
trace before its first removed gate must already satisfy that checker. -/
theorem reverse_prefix_safe (bl : List (Nat×Nat)) (pre : List Nat)
    (A S p q : Nat)
    (trace : follow (pay bl (38*A) (38*S)) (A,S) pre = some (9*p-1,9*q))
    (pos : 0<p) (intercept : 152*p≤38*A) (slope : 152*q≤38*S) :
    gSafe bl 38 38 (.word (pre++[3,3])) A S = true := by
  change finish (38*A) (38*S) 38
    (follow (pay bl (38*A) (38*S)) (A,S) (pre++[3,3])) = true
  exact reverse_after_prefix _ (A,S) pre A S p q trace pos intercept slope

theorem forward_prefix_safe (bl : List (Nat×Nat)) (pre : List Nat)
    (A S p q : Nat)
    (trace : follow (pay bl (38*A) (38*S)) (A,S) pre = some (p,q))
    (pos : 0<p) (intercept : 152*p≤38*A) (slope : 152*q≤38*S) :
    gSafe bl 38 38 (.word pre) A S = true := by
  change finish (38*A) (38*S) 38
    (follow (pay bl (38*A) (38*S)) (A,S) pre) = true
  rw [trace]
  exact forward_finishes A S p q pos intercept slope

#print axioms reverse_pair
#print axioms forward_finishes
#print axioms reverse_finishes
#print axioms pointwise
#print axioms affine_le_all_iff
#print axioms full_price_all_iff
#print axioms follow_append
#print axioms reverse_prefix_safe
#print axioms forward_prefix_safe
end CollatzConjecture.TriplingFullPricePruning
