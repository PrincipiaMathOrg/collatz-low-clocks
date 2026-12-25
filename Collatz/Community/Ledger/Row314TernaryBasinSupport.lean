import Collatz.Community.Ledger.Row314PairSmallInside
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Collatz.Community.Ledger.ThreeLowPairRank

/-!
# Supports for the ternary 82 mod 288 class (Community-side)

`Collatz.Ledger.Row314BudgetBasin` cannot be imported from a Community file:
it reaches `Collatz.Ledger.Row314BatchSiblingCircuits`, which clashes with the
Community copy in `lake build Collatz.Community` (bug #124). So this file
restates the needed Ledger definition word for word.

* `SupportsForm W x k` is, word for word, the body of
  `Row314CertifiedBudgetRank.Supports W x k`. A Ledger-side file importing both
  gets `Supports` from `SupportsForm` by `rfl`.
* `support_form`: the proof of `Row314BudgetBasin.support`, with
  `Row314GlobalLinearPrice.compare` inlined (it is `EvenCoverCert.invariant_below_of_low0`).
  For `W` with `W c ≤ 2^4096*c`, `InsideForm x B → SupportsForm W x B`.
* `ternary_class_support`: there are `m r` such that every
  `b = 82+576*(r+3^m*z)` has `b % 288 = 82` and `SupportsForm W b b` for every such `W`.
-/

namespace CollatzConjecture.Row314TernaryBasinSupport
open Row314PairSmallInside (InsideForm)
open ThreeLowPairRank (Q)

/-- Word for word the body of `Row314CertifiedBudgetRank.Supports W x k`. -/
def SupportsForm (W : ℕ → ℕ) (x k : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ y, 0<y → y%9=1 → W y<k → Q P y) → Q P x

theorem meet_labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a b : ℕ} (m : Row314SmallerTransfers.Meets a b) : P a ↔ P b := by
  obtain ⟨i,j,e⟩ := m
  have label (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (inv _)
  exact (label i a).trans (e ▸ (label j b).symm)

/-- `Row314GlobalLinearPrice.compare`, restated. -/
theorem compare {W : ℕ → ℕ} {P : ℕ → Prop} {A N B x y : ℕ}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (fee : ∀ k, W (10+288*k)≤A*(10+288*k)) (pos : 0<A)
    (room : A*(196609*N)≤B)
    (below : ∀ c, 0<c → c%9=1 → W c<B → Q P c)
    (xp : 0<x) (xb : x≤N) (yp : 0<y) (yb : y≤N) : P x ↔ P y := by
  have all := EvenCoverCert.invariant_below_of_low0 inv N (fun k h =>
    below _ (by omega) (by omega) (((fee k).trans_lt (Nat.mul_lt_mul_of_pos_left h pos)).trans_le room))
  exact (all x xp xb).trans (all y yp yb).symm

/-- `Row314BudgetBasin.support`, restated with `InsideForm` and `SupportsForm`. -/
theorem support_form {W : ℕ → ℕ} {x B : ℕ}
    (fee : ∀ c, W c≤2^4096*c) (hit : InsideForm x B) : SupportsForm W x B := by
  obtain ⟨a,b,lower,upper,ap,bp,room⟩ := hit
  intro P inv below
  have labels := compare inv (fun k => fee (10+288*k))
    (Nat.two_pow_pos _) room below ap (le_max_left a b) bp (le_max_right a b)
  exact (meet_labels inv lower).trans (labels.trans (meet_labels inv upper).symm)

/-- One ternary class `b = 82+576*(r+3^m*z)` of row 82 mod 288 has
    `SupportsForm W b b` for every fee-bounded `W`. -/
theorem ternary_class_support :
    ∃ m r : ℕ, ∀ z, (82+576*(r+3^m*z)) % 288 = 82 ∧
      ∀ W : ℕ → ℕ, (∀ c, W c ≤ 2^4096*c) →
        SupportsForm W (82+576*(r+3^m*z)) (82+576*(r+3^m*z)) := by
  obtain ⟨m, r, h⟩ := Row314PairSmallInside.ternary_class_inside
  exact ⟨m, r, fun z => ⟨(h z).1, fun W fee => support_form fee (h z).2⟩⟩

theorem supports_class (W : ℕ → ℕ) (fee : ∀ c, W c ≤ 2^4096*c) :
    ∃ m r : ℕ, ∀ z, SupportsForm W (82+576*(r+3^m*z)) (82+576*(r+3^m*z)) := by
  obtain ⟨m, r, h⟩ := ternary_class_support
  exact ⟨m, r, fun z => (h z).2 W fee⟩

#print axioms support_form
#print axioms ternary_class_support
#print axioms supports_class
end CollatzConjecture.Row314TernaryBasinSupport
