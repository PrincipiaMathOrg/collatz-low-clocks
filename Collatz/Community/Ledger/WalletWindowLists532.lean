import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.WalletWindowLists532

/-- The paired map reaches a first crossing with a witness valid for every
shortcut-invariant predicate. -/
abbrev PairedWindow (Bottom : ℕ → Prop) : Prop :=
  ∀ B H : ℕ, 0 < B → Bottom B → B ≤ H →
    ∃ x : ℕ, 0 < x ∧ x % 9 = 1 ∧ H ≤ x ∧ x ≤ 2^28 * H ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        ((P x ↔ P (9*x-1)) ↔ (P B ↔ P (9*B-1)))

/-- The single-path certificate at its given starting point. -/
abbrev SinglePaths : Prop :=
  ∀ x : ℕ, x % 9 = 1 →
    ∃ l : List ℕ, l.length ≤ 28 ∧
      (∀ c ∈ l, c % 576 = 532 ∧ 35*x < c ∧ c ≤ 2^21*x) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ c ∈ l, P c ↔ P (9*c-1)) → (P x ↔ P (9*x-1))

private theorem list_at_bottom {Bottom : ℕ → Prop} (window : PairedWindow Bottom)
    (paths : SinglePaths) {B H : ℕ} (pos : 0 < B) (bottom : Bottom B) (le : B ≤ H) :
    ∃ l : List ℕ, l.length ≤ 28 ∧
      (∀ c ∈ l, c % 576 = 532 ∧ 35*H < c ∧ c ≤ 2^49*H) ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ c ∈ l, P c ↔ P (9*c-1)) → (P B ↔ P (9*B-1)) :=
  let ⟨x, _, unit, lower, upper, transport⟩ := window B H pos bottom le
  let ⟨l, length, located, solve⟩ := paths x unit
  ⟨l, length,
    fun c hc =>
      let ⟨residue, above, below⟩ := located c hc
      ⟨residue, (Nat.mul_le_mul_left 35 lower).trans_lt above,
        below.trans (calc
          2^21*x ≤ 2^21*(2^28*H) := Nat.mul_le_mul_left _ upper
          _ = (2^21 * 2^28) * H := (Nat.mul_assoc _ _ _).symm
          _ = 2^49*H := rfl)⟩,
    fun P hp paid => (transport P hp).mp (solve P hp paid)⟩

/-- All the lists can be selected before the predicate and wallet clock. -/
theorem exists_lists {Bottom : ℕ → Prop} (window : PairedWindow Bottom)
    (paths : SinglePaths) (H : ℕ → ℕ)
    (hH : ∀ B, 0 < B → Bottom B → B ≤ H B) :
    ∃ L : ℕ → List ℕ,
      (∀ B, ¬ (0 < B ∧ Bottom B) → L B = []) ∧
      (∀ B, (L B).length ≤ 28) ∧
      (∀ B c, c ∈ L B → c % 576 = 532 ∧ 35 * H B < c ∧ c ≤ 2^49 * H B) ∧
      ∀ B, 0 < B → Bottom B → ∀ P : ℕ → Prop,
        (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ c ∈ L B, P c ↔ P (9*c-1)) → (P B ↔ P (9*B-1)) := by
  classical
  have perBottom (B : ℕ) : ∃ l : List ℕ,
      (¬ (0 < B ∧ Bottom B) → l = []) ∧ l.length ≤ 28 ∧
      (∀ c ∈ l, c % 576 = 532 ∧ 35 * H B < c ∧ c ≤ 2^49 * H B) ∧
      (0 < B → Bottom B → ∀ P : ℕ → Prop,
        (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ c ∈ l, P c ↔ P (9*c-1)) → (P B ↔ P (9*B-1))) :=
    if h : 0 < B ∧ Bottom B then
      let ⟨l, length, located, solve⟩ := list_at_bottom window paths h.1 h.2 (hH B h.1 h.2)
      ⟨l, fun no => (no h).elim, length, located, fun _ _ => solve⟩
    else
      ⟨[], fun _ => rfl, by decide, by simp, fun pos bottom => (h ⟨pos, bottom⟩).elim⟩
  exact ⟨fun B => (perBottom B).choose,
    fun B => (perBottom B).choose_spec.1,
    fun B => (perBottom B).choose_spec.2.1,
    fun B => (perBottom B).choose_spec.2.2.1,
    fun B => (perBottom B).choose_spec.2.2.2⟩

#print axioms exists_lists

end CollatzConjecture.WalletWindowLists532
