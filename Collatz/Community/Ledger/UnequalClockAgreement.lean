import Mathlib
import Collatz.Community.Ledger.UnequalClockCylinder

/-!
# The paid halving family satisfies the agreement step `Q` from agreement below

For a `shortcutStep`-invariant predicate `P`, if every `0 < y < B` agrees with `1`, then at every
paid member `B = 10 + 144k` of the halving family (`UnequalClockCylinder.paid_in_cylinder`)
`P B ↔ P (9B - 1)`: both endpoints reach a positive value below `B`.
-/

namespace CollatzConjecture.UnequalClockAgreement

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockBothPaid

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold UnequalClockRigidity.T; split_ifs with h <;> omega

theorem iter_pos (j : ℕ) {n : ℕ} (hn : 0 < n) : 0 < shortcutStep^[j] n := by
  induction j generalizing n with
  | zero => simpa
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    rw [← T_eq]; exact T_pos hn

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) (n : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply]; exact (hp n).trans (ih _)

/-- A paid start agrees with `1` given agreement below `B`. -/
theorem paid_agrees {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B x j : ℕ}
    (below : ∀ y, 0 < y → y < B → (P y ↔ P 1)) (hx : 0 < x)
    (hpay : 196609 * shortcutStep^[j] x < B ∨ (196609 * shortcutStep^[j] x ≤ B ∧ 0 < B)) :
    P x ↔ P 1 := by
  have hpos := iter_pos j hx
  have hlt : shortcutStep^[j] x < B := by rcases hpay with h | ⟨h, _⟩ <;> omega
  exact (iter_iff hp j x).trans (below _ hpos hlt)

/-- **Agreement step on the paid family, in every ternary cylinder.** -/
theorem family_Q (h s k0 : ℕ) (hh : 230 ≤ h) :
    ∃ k, k % 3 ^ s = k0 % 3 ^ s ∧ (∃ w, 0 < w ∧ 2 ^ h * w = 17 + 243 * k) ∧
      ∀ {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
        (∀ y, 0 < y → y < 10 + 144 * k → (P y ↔ P 1)) →
        (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)) := by
  obtain ⟨k, w, r, hk, hw, hv, -, -, -, -, -, p1, p2⟩ :=
    UnequalClockCylinder.paid_in_cylinder h s k0 hh
  refine ⟨k, hk, ⟨w, hw, hv⟩, fun {P} hp below => ?_⟩
  have e : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega
  rw [e]
  exact (paid_agrees hp below (by omega) (Or.inr ⟨p1, by omega⟩)).trans
    (paid_agrees hp below (by omega) (Or.inl p2)).symm

end CollatzConjecture.UnequalClockAgreement
