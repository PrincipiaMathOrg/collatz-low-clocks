import Mathlib.Tactic

/-! Generalised Mixed transfer (lean-46ca7fa93274), after tcejvan19
n-e1d6f98104.

`GMixed Small T B := Small B ∧ ∃ y g, 0 < y ∧ 196609 * y < B ∧
T^[g] y = 9 * B - 1`. The clock-81 Mixed condition is the strict
special case `g = 81` (strictness verified exactly in verify.py:
`T n = n+1`, `y = 1`, `B = 196610`, `g = 1769488 ≠ 81`).

Plain significance: formalization/verification of the transfer
interface only, not a new mechanism. `Small`, the lower-arm cashing,
the upper-arm cashing, and the interval/Below identification of the
two cashed points are explicit hypotheses, because the part text
does not name their landed definitions/rank. It exhibits no `Small`
time or `Short` witness for any concrete residual `B`, discharges
no SparseMixedPurchase Remaining callback, and does not prove
Collatz. -/
namespace CollatzConjecture.GeneralisedMixedGMixed

/-- Short upper-arm witness at any clock. -/
def Short (T : ℕ → ℕ) (B : ℕ) : Prop :=
  ∃ y g, 0 < y ∧ 196609 * y < B ∧ T^[g] y = 9 * B - 1

/-- Generalised Mixed: Small at any time plus Short at any clock. -/
def GMixed (Small : ℕ → Prop) (T : ℕ → ℕ) (B : ℕ) : Prop :=
  Small B ∧ Short T B

/-- Clock-81 Mixed, the earlier special case. -/
def Mixed81 (Small : ℕ → Prop) (T : ℕ → ℕ) (B : ℕ) : Prop :=
  Small B ∧ ∃ y, 0 < y ∧ 196609 * y < B ∧ T^[81] y = 9 * B - 1

/-- Agreement of the two arms of a parent. -/
def Q (P : ℕ → Prop) (B : ℕ) : Prop := P B ↔ P (9 * B - 1)

/-- Clock-81 Mixed is a special case of GMixed. -/
theorem mixed81_gmixed {Small : ℕ → Prop} {T : ℕ → ℕ} {B : ℕ}
    (h : Mixed81 Small T B) : GMixed Small T B := by
  obtain ⟨hS, y, hy, hlt, hT⟩ := h
  exact ⟨hS, y, 81, hy, hlt, hT⟩

/-- A Short witness is far below the buyer. -/
theorem short_lt {T : ℕ → ℕ} {B : ℕ} (h : Short T B) :
    ∃ y g, 0 < y ∧ y < B ∧ 9 * y < B ∧ T^[g] y = 9 * B - 1 := by
  obtain ⟨y, g, hy, hlt, hT⟩ := h
  exact ⟨y, g, hy, by omega, by omega, hT⟩

/-- GMixed cashes both arms through the interval: the lower arm is
identified with a point `a` using `Small`, the upper arm with the
Short witness `y`, and `a` with `y` by the interval/Below input.
All three identifications are explicit hypotheses at whatever named
rank the caller supplies. -/
theorem gmixed_paid {Small P : ℕ → Prop} {T : ℕ → ℕ} {B : ℕ}
    (h : GMixed Small T B)
    (lower : Small B → ∃ a, (P B ↔ P a) ∧
      ∀ y, 196609 * y < B → (P a ↔ P y))
    (upper : ∀ {y g : ℕ}, 0 < y → 196609 * y < B →
      T^[g] y = 9 * B - 1 → (P (9 * B - 1) ↔ P y)) :
    Q P B := by
  obtain ⟨hS, y, g, hy, hlt, hT⟩ := h
  obtain ⟨a, hBa, hay⟩ := lower hS
  show P B ↔ P (9 * B - 1)
  have hay' : P a ↔ P y := hay y hlt
  have hup : P (9 * B - 1) ↔ P y := upper hy hlt hT
  exact hBa.trans (hay'.trans hup.symm)

/-- `S B → GMixed B → Paid B` transfer, with `Paid` read as `Q P B`
and the same explicit cashing hypotheses as `gmixed_paid`. -/
theorem s_gmixed_paid {S Small P : ℕ → Prop} {T : ℕ → ℕ} {B : ℕ}
    (hS : S B)
    (small_of_s : S B → Small B)
    (short_of_s : S B → Short T B)
    (lower : Small B → ∃ a, (P B ↔ P a) ∧
      ∀ y, 196609 * y < B → (P a ↔ P y))
    (upper : ∀ {y g : ℕ}, 0 < y → 196609 * y < B →
      T^[g] y = 9 * B - 1 → (P (9 * B - 1) ↔ P y)) :
    GMixed Small T B ∧ Q P B :=
  ⟨⟨small_of_s hS, short_of_s hS⟩,
   gmixed_paid ⟨small_of_s hS, short_of_s hS⟩ lower upper⟩

/-- Clock-81 form of the Paid transfer, via `mixed81_gmixed`. -/
theorem mixed81_paid {Small P : ℕ → Prop} {T : ℕ → ℕ} {B : ℕ}
    (h : Mixed81 Small T B)
    (lower : Small B → ∃ a, (P B ↔ P a) ∧
      ∀ y, 196609 * y < B → (P a ↔ P y))
    (upper : ∀ {y g : ℕ}, 0 < y → 196609 * y < B →
      T^[g] y = 9 * B - 1 → (P (9 * B - 1) ↔ P y)) :
    Q P B :=
  gmixed_paid (mixed81_gmixed h) lower upper

#print axioms mixed81_gmixed
#print axioms short_lt
#print axioms gmixed_paid
#print axioms s_gmixed_paid
#print axioms mixed81_paid

end CollatzConjecture.GeneralisedMixedGMixed
