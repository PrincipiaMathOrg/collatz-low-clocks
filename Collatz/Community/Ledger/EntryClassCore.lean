import Mathlib

/-!
# S46 entry class: abstract core

Part `lean-c9dbe3c43fab`.  The `P₀`-label argument of
the paper proof of `U.entry_class` (n-bac870a679 §2),
abstractly.  Fix a family of "paying" labels
`Paying : (ℕ → Prop) → Prop` (in the application:
`Inv P ∧ Below rank P s.d ∧ Below PowerDoorOrder.rank
P s.b`) and a rejected arm `y`.  The auxiliary label is
`Agree y k := ¬ ∀ P, Paying P → (P k ↔ P y)`.

Proved here: `¬ Agree y y`; any paying label containing
`a` but not `y` witnesses `Agree y a` (likewise for
`1`); `¬ Agree y n` unfolds to agreement of `n` with
`y` on every paying label; the ratio-120 window bounds
for `n = 9t` or `27t`; the lower bound `m ≤ n` from a
frame label containing every positive integer below
`m` but not `n`; and the assembled entry-class
statement from those inputs.

Explicit remaining, not proved here: `U`, `U.entry`,
`Inv`/`Below`/`rank` identification with the landed
definitions (the full proof's import chain timed out
on the build server), that `Agree y` is itself `Inv`
and pays both prefixes, and the S46 Gap A/B link
toward `noDivergentOrbit` and `noNontrivialCycle`.
Collatz is not proved.
-/

namespace EntryClassCore

/-- The auxiliary label `P₀` of the paper proof. -/
def Agree (Paying : (ℕ → Prop) → Prop) (y k : ℕ) : Prop :=
  ¬ ∀ P : ℕ → Prop, Paying P → (P k ↔ P y)

/-- `¬ P₀ y` is trivial: agreement at `y` is reflexive. -/
theorem not_agree_self (Paying : (ℕ → Prop) → Prop)
    (y : ℕ) : ¬ Agree Paying y y := by
  intro h
  exact h (fun _ _ => Iff.rfl)

/-- A paying label containing `a` but omitting `y`
witnesses `P₀ a`.  In the application this is the
frame label `s.P` at `a = s.a` and at `a = 1`. -/
theorem agree_of_witness {Paying : (ℕ → Prop) → Prop}
    {y a : ℕ} {Q : ℕ → Prop} (hQ : Paying Q)
    (ha : Q a) (hy : ¬ Q y) : Agree Paying y a := by
  intro h
  exact hy ((h Q hQ).mp ha)

/-- `¬ P₀ n` is exactly agreement of `n` with `y` on
every paying label: the last conjunct of
`U.entry_class`. -/
theorem agree_iff {Paying : (ℕ → Prop) → Prop}
    {y n : ℕ} :
    (¬ Agree Paying y n) ↔
      ∀ P : ℕ → Prop, Paying P → (P n ↔ P y) := by
  constructor
  · intro h P hP
    by_contra hne
    exact h (fun hall => hne (hall P hP))
  · intro h hcon
    exact hcon h

/-- Window bounds: `n = 9t` or `27t`, `t` odd,
`t ≤ k`, and `9k ≤ 40m` give `0 < n`, `n ≤ 27k`,
and `n ≤ 120m` (the ratio-120 window; in the
application `k = min s.x s.z` and the balance input
is `u.balance.early`). -/
theorem window_bounds {n t k m : ℕ}
    (hn : n = 9 * t ∨ n = 27 * t)
    (ht : t % 2 = 1) (htk : t ≤ k)
    (hbal : 9 * k ≤ 40 * m) :
    0 < n ∧ n ≤ 27 * k ∧ n ≤ 120 * m := by
  rcases hn with rfl | rfl <;> constructor
  · omega
  · constructor <;> omega
  · omega
  · constructor <;> omega

/-- Lower bound: a frame label containing every
positive integer below `m` but not `n` forces
`m ≤ n` (in the application `s.P` with
`u.frame.first`, and `¬ s.P n` since `s.P` agrees
on `n` and `s.y` while omitting `s.y`). -/
theorem le_of_frame {Q : ℕ → Prop} {m n : ℕ}
    (hfirst : ∀ j : ℕ, 0 < j → j < m → Q j)
    (hn : ¬ Q n) (hpos : 0 < n) : m ≤ n := by
  by_contra h
  exact hn (hfirst n hpos (Nat.lt_of_not_le h))

/-- Assembled abstract `U.entry_class`: from the
`t` supplied by `U.entry` applied to `P₀` (odd,
`t ≤ k`, `n = 9t` or `27t`, `¬ P₀ n`), the balance
bound, and a paying frame label omitting `y` and
containing every positive integer below `m`, the
class of `y` has a member `n` in `[m, 120m]` with
`n ≤ 27k` agreeing with `y` on every paying label. -/
theorem entry_class_core {Paying : (ℕ → Prop) → Prop}
    {y k m t n : ℕ} {Q : ℕ → Prop}
    (hn : n = 9 * t ∨ n = 27 * t)
    (ht : t % 2 = 1) (htk : t ≤ k)
    (hbal : 9 * k ≤ 40 * m)
    (hnot : ¬ Agree Paying y n)
    (hQ : Paying Q) (hy : ¬ Q y)
    (hfirst : ∀ j : ℕ, 0 < j → j < m → Q j) :
    ∃ n' : ℕ, 0 < n' ∧ m ≤ n' ∧ n' ≤ 27 * k ∧
      n' ≤ 120 * m ∧
      ∀ P : ℕ → Prop, Paying P → (P n' ↔ P y) := by
  obtain ⟨hpos, h27, h120⟩ := window_bounds hn ht htk hbal
  have hagree : ∀ P : ℕ → Prop, Paying P → (P n ↔ P y) :=
    agree_iff.mp hnot
  have hnQ : ¬ Q n := fun h => hy ((hagree Q hQ).mp h)
  exact ⟨n, hpos, le_of_frame hfirst hnQ hpos, h27, h120,
    hagree⟩

end EntryClassCore
