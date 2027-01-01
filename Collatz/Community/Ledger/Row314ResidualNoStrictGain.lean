import Collatz.Community.Ledger.Row314PathResidual

/-!
# Residual rank: no strict gain beyond the path criterion

Formalizes findings note n-38c7d1c155 (paper proof of tcejvan19's n-a0023f705a), via the landed
`Row314PathResidual.payable_iff` (kelvinleung, n-efc2c36dcc).

`Gain h` is the full callback at the residual rank (quantified over every shortcut-invariant `P`;
this is exactly what `payable_iff` consumes; a single `P` would not do).
`Guard h` is a source whose parent has no `previous`-funded path to `9·parent − 1`.

* `gain_iff_path`: for a source, `Gain h ↔ Path previous (previous (parent h)) (parent h) (9 parent h − 1)`.
* `not_gain_of_guard`, `guard_iff`: guarded sources are exactly the sources without gain.
* `no_F_gain`, `guard_and_not_F`: any family `F` all of whose members gain is disjoint from the
  guard (the hypothesis `∀ h, F h → Gain h` is needed: with `F = fun _ => True` the
  equivalence fails).
-/

namespace CollatzConjecture.Row314ResidualNoStrictGain

open Row314ResidualBuyerRank (Live rank Source)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path)
open Row314CommonRank (Below parent)
open ThreeLowPairRank (Q)

def Gain (h : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Below rank P (parent h) → Q P (parent h)

def Guard (h : ℕ) : Prop :=
  Source h ∧ ¬Path previous (previous (parent h)) (parent h) (9*parent h - 1)

theorem gain_iff_path {h : ℕ} (src : Source h) :
    Gain h ↔ Path previous (previous (parent h)) (parent h) (9*parent h - 1) :=
  Row314PathResidual.payable_iff ⟨h, rfl, src⟩

theorem not_gain_of_guard {h : ℕ} (g : Guard h) : ¬Gain h :=
  fun gain => g.2 ((gain_iff_path g.1).mp gain)

theorem no_F_gain (F : ℕ → Prop) {h : ℕ} : ¬(Guard h ∧ F h ∧ Gain h) :=
  fun ⟨g, _, gain⟩ => not_gain_of_guard g gain

theorem guard_iff {h : ℕ} : Guard h ↔ Source h ∧ ¬Gain h := by
  constructor
  · exact fun g => ⟨g.1, not_gain_of_guard g⟩
  · rintro ⟨src, ng⟩
    exact ⟨src, fun path => ng ((gain_iff_path src).mpr path)⟩

theorem guard_and_not_F (F : ℕ → Prop) (hF : ∀ h, F h → Gain h) (h : ℕ) :
    (Guard h ∧ ¬F h) ↔ Guard h :=
  ⟨fun p => p.1, fun g => ⟨g, fun f => not_gain_of_guard g (hF h f)⟩⟩

#print axioms gain_iff_path
#print axioms not_gain_of_guard
#print axioms no_F_gain
#print axioms guard_iff
#print axioms guard_and_not_F

end CollatzConjecture.Row314ResidualNoStrictGain
