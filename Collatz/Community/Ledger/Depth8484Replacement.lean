import Collatz.Community.Ledger.OneFamilyEvenCoverCore

/-! # Depth-8484 replay: the one replacement word

n-1ebc5fd1e9 (@JulianJuan) replays the even-index Low0 certificate on the odd-`w` half of the ray-40
depth-8484 cylinder. Exactly one occupied leaf fails its fee check; on the restricted class
`q = 33819871587255 + 101559956668416 i`, `n = 64204912466431 + 192805230237696 i` the note replaces the
second-stage word by `DIFFIDIIDIFIDIRHJ` (primitive letters of `OneFamilyEvenCoverCore`). This file runs that
word through `word` / `word_sound` with the empty law table, so only the eight sound primitive letters occur:

* `replacement_run`: the run ends at `53443747693441 + 160489808068608 i` with the single gate
  `427549981547530 + 1283918464548864 i` (`≡ 10 mod 288`);
* `replacement_fee`: that gate is `≤ 366100 q`;
* `replacement_end`: the end is positive and `100 y ≤ 186 q`;
* `replacement_class`: for shortcut-invariant `P`, the comparisons at even-index parents `≤ 366100 q` give
  `P n ↔ P y` with `0 < y`, `100 y ≤ 186 q`.
-/

namespace CollatzConjecture.OneFamilyEvenCover.Depth8484Replacement
open CollatzConjecture.OneFamilyEvenCover

/-- `DIFFIDIIDIFIDIRHJ` packed: 10-bit symbols, least significant first (D=2, I=4, F=7, R=6, H=1, J=8). -/
def repWord : ℕ := 11693448714566560282396167189914862744972913807362

def q0 : ℕ := 33819871587255
def q1 : ℕ := 101559956668416
def n0 : ℕ := 64204912466431
def n1 : ℕ := 192805230237696
def y0 : ℕ := 53443747693441
def y1 : ℕ := 160489808068608
def g0 : ℕ := 427549981547530
def g1 : ℕ := 1283918464548864

theorem replacement_run : word [] 9 64 repWord n0 n1 0 0 = some (y0, y1, g0, g1) := by decide +kernel

theorem gate_mod : g0 % 288 = 10 ∧ g1 % 288 = 0 := by decide

theorem replacement_fee (i : ℕ) : g0 + g1 * i ≤ 366100 * (q0 + q1 * i) := by
  unfold g0 g1 q0 q1; omega

theorem replacement_end (i : ℕ) : 0 < y0 + y1 * i ∧ 100 * (y0 + y1 * i) ≤ 186 * (q0 + q1 * i) := by
  unfold y0 y1 q0 q1; constructor <;> omega

theorem empty_ok {P : ℕ → Prop} (L : Laws P) (i : ℕ) : (look [] 9 i).Ok P :=
  look_ok L (fun j h9 hj => absurd hj (by omega)) i

/-- The replacement class is settled by the comparisons at even-index parents up to `366100 q`. -/
theorem replacement_class {P : ℕ → Prop} (L : Laws P) (i : ℕ) (g : Gate P (366100 * (q0 + q1 * i))) :
    ∃ y, 0 < y ∧ 100 * y ≤ 186 * (q0 + q1 * i) ∧ (P (n0 + n1 * i) ↔ P y) := by
  obtain ⟨_, _, h⟩ := word_sound (empty_ok L) 64 repWord n0 n1 0 0 _ replacement_run
  exact ⟨y0 + y1 * i, (replacement_end i).1, (replacement_end i).2, h i (g.mono (replacement_fee i))⟩

#print axioms replacement_class

end CollatzConjecture.OneFamilyEvenCover.Depth8484Replacement
