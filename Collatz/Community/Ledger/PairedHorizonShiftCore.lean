import Collatz.Community.Ledger.PairedHorizonCore

/- Paired horizon obstruction, high-shift slice
   (lean-635d9bb055be, n-e9de91fdee).  Distinct from
   PairedHorizonCore: the permitted one high shift
   `Z ↦ 3^d (Z+1) - 1`, `d = ±1`, at contact clocks
   `17..M`, and two-arm permutation strictness.
   Fixed-shell obstruction, cofinal CRT companion,
   D=4 criterion, and merger exclusion remain explicit
   unproved inputs; remainder released. -/

namespace PairedHorizonShiftCore

/-- Upward high shift (`d = 1`): `3 (Z+1) - 1 = 3Z + 2`,
    which is exactly the arm successor form `9^0` step
    shape `3Z+2`, and `3Z+2 ≡ 2 (mod 3)`. -/
theorem shift_up (Z : Int) :
    3 * (Z + 1) - 1 = 3 * Z + 2 ∧ (3 * Z + 2) % 3 = 2 := by
  constructor <;> omega

/-- Downward high shift (`d = -1`) integrality: the
    shifted value `(Z+1)/3 - 1` is integral in the form
    `Z = 3W + 2` iff `Z ≡ 2 (mod 3)`, and then it
    recovers `W`, inverting `shift_up`. -/
theorem shift_down_iff (Z : Int) :
    (∃ W : Int, Z = 3 * W + 2) ↔ Z % 3 = 2 := by
  constructor
  · rintro ⟨W, rfl⟩; omega
  · intro h; exact ⟨(Z - 2) / 3, by omega⟩

theorem shift_down_inverts (W : Int) :
    (3 * W + 2 + 1) / 3 - 1 = W := by omega

/-- One high shift changes charge by at most one:
    `d ∈ {-1, 1}` gives `|d| = 1`, so a strict drop of
    margin at least 2 survives one adverse shift. -/
theorem charge_shift_bound {charge margin d : Int}
    (hd : d = 1 ∨ d = -1) (h : charge + margin ≤ 0)
    (hm : 2 ≤ margin) :
    charge + d < margin := by
  rcases hd with rfl | rfl <;> omega

/-- Contact clock window: for `M ≥ 30` the window
    `17..M` is nonempty and has at least 14 clocks. -/
theorem clock_window {M : Nat} (hM : 30 ≤ M) :
    17 ≤ M ∧ 14 ≤ M - 16 := by omega

/-- Two-arm permutation strictness: under either the
    identity or the swap matching, if both matched
    target ranks are strictly smaller, the sum of target
    ranks is strictly smaller than the sum of source
    ranks.  Hence a paired drop strictly decreases the
    total rank regardless of permutation. -/
theorem paired_sum_strict {a b c d : Int}
    (h : (c < a ∧ d < b) ∨ (c < b ∧ d < a)) :
    c + d < a + b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- Assembly with obstruction/CRT/merger inputs explicit. -/
theorem package
    (obstruction crt merger : Prop)
    (ho : obstruction) (hc : crt) (hm : merger)
    {a b c d : Int}
    (h : (c < a ∧ d < b) ∨ (c < b ∧ d < a)) :
    obstruction ∧ crt ∧ merger ∧ c + d < a + b :=
  ⟨ho, hc, hm, paired_sum_strict h⟩

end PairedHorizonShiftCore
