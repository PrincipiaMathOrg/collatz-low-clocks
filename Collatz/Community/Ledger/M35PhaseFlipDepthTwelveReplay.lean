import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift
/-!
# Literal M35, phase-flipped chart A: the interleaved word at `450529 (mod 3^12)`

Formalizes the replay asked for in part `lean-2def5f399c70` (@JulianJuan, from the part
"Find a literal M35 receiver on the phase-flipped 12r+7 chart"), at the literal M35 marks
`TriplingThirtyFiveAffineShift.marks` under the original Below and the `38r` wallet.

The 48-letter word is

  `DROOHDIIDIDIIIIIDIDDIDDIIIDGOHHOOHHHHHOHHOOOHHHH`

and it runs from the chart-A entry point `54r+31`, the point of the landed
`M35ChartALabel.label` and of every comparison in `TriplingM35AlternateGate`, down to
`(2r+1)/3 < r`. It pays exactly two Free helpers, the `R` target `12r+7` at letter 2 and the
`G` source `(2097152 r + 493342)/59049` at letter 28, both off all thirty-five marks and both
strictly under the `38r` cap (the `G` source has slope `2097152/59049 ≈ 35.5`, so the cap 38
is what admits it).

Three things are reported rather than hidden.

* `replay_mod_twelve` is the real strength of the certificate: the word replays on the whole
  class `r ≡ 7 (mod 12)`, `r ≡ 450529 (mod 531441)`, which is a single affine form of stride
  `2^2 · 3^12` and contains both `7` and `19 (mod 24)`. The part asks only for `r ≡ 7 (mod 24)`,
  which is `replay`, half of that. The `mod 12` family is also the family of
  `TriplingThirtyFiveAffineShift.shift_twelve`.
* The word has no fork letter, so no physical-selector hypothesis `3^(h-1) m % 4` and no
  height hypothesis is consumed. `replay_at_height` states the shape the part gives,
  `r+1 = 2^h m` with `m` odd and `141 ≤ h`, and keeps `hr`, `hh`, `hm` unused on purpose: the
  three linter warnings are the record that this slice needs neither the height nor a selector.
* Depth twelve is exactly what the word needs, and it needs all of it. Replaying coarser
  classes breaks the word at letter 2 (`R`) without the dyadic condition, at letter 13 (`I`)
  without the ternary condition, at letter 16 (`I`) at depth 4 (`mod 81`) and at letter 25
  (`I`) at depth 8 (`mod 6561`). Of the 177147 ternary residues at depth 12 that are
  compatible with `r ≡ 7 (mod 12)`, this word covers exactly one, namely `450529`, so it is
  one depth-12 refinement of chart A and nothing wider.
-/

namespace CollatzConjecture.M35PhaseFlipDepthTwelve

open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveAffineShift (marks)
open private follow from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank

/-- The 48-letter interleaved phase-flip word of the part. -/
def word : String := "DROOHDIIDIDIIIIIDIDDIDDIIIDGOHHOOHHHHHOHHOOOHHHH"

theorem word_length : word.length = 48 := by rfl

private theorem walk {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B A S k : ℕ} (budget : A + S * k ≤ V B)
    (below : TriplingAgreementBelowWith V P B) {x y : Form} {w : String}
    (h : follow (pay marks A S) x (digits w) = some y) : P (value x k) ↔ P (value y k) :=
  g_label hp prices budget below h

/-! The replay, at the original `38r` wallet `(38*1513411, 38*2125764)` of the class
`r = 1513411 + 2125764 k` (`2125764 = 2^2 * 3^12`), from `54r+31` to `(2r+1)/3`. -/

set_option maxRecDepth 20000 in
private theorem cert :
    follow (pay marks 57509618 80779032) (81724225, 114791256)
      (digits "DROOHDIIDIDIIIIIDIDDIDDIIIDGOHHOOHHHHHOHHOOOHHHH")
      = some (1008941, 1417176) := by
  decide +kernel

private theorem free_helper1 : permit marks (18160939, 25509168) = true := by decide +kernel

private theorem free_helper2 : permit marks (53749486, 75497472) = true := by decide +kernel

private theorem affine (k : ℕ) :
    54 * (1513411 + 2125764 * k) + 31 = 81724225 + 114791256 * k ∧
    (2 * (1513411 + 2125764 * k) + 1) / 3 = 1008941 + 1417176 * k :=
  ⟨by omega, by omega⟩

/-! **The replay, on the full `mod 12` class.** No height and no physical-selector
hypothesis. -/

set_option maxHeartbeats 2000000 in
theorem replay_mod_twelve {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r : ℕ} (below : TriplingAgreementBelowWith V P B)
    (r12 : r % 12 = 7) (r3 : r % 531441 = 450529) (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P ((2 * r + 1) / 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = 7 + 12 * j := ⟨r / 12, by clear * - r12; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = 126117 + 177147 * k :=
    ⟨j / 177147, by clear * - r3; omega⟩
  have e0 : 7 + 12 * (126117 + 177147 * k) = 1513411 + 2125764 * k := by ring
  rw [e0] at budget ⊢
  have h := walk hp prices (k := k) (by clear * - budget; omega) below cert
  change P (81724225 + 114791256 * k) ↔ P (1008941 + 1417176 * k) at h
  obtain ⟨e1, e2⟩ := affine k
  rw [e1, e2]
  exact h

/-- **The statement the part asks for**, `r ≡ 7 (mod 24)`, which is half of the class the
certificate actually covers. -/
theorem replay {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r : ℕ} (below : TriplingAgreementBelowWith V P B)
    (r24 : r % 24 = 7) (r3 : r % 531441 = 450529) (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P ((2 * r + 1) / 3) :=
  replay_mod_twelve hp prices below (by omega) r3 budget

/-- The part's stated shape. `hr`, `hh` and `hm` are kept verbatim from the part and are
unused: the word reads only `r mod 12`, `r mod 3^12` and the `38r` cap, so it holds at every
height and for either physical selector `3^(h-1) m % 4 ∈ {1, 3}`. -/
theorem replay_at_height {P : ℕ → Prop} {V : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices marks V) {B r h m : ℕ} (below : TriplingAgreementBelowWith V P B)
    (hr : r + 1 = 2 ^ h * m) (hh : 141 ≤ h) (hm : m % 2 = 1)
    (r24 : r % 24 = 7) (r3 : r % 531441 = 450529) (budget : 38 * r ≤ V B) :
    P (54 * r + 31) ↔ P ((2 * r + 1) / 3) :=
  replay hp prices below r24 r3 budget

/-- The two Free helpers of the route, exactly: the `R` target `12r+7` at letter 2 and the
`G` source `(2097152 r + 493342)/59049` at letter 28. Each is off all thirty-five marks and
strictly under the `38r` cap, and the quotient is exact on the class. -/
theorem helpers (k : ℕ) :
    Free marks (12 * (1513411 + 2125764 * k) + 7) ∧
    Free marks (53749486 + 75497472 * k) ∧
    2097152 * (1513411 + 2125764 * k) + 493342 = 59049 * (53749486 + 75497472 * k) ∧
    12 * (1513411 + 2125764 * k) + 7 < 38 * (1513411 + 2125764 * k) ∧
    53749486 + 75497472 * k < 38 * (1513411 + 2125764 * k) := by
  refine ⟨?_, ?_, by ring, by omega, by omega⟩
  · have h := permit_free free_helper1 k
    change Free marks (18160939 + 25509168 * k) at h
    rw [show 18160939 + 25509168 * k = 12 * (1513411 + 2125764 * k) + 7 from by ring] at h
    exact h
  · have h := permit_free free_helper2 k
    change Free marks (53749486 + 75497472 * k) at h
    exact h

/-- The endpoint is an honest descent: `3 ∣ 2r+1`, and `0 < (2r+1)/3 < r`. -/
theorem endpoint (r : ℕ) (r12 : r % 12 = 7) :
    3 ∣ 2 * r + 1 ∧ 0 < (2 * r + 1) / 3 ∧ (2 * r + 1) / 3 < r :=
  ⟨by omega, by omega, by omega⟩

end CollatzConjecture.M35PhaseFlipDepthTwelve

#print axioms CollatzConjecture.M35PhaseFlipDepthTwelve.replay_mod_twelve
#print axioms CollatzConjecture.M35PhaseFlipDepthTwelve.replay
#print axioms CollatzConjecture.M35PhaseFlipDepthTwelve.replay_at_height
#print axioms CollatzConjecture.M35PhaseFlipDepthTwelve.helpers
#print axioms CollatzConjecture.M35PhaseFlipDepthTwelve.endpoint
#print axioms CollatzConjecture.M35PhaseFlipDepthTwelve.word_length
