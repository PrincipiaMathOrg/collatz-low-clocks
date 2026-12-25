import Mathlib
import Collatz.Ledger.MixedResiduesMore

set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

/-!
# Tau = 80 witness, length 630 (findings note n-82384b68cb)

Serves `noDivergentOrbit` / `noNontrivialCycle` via `StepOnS`
(`CollatzConjecture.OneFamilyChainEndToEnd.StepOnS`): the S
conditional-density overlap chain needs, for the offset `tau = 80`, a
merging pair of shortcut words of some length `L` with
`J_H(80) >= W_(H-L)`. This file formalizes the exact witness of
n-82384b68cb: two words `b`, `b'` of length 630 over O (odd shortcut
input) and E (even shortcut input), each with 398 odd letters, prefix
heights `3^(o_j) > 2^j` for every `1 <= j <= 630` (`o_j` = odd count of
the length-`j` prefix), word numerators with
`c_b - c_b' = 80 * 3^398` (numerator convention: appending an odd
letter at position `j` sends `c` to `3 * c + 2^j`), and `a` below with
`shortcutStep^[630] a = shortcutStep^[630] (a + 80)`, both equal to
`endpoint`. The endpoint formulas
`2^630 * shortcutStep^[630] a = 3^398 * a + c_b` (and for `a + 80`)
tie the numerators to the actual shortcut orbit.

Missing interface: there are currently no Lean definitions of the
overlap coefficients `J_H(tau)` and `W_k` of n-82384b68cb in the
project (preflight: `LEDGER.md` has no `J_H`/`W` rows;
`TauRankReduction.tau` is the least-live-source rank and
`SuffixTauCriterion`'s tau is an unrelated ratio criterion, neither is
the offset tau here; `OneFamilyChainEndToEnd.StepOnS` is the target
predicate but carries no `J`/`W` coefficient lemmas). So
`J_H(80) >= W_(H-630)` cannot yet be stated against existing project
definitions; this file lands exactly the witness/word facts such a
statement would consume, and that implication, with `(PAIR)`/`TAIL`,
`C_merge`, non-merging negligibility and the S constant/cover, remains
open. Neither row-314 callback nor `ChartAsk` is discharged here, and
the Collatz conjecture is not proved or claimed close.
-/

namespace CollatzConjecture.Tau80WitnessL630

open CollatzConjecture

/-- The word `b` of n-82384b68cb (`true` = O, `false` = E). -/
def wordB : List Bool := [true, true, true, true, false, true, false, true, true, false, false, true, true, true, false, true, false, true, false, true, true, true, true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, false, true, true, true, true, false, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, true, false, true, false, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, false, true, false, true, true, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, false, true, true, true, true, false, false, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, true, false, false, true, true, true, false, true, false, true, false, true, true, true, true, false, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, false, true, false, true, false, true, true, false, true]

/-- The word `b'` of n-82384b68cb (`true` = O, `false` = E). -/
def wordBp : List Bool := [true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, false, false, false, true, false, true, false, true, true, true, false, true, false, true, true, false, false, true, false, true, true, false, true, true, true, true, false, true, false, true, false, false, true, true, false, true, true, false, true, true, false, true, false, true, true, true, true, false, true, false, true, true, false, true, false, false, true, true, true, true, false, true, true, false, true, false, true, true, true, false, true, true, false, false, false, true, true, true, false, true, false, true, true, false, false, false, true, true, true, true, false, true, false, true, true, true, true, false, false, true, true, true, false, true, false, false, true, true, true, true, false, true, false, true, false, true, true, true, true, false, true, true, false, false, true, false, true, true, true, true, true, false, true, true, false, false, false, false, true, false, true, true, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, true, true, true, false, true, true, true, false, false, true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, false, true, true, true, false, true, true, true, false, true, false, false, true, false, true, true, true, true, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, true, true, false, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, false, false, true, false, true, false, true, true, true, true, false, true, false, true, false, false, true, true, true, true, false, true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, false, true, false, true, true, true, false, true, true, false, true, true, true, true, false, true, true, false, false, true, true, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, true, true, true, true, false, true, false, true, false, true, true, false, true, true, true, false, true, true, false, false, true, true, false, true, true, false, true, true, true, true, false, false, true, false, true, false, true, false, true, false, false, true, true, true, true, true, false, false, true, true, false, true, false, true, false, true, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, false, true, true, true, true, false, true, false, true, true, false, false, true, true, false, true, true, true, true, false, true, false, false, true, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, true, true, false, true, false, true, true, false, true, true, true, false, false, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, false, true, true, false, true, false, false, true, true, true, true, false, true, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, true, true, true, true, false, true, true, false, true, false, false, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false, true, true, true, false, false, false, true, true, true, true, false, true, true, false, false, true, true, true, false, false, false, false, true, true, false, false]

/-- The witness start `a` of n-82384b68cb. -/
def a : ℕ := 2519612385136334120586900715107178194980843774277130389770919181803258902417607170301006206730379369945504490761102463979256253352187809547576379670048990747984035664244384477179491988100143

/-- The common endpoint `shortcutStep^[630] a`. -/
def endpoint : ℕ := 4432980741536655197530802738772615479521686471629758996471736450773448948367621316884072052841804149501150780111754892228926651494001156260505089803366817586006573804310999566477418941012552

/-- Odd letters in a word prefix sense: count of `true` entries. -/
def oddCount (w : List Bool) : ℕ := (w.filter (fun x => x)).length

/-- Word numerator accumulator: appending an odd letter (true) at
position `j` sends `c` to `3 * c + 2 ^ j`; even letters leave `c`. -/
def wordNumAux : List Bool → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | false :: tl, j, acc => wordNumAux tl (j + 1) acc
  | true :: tl, j, acc => wordNumAux tl (j + 1) (3 * acc + 2 ^ j)

/-- The numerator `c_w` with `2^|w| * (endpoint) = 3^(oddCount w) * x + c_w`
along any orbit following `w`. -/
def wordNum (w : List Bool) : ℕ := wordNumAux w 0 0

theorem wordB_length : wordB.length = 630 := by decide

theorem wordBp_length : wordBp.length = 630 := by decide

theorem wordB_oddCount : oddCount wordB = 398 := by decide

theorem wordBp_oddCount : oddCount wordBp = 398 := by decide

theorem wordB_heights : ∀ j : ℕ, j < 631 →
    j = 0 ∨ 2 ^ j < 3 ^ (oddCount (wordB.take j)) := by decide

theorem wordBp_heights : ∀ j : ℕ, j < 631 →
    j = 0 ∨ 2 ^ j < 3 ^ (oddCount (wordBp.take j)) := by decide

theorem wordNum_sub : wordNum wordB - wordNum wordBp = 80 * 3 ^ 398 := by
  decide

set_option maxHeartbeats 3200000 in
theorem merge : shortcutStep^[630] a = shortcutStep^[630] (a + 80) := by
  decide

set_option maxHeartbeats 3200000 in
theorem endpoint_eq : shortcutStep^[630] a = endpoint := by
  decide

set_option maxHeartbeats 3200000 in
theorem endpoint_formula_a :
    2 ^ 630 * shortcutStep^[630] a = 3 ^ 398 * a + wordNum wordB := by
  decide

set_option maxHeartbeats 3200000 in
theorem endpoint_formula_a_add :
    2 ^ 630 * shortcutStep^[630] (a + 80) =
      3 ^ 398 * (a + 80) + wordNum wordBp := by
  decide

#print axioms merge
#print axioms wordNum_sub
#print axioms wordB_heights

end CollatzConjecture.Tau80WitnessL630
