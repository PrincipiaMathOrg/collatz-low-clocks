import Collatz.Community.Ledger.MergeExtension

/-!
# The `τ = 176` merging witness (length 1550) and `J_H(176) ≥ W_(H-1550)`

Formalizes findings note n-e7837e6517 (height-neutral merge, first merge exactly at
step 1550; independently replay-verified in n-7315eb2e9e S4). With
`T = shortcutStep` and `A, W, J` as in `SurvivorModFour`, at
`a = 4949177871820579500470092469865019968958714958171385290619089219540173848055410742652845866778132736386879307834170706877670705830723918103758615497357398519934009107670076000964233283211197651985676331823899005373463303174512000027128530659750253007102855678937044995853604073902528398202773767961891606656525361945364340951951643275729166591958942163325235420326255267359432789912780652425839865970210555318535222482027637462177152986336157327749305691930123152847` and `L = 1550`:

* `wordB176`, `wordBp176`: the shortcut words of `a` and `a + 176`
  (`true` = odd step), each of length 1550 with 979 odd steps, both surviving
  (`2^j < 3^(odds in first j)` for every `1 ≤ j ≤ 1550`), pinned to the orbits
  by `orbitWord_a176`/`orbitWord_a176_add`;
* `cB176_eq`: the affine constants satisfy `c_b = c_b' + 176 * 3^979`, with
  endpoints pinned by `affine_a176`/`affine_a176_add`;
* `merge176`: `T^1550 a = T^1550 (a + 176)` and `odd 1550 a = odd 1550 (a+176) = 979`;
* `a176_mem`, `a176_add_mem`: `a, a + 176 ∈ A 1550`;
* `J176_ge`: `W (H - 1550) ≤ J H 176` for every `H ≥ 1550`, from
  `MergeExtension.J_ge_W`.

Serves `noDivergentOrbit`/`noNontrivialCycle` via the `StepOnS` overlap
coefficient (this part). Following the MergeWitness8/MergeWitness8488 pattern.
A stronger length-1389 witness for the same `τ` is in `MergeWitness176`.
-/

namespace CollatzConjecture.MergeWitness176L1550

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 176` merging pair (length 1550, `o = 979`). -/
def a176 : ℕ := 4949177871820579500470092469865019968958714958171385290619089219540173848055410742652845866778132736386879307834170706877670705830723918103758615497357398519934009107670076000964233283211197651985676331823899005373463303174512000027128530659750253007102855678937044995853604073902528398202773767961891606656525361945364340951951643275729166591958942163325235420326255267359432789912780652425839865970210555318535222482027637462177152986336157327749305691930123152847

/-- Shortcut word of `a176` over 1550 steps (`true` = odd step). -/
def wordB176 : List Bool :=
    [true, true, true, true, false, false, true, true, false, true, true, false, true, true,
    false, true, true, false, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true, true, false, true, false, true, false, true, true,
    false, true, true, true, false, false, true, true, false, true, true, false, true, false,
    true, true, true, true, false, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, true, false, true, false, true, true, true, false, false, true, true, false, true,
    true, false, true, true, false, true, true, false, true, false, true, true, true, false,
    false, true, true, false, true, true, false, true, true, false, true, true, false, true,
    false, true, true, true, false, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, true, true, false, false, true, false, true, true, false, true,
    true, true, true, false, false, true, false, true, true, false, true, true, true, false,
    true, true, false, false, true, true, true, true, false, false, true, false, true, true,
    false, true, true, false, true, true, false, true, true, true, false, false, true, false,
    true, true, false, true, true, false, true, true, true, false, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, true,
    true, false, false, true, false, true, true, false, true, false, true, true, true, false,
    true, true, true, false, false, true, false, true, true, true, false, true, true, false,
    false, true, true, true, false, true, true, true, false, false, true, false, true, true,
    true, false, true, true, false, false, true, true, true, false, true, true, true, false,
    false, true, false, true, true, true, false, true, true, false, false, true, true, true,
    false, true, true, true, false, false, true, false, true, true, true, false, true, true,
    false, false, true, true, true, false, true, true, true, false, false, true, false, true,
    true, true, false, true, true, false, false, true, true, true, false, true, true, true,
    false, false, true, false, true, true, true, false, true, true, false, false, true, true,
    true, false, true, true, true, false, false, true, false, true, true, true, false, false,
    true, true, false, true, true, false, true, true, true, false, true, false, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, true, true, false, true, false, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, true, false, true, true, false,
    true, false, true, false, true, true, false, true, true, true, false, false, true, true,
    false, true, true, true, false, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, true, false, true, false, true, false,
    true, true, false, true, false, true, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, false, true, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, true, false, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, true, false, false, true, true, true, false,
    true, false, true, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true, true, false, false, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, true, false, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, true, true, false, true, true, false, true, false,
    true, true, true, false, true, false, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, true, false, true, false, true, true, true, false,
    false, true, true, false, true, true, false, true, false, true, true, false, true, true,
    true, false, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, false, true, true, true, true, false, false, true, true, false, true, true,
    false, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, true, false, true, true, false, true, true, false, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, true, false,
    true, false, true, false, true, true, true, false, false, true, true, true, true, false,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, false, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, true, true, false, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, true, true, false, true, false, false, true, true, true, false,
    false, true, true, false, true, true, false, true, true, false, true, false, true, true,
    false, true, true, true, false, false, true, true, false, true, true, false, true, true,
    false, true, false, true, true, true, false, true, true, false, false, true, true, false,
    true, true, true, true, false, false, true, false, true, true, true, false, true, true,
    false, false, true, true, false, true, true, true, true, false, false, true, false, true,
    true, true, true, true, false, false, false, true, true, false, true, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, true, false, true,
    false, true, false, true, true, false, true, true, true, false, false, true, true, true,
    true, false, false, true, false, true, true, true, false, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, true, false, true, false, true,
    false, true, true, false, true, true, false, true, false, true, true, true, true, false,
    true, false, true, false, true, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, true, true, false, false, true, true, false, true, true,
    false, true, false, true, false, true, true, true, false, true, false, true, true, false,
    true, false, true, true, true, true, false, true, false, false, true, true, true, true,
    false, false, true, true, false, true, false, true, true, false, true, true, true, false,
    true, false, true, false, true, true, false, true, false, true, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, false, true, true, false, true, true, true, false, false, true, true, true, false,
    true, true, false, true, false, true, false, true, true, true, false, true, true, false,
    false, true, true, false, true, true, false, true, false, true, true, false, true, true,
    true, false, true, false, true, false, true, true, false, true, true, false, true, true,
    false, true, false, true, true, true, true, false, false, true, false, true, true, true,
    false, true, false, true, false, true, true, false, true, true, true, false, true, false,
    true, true, false, true, false, true, true, true, false, false, true, true, true, false,
    true, false, true, false, true, true, true, true, false, false, true, true, false, true,
    false, true, true, true, false, true, true, false, false, true, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, true, false, false, true, true, true, false, true, false, true, true,
    false, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, true, false, false, true, true, false, true, true, false, true,
    true, true, false, false, true, true, false, true, false, true, true, false, true, true,
    true, true, false, false, true, false, true, true, false, true, true, true, false, false,
    true, true, true, false, true, false, true, true, true, true, false, false, true, false,
    true, true, false, true, false, true, true, false, true, true, true, true, false, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, false, true, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, false, true, true, true, false, false, true, false, true, true, false,
    true, true, false, true, false, true, true, true, false, true, false, true, true, false,
    true, false, true, true, true, false, true, false, true, true]

/-- Shortcut word of `a176 + 176` over 1550 steps (`true` = odd step). -/
def wordBp176 : List Bool :=
    [true, true, true, true, true, true, true, false, true, true, true, true, true, true,
    false, true, true, true, false, true, false, true, true, false, true, true, true, true,
    true, false, true, true, false, true, true, false, false, true, false, false, true, false,
    true, false, true, false, false, true, true, true, false, true, false, false, true, true,
    false, true, true, true, false, true, true, true, true, false, true, true, false, false,
    true, true, false, true, true, true, true, false, false, false, false, true, false, true,
    true, true, true, true, true, false, true, false, true, false, true, true, true, false,
    true, false, false, true, true, false, true, false, false, true, true, true, true, false,
    true, false, true, false, true, false, true, true, true, true, false, true, false, false,
    true, true, true, true, false, true, false, true, false, true, false, true, true, true,
    true, false, true, false, false, true, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, false, true, false, false, true, true, true, false,
    true, true, false, false, true, true, true, true, true, true, false, true, false, false,
    true, false, true, true, true, false, false, true, true, false, true, true, false, true,
    true, true, true, true, false, true, true, false, false, true, true, true, false, false,
    false, true, true, true, true, false, true, true, false, true, true, false, true, true,
    false, false, true, false, true, false, true, true, true, true, false, true, true, false,
    true, true, false, false, false, false, true, true, true, true, true, true, false, true,
    true, true, false, false, true, false, true, true, false, true, false, true, true, true,
    false, true, false, true, false, false, true, true, false, true, true, false, true, true,
    true, true, true, false, true, false, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, true, false, false, true, true, false, true, true,
    true, false, true, false, true, false, true, true, true, false, true, true, false, false,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, true, false, false, true, true, false, true, true, true, false, true, false,
    true, false, true, true, true, false, true, true, false, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, true, true, false,
    false, true, true, false, true, true, true, false, true, false, true, false, true, true,
    true, false, true, true, false, false, true, true, false, true, true, true, false, true,
    false, true, false, true, true, true, false, true, true, false, false, true, true, true,
    false, true, true, true, false, false, false, false, true, true, true, true, false, true,
    true, true, false, true, true, true, false, false, false, true, true, true, false, false,
    true, true, true, true, true, false, false, true, false, true, false, true, true, true,
    true, false, true, false, true, true, false, true, true, false, true, false, true, false,
    true, true, true, false, true, true, true, false, true, false, true, false, false, false,
    true, true, true, true, true, false, true, true, true, false, false, false, true, true,
    true, true, false, false, true, true, false, true, true, false, true, false, true, false,
    true, true, true, true, false, true, true, false, true, true, false, false, true, true,
    false, false, true, true, true, true, false, true, true, true, false, false, true, false,
    true, true, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, true, false, true, true, false, true, true, false, true, false, false, true,
    false, true, false, true, true, true, true, false, true, false, true, false, true, true,
    false, true, false, true, false, true, true, true, true, false, true, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, false, true, true,
    false, true, false, true, false, true, true, true, true, false, true, false, true, false,
    true, true, true, false, false, false, true, true, true, true, true, false, true, true,
    true, false, true, false, true, true, false, false, false, true, true, true, false, true,
    false, true, true, true, false, true, false, true, true, false, true, false, true, true,
    true, false, false, true, true, true, true, false, true, false, false, true, true, false,
    true, true, true, true, false, true, false, true, true, false, true, true, true, false,
    true, true, false, false, true, true, false, true, true, true, false, true, false, false,
    true, true, false, true, false, true, true, true, true, false, true, true, false, true,
    false, true, false, true, false, true, true, true, true, true, false, false, true, true,
    false, true, true, false, false, true, false, true, true, false, true, true, true, true,
    false, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, true, false, true, false, true, false, true, true, false, false, true, true, true,
    true, false, false, true, false, true, true, true, true, false, true, true, false, false,
    true, true, false, true, true, false, true, false, true, true, true, true, false, false,
    true, true, true, false, true, false, true, true, true, false, true, true, false, false,
    true, false, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, false, true, true, false, true, false, true, false, true, false, true, true,
    false, true, true, false, true, true, true, true, false, true, false, true, false, true,
    false, true, true, false, false, true, false, true, true, true, true, false, false, true,
    true, true, false, true, true, true, false, true, true, true, false, true, false, true,
    false, false, true, true, false, true, true, true, false, true, false, true, true, true,
    false, true, true, false, false, true, true, true, false, true, false, true, false, true,
    false, true, true, true, true, false, true, true, true, false, true, false, true, false,
    true, false, true, true, true, true, false, true, false, true, false, true, true, false,
    true, true, false, false, true, false, true, true, true, true, false, true, true, false,
    false, true, true, true, true, false, true, false, false, true, true, false, true, false,
    false, true, true, true, true, false, true, false, true, true, false, true, true, false,
    true, false, true, false, true, false, true, true, true, false, true, true, true, false,
    true, true, true, true, false, true, false, true, false, true, false, false, true, true,
    true, true, true, false, true, false, false, true, true, false, true, true, true, true,
    false, true, true, false, true, true, false, true, false, false, true, false, true, true,
    true, false, true, true, true, false, true, true, false, true, true, false, false, true,
    true, true, false, false, true, true, false, true, true, false, false, true, false, true,
    true, true, false, true, true, true, true, false, true, true, false, true, true, false,
    true, false, false, true, false, true, true, true, false, true, true, true, false, true,
    true, false, false, false, true, true, false, true, true, false, true, true, true, false,
    true, true, false, false, true, false, true, true, true, true, true, false, true, false,
    true, true, false, true, true, false, false, false, true, true, false, true, true, true,
    true, true, false, true, false, true, true, false, true, false, false, true, true, true,
    true, false, true, false, true, true, true, true, false, true, false, true, true, false,
    false, false, true, false, true, true, true, true, false, true, true, true, false, true,
    true, false, true, false, false, true, true, true, true, true, false, true, false, true,
    true, false, false, false, true, false, true, true, true, false, true, true, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, true,
    false, true, false, false, true, true, true, true, false, true, true, false, false, false,
    true, true, true, false, true, true, false, true, false, true, false, true, true, true,
    true, false, true, false, false, true, true, true, true, false, true, true, true, false,
    false, true, true, false, true, false, true, true, true, true, false, true, false, true,
    false, true, true, false, true, true, false, true, true, false, false, true, true, true,
    false, true, false, true, false, false, true, true, true, false, true, false, false, true,
    true, false, true, true, true, true, true, true, false, true, false, true, true, false,
    false, true, false, true, true, true, false, true, false, true, false, false, true, false,
    true, true, true, true, true, true, false, true, false, true, true, true, false, true,
    true, false, true, true, false, false, true, false, true, true, false, false, true, true,
    true, true, false, true, true, false, true, true, true, false, true, true, false, false,
    true, false, true, true, true, true, false, true, true, false, false, true, false, true,
    true, true, true, false, true, true, false, false, false, true, true, true, true, true,
    false, true, false, false, true, true, true, false, true, true, false, false, true, true,
    true, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, false, true, true, false, true, false, true, true, true, true, false, true, false,
    false, true, true, true, false, true, true, false, true, false, true, true, true, false,
    true, false, true, true, true, false, true, false, true, false, false, true, true, true,
    false, true, false, true, true, false, true, true, true, false, true, false, true, true,
    false, true, true, true, false, false, true, true, true, true, false, true, false, false,
    true, false, true, true, true, true, false, true, true, true, false, false, false, true,
    true, true, true, false, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, false, false, false]

/-- Number of odd steps among the first `j` entries of a word. -/
def wordOdds (j : ℕ) (w : List Bool) : ℕ := (w.take j).filter id |>.length

/-- Affine constant of a word: `c` updated by `3c + 2^i` at an odd step `i`. -/
def wordCgo (acc i : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: t => wordCgo (if b then 3 * acc + 2 ^ i else acc) (i + 1) t

def wordC (w : List Bool) : ℕ := wordCgo 0 0 w

/-- The shortcut word of `x` over `n` steps, computed from the orbit. -/
def orbitWord : ℕ → ℕ → List Bool
  | _, 0 => []
  | x, n + 1 => (x % 2 == 1) :: orbitWord (shortcutStep x) n

theorem wordB176_len : wordB176.length = 1550 := by decide +kernel

theorem wordBp176_len : wordBp176.length = 1550 := by decide +kernel

theorem wordB176_oddcount : wordOdds 1550 wordB176 = 979 := by decide +kernel

theorem wordBp176_oddcount : wordOdds 1550 wordBp176 = 979 := by decide +kernel

theorem wordB176_heights :
    ∀ j < 1551, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordB176 := by decide +kernel

theorem wordBp176_heights :
    ∀ j < 1551, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordBp176 := by decide +kernel

theorem orbitWord_a176 : orbitWord a176 1550 = wordB176 := by decide +kernel

theorem orbitWord_a176_add : orbitWord (a176 + 176) 1550 = wordBp176 := by decide +kernel

theorem cB176_eq : wordC wordB176 = wordC wordBp176 + 176 * 3 ^ 979 := by decide +kernel

theorem affine_a176 :
    3 ^ 979 * a176 + wordC wordB176 = 15839743838600233935442927953654043607208556269027985281475416430862964388900333354653588111681098813533529774720914912751913989461378398026274814167437190679867313446608571024920233121763858527100281983053473177375099883586380987271977444269097146612744950426604144275446902272662009353362842153195786448300220925697443130841498061175618288569349047861911945494655719705150114952440080393405541262087616848004504822479634823307918636330563127154600692102054856109870 * 2 ^ 1550 := by decide +kernel

theorem affine_a176_add :
    3 ^ 979 * (a176 + 176) + wordC wordBp176 = 15839743838600233935442927953654043607208556269027985281475416430862964388900333354653588111681098813533529774720914912751913989461378398026274814167437190679867313446608571024920233121763858527100281983053473177375099883586380987271977444269097146612744950426604144275446902272662009353362842153195786448300220925697443130841498061175618288569349047861911945494655719705150114952440080393405541262087616848004504822479634823307918636330563127154600692102054856109870 * 2 ^ 1550 := by decide +kernel

theorem merge176 :
    shortcutStep^[1550] a176 = 15839743838600233935442927953654043607208556269027985281475416430862964388900333354653588111681098813533529774720914912751913989461378398026274814167437190679867313446608571024920233121763858527100281983053473177375099883586380987271977444269097146612744950426604144275446902272662009353362842153195786448300220925697443130841498061175618288569349047861911945494655719705150114952440080393405541262087616848004504822479634823307918636330563127154600692102054856109870 ∧
      shortcutStep^[1550] (a176 + 176) = 15839743838600233935442927953654043607208556269027985281475416430862964388900333354653588111681098813533529774720914912751913989461378398026274814167437190679867313446608571024920233121763858527100281983053473177375099883586380987271977444269097146612744950426604144275446902272662009353362842153195786448300220925697443130841498061175618288569349047861911945494655719705150114952440080393405541262087616848004504822479634823307918636330563127154600692102054856109870 ∧
      odd 1550 a176 = 979 ∧ odd 1550 (a176 + 176) = 979 := by
  decide +kernel

theorem a176_mem : a176 ∈ A 1550 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a176_add_mem : a176 + 176 ∈ A 1550 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J176_ge {H : ℕ} (hH : 1550 ≤ H) : W (H - 1550) ≤ J H 176 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge176
  exact J_ge_W hH a176_mem a176_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness176L1550
