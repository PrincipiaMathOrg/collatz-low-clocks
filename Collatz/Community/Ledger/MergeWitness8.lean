import Collatz.Community.Ledger.MergeExtension

/-!
# The `τ = 8` merging witness (length 67) and `J_H(8) ≥ W_(H-67)`

Formalizes section 1 of findings note n-1f3fb6b821. With `T = shortcutStep` and
`A, W, J` as in `SurvivorModFour`, at `a = 91052566734242859239` and `L = 67`:

* `wordB8`, `wordBp8`: the shortcut words of `a` and `a + 8` (`true` = odd step),
  each of length 67 with 43 odd steps, both surviving (`2^j < 3^(odds in first j)`
  for every `1 ≤ j ≤ 67`), pinned to the orbits by `orbitWord_a8`/`orbitWord_a8_add`;
* `cB8_eq`: the affine constants satisfy `c_b = c_b' + 8 * 3^43`, with the endpoints
  pinned by `affine_a8`/`affine_a8_add`;
* `merge8`: `T^67 a = T^67 (a + 8) = 202533298764284367029` and `odd 67 a = odd 67 (a+8) = 43`;
* `a8_mem`, `a8_add_mem`: `a, a + 8 ∈ A 67`;
* `J8_ge`: `W (H - 67) ≤ J H 8` for every `H ≥ 67`, from `MergeExtension.J_ge_W`.

Serves `noDivergentOrbit`/`noNontrivialCycle` via the `StepOnS` overlap
coefficient (this part). Following the MergeWitness8488 pattern.
-/

namespace CollatzConjecture.MergeWitness8

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 8` merging pair (length 67, `o = 43`). -/
def a8 : ℕ := 91052566734242859239

/-- Shortcut word of `a8` over 67 steps (`true` = odd step). -/
def wordB8 : List Bool :=
    [true, true, true, false, true, true, true, false, true, false, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, true, false, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true, false, true, true, false, true]

/-- Shortcut word of `a8 + 8` over 67 steps (`true` = odd step). -/
def wordBp8 : List Bool :=
    [true, true, true, true, false, true, true, true, true, true, false, true, true, true,
    true, true, true, true, true, true, false, false, false, true, true, false, true, true,
    true, true, true, false, true, false, true, true, false, true, true, true, true, false,
    false, false, true, false, true, true, true, true, true, false, false, false, true, false,
    false, false, true, false, true, false, false, true, true, false, false]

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

theorem wordB8_len : wordB8.length = 67 := by decide +kernel

theorem wordBp8_len : wordBp8.length = 67 := by decide +kernel

theorem wordB8_oddcount : wordOdds 67 wordB8 = 43 := by decide +kernel

theorem wordBp8_oddcount : wordOdds 67 wordBp8 = 43 := by decide +kernel

theorem wordB8_heights :
    ∀ j < 68, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordB8 := by decide +kernel

theorem wordBp8_heights :
    ∀ j < 68, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordBp8 := by decide +kernel

theorem orbitWord_a8 : orbitWord a8 67 = wordB8 := by decide +kernel

theorem orbitWord_a8_add : orbitWord (a8 + 8) 67 = wordBp8 := by decide +kernel

theorem cB8_eq : wordC wordB8 = wordC wordBp8 + 8 * 3 ^ 43 := by decide +kernel

theorem affine_a8 :
    3 ^ 43 * a8 + wordC wordB8 = 202533298764284367029 * 2 ^ 67 := by decide +kernel

theorem affine_a8_add :
    3 ^ 43 * (a8 + 8) + wordC wordBp8 = 202533298764284367029 * 2 ^ 67 := by decide +kernel

theorem merge8 :
    shortcutStep^[67] a8 = 202533298764284367029 ∧
      shortcutStep^[67] (a8 + 8) = 202533298764284367029 ∧
      odd 67 a8 = 43 ∧ odd 67 (a8 + 8) = 43 := by
  decide +kernel

theorem a8_mem : a8 ∈ A 67 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a8_add_mem : a8 + 8 ∈ A 67 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J8_ge {H : ℕ} (hH : 67 ≤ H) : W (H - 67) ≤ J H 8 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge8
  exact J_ge_W hH a8_mem a8_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness8
