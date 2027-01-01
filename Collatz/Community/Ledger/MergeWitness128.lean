import Collatz.Community.Ledger.MergeExtension

/-!
# The `τ = 128` merging witness (length 999) and `J_H(128) ≥ W_(H-999)`

Formalizes findings note n-38e7082ec1. With `T = shortcutStep` and
`A, W, J` as in `SurvivorModFour`, at
`a = 1425160946018725460295109069755290932013967841072451675994986995669515396629648231027973159498956104084514958175442889360268577975024000256117836292780593818043227161673136458084988695446984047000845276038642017906887963053051766845764622904860509298536753190919578225102579632107833851864998216350079` and `L = 999`:

* `wordB128`, `wordBp128`: the shortcut words of `a` and `a + 128`
  (`true` = odd step), each of length 999 with 631 odd steps, both surviving
  (`2^j < 3^(odds in first j)` for every `1 ≤ j ≤ 999`), pinned to the orbits
  by `orbitWord_a128`/`orbitWord_a128_add`;
* `cB128_eq`: the affine constants satisfy `c_b = c_b' + 128 * 3^631`, with
  endpoints pinned by `affine_a128`/`affine_a128_add`;
* `merge128`: `T^999 a = T^999 (a + 128)` and `odd 999 a = odd 999 (a+128) = 631`;
* `a128_mem`, `a128_add_mem`: `a, a + 128 ∈ A 999`;
* `J128_ge`: `W (H - 999) ≤ J H 128` for every `H ≥ 999`, from
  `MergeExtension.J_ge_W`.

Serves `noDivergentOrbit`/`noNontrivialCycle` via the `StepOnS` overlap
coefficient (this part). Following the MergeWitness8/MergeWitness8488 pattern.
-/

namespace CollatzConjecture.MergeWitness128

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 128` merging pair (length 999, `o = 631`). -/
def a128 : ℕ := 1425160946018725460295109069755290932013967841072451675994986995669515396629648231027973159498956104084514958175442889360268577975024000256117836292780593818043227161673136458084988695446984047000845276038642017906887963053051766845764622904860509298536753190919578225102579632107833851864998216350079

/-- Shortcut word of `a128` over 999 steps (`true` = odd step). -/
def wordB128 : List Bool :=
    [true, true, true, true, true, true, true, false, false, false, false, true, true, true,
    false, true, true, false, false, true, true, true, false, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, true, false, true, false, true, true,
    true, true, false, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, true, false, false, true, true, false, true,
    true, true, false, true, true, false, false, true, true, true, false, true, false, true,
    false, true, true, false, true, true, true, false, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, false, true, true, false, true, true, false, true, true, true,
    false, true, false, true, true, false, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, true,
    false, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, true, true, false, false, true, true, true, false, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, false, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, false, true, true, true, true,
    false, false, true, false, true, true, true, true, false, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, true, false, false, true, false, true, true, false, true, true, false, true,
    false, true, true, true, false, true, false, true, true, true, false, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, false,
    true, true, false, true, true, false, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, false, true, true, false, true, false, true, true, true, false, true,
    false, true, true, false, true, true, false, true, true, false, true, true, false, true,
    true, false, false, true, true, false, true, true, true, false, false, true, true, true,
    true, false, false, true, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, false, true, true, true, false,
    true, false, true, false, true, true, false, true, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, false, true, true, false, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, true, false, true, false,
    true, false, true, true, false, true, true, false, true, true, false, true, false, true,
    true, true, true, false, false, true, false, true, true, true, false, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, false, true, true, false, true, true, true, true, false, false,
    true, false, true, true, true, false, true, false, true, true, false, true, false, true,
    true, true, false, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, true, false, true, false, true, true,
    false, true, true, false, true, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, true, false, true, true, false, true, true, false, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, true,
    false, true, false, true, true, false, true, true, true, true, false, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, true, true,
    false, false, true, true, false, true, false, true, true, true, true, false, false, true,
    false, true, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true]

/-- Shortcut word of `a128 + 128` over 999 steps (`true` = odd step). -/
def wordBp128 : List Bool :=
    [true, true, true, true, true, true, true, true, true, false, true, true, false, true,
    true, true, false, true, true, false, true, true, true, true, true, false, true, true,
    false, true, false, true, false, true, true, true, true, false, false, false, false, true,
    true, false, false, true, true, false, true, true, true, true, true, false, true, false,
    true, true, false, true, false, true, false, true, true, true, true, false, false, false,
    true, true, true, true, false, false, false, false, true, true, true, true, false, false,
    true, true, false, true, true, false, true, true, false, true, true, false, true, true,
    true, true, true, false, true, false, false, true, false, true, false, true, true, true,
    true, false, true, true, true, true, true, false, true, false, true, false, true, true,
    true, false, true, true, false, true, false, false, true, true, false, true, true, true,
    false, true, true, false, true, true, false, false, false, true, true, true, false, true,
    true, true, false, true, true, false, false, false, false, true, true, true, true, true,
    true, false, false, false, true, true, true, true, false, false, true, false, true, true,
    true, true, false, true, true, true, true, false, true, false, true, true, true, false,
    false, true, false, true, false, true, false, true, true, false, true, true, true, false,
    true, true, false, true, false, false, true, true, true, false, true, true, true, true,
    false, false, true, true, false, true, true, true, true, false, false, false, true, false,
    true, true, false, true, true, true, true, true, false, true, false, false, false, true,
    true, true, false, true, true, true, true, false, false, true, false, true, true, false,
    true, true, true, true, false, true, false, true, false, false, true, true, true, false,
    false, false, true, true, true, true, false, false, true, true, true, true, true, false,
    true, false, true, true, true, true, false, false, false, true, false, true, true, true,
    false, true, true, false, true, true, false, true, false, true, true, true, true, false,
    false, false, true, true, false, false, true, true, true, true, true, true, true, false,
    true, true, false, false, true, false, false, true, false, true, true, false, true, false,
    true, true, true, true, true, true, false, false, true, false, true, false, true, true,
    true, true, true, false, true, false, false, true, true, true, true, false, true, false,
    true, true, false, true, false, true, true, false, false, true, true, true, false, true,
    false, true, true, false, false, true, true, true, false, true, true, true, true, false,
    true, true, false, false, true, false, true, false, true, true, true, false, false, true,
    true, false, false, true, true, true, false, false, true, true, true, true, true, true,
    false, false, true, true, true, false, true, false, true, true, false, false, true, false,
    true, false, true, true, true, false, false, true, false, true, true, true, false, true,
    false, true, true, true, false, true, true, true, false, false, true, true, true, false,
    true, true, false, false, true, true, true, false, true, true, true, true, false, true,
    false, true, true, false, false, false, true, true, true, true, false, true, false, true,
    true, true, true, false, false, true, true, true, false, true, false, false, true, true,
    true, true, false, true, false, true, false, true, true, true, true, false, true, false,
    true, true, false, true, true, false, false, false, true, false, true, true, true, false,
    true, true, true, false, false, true, true, true, false, true, true, false, true, true,
    false, true, false, true, true, true, false, true, false, false, true, true, true, true,
    false, false, false, true, true, true, true, true, false, true, true, false, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, true, false, false, false, true,
    false, true, true, false, true, true, true, true, true, false, false, true, true, false,
    true, true, true, false, false, false, true, true, true, true, false, false, true, false,
    true, true, false, true, true, false, true, true, true, true, true, false, false, true,
    true, false, true, false, false, true, true, true, true, false, true, true, true, false,
    true, false, true, true, false, true, true, false, true, true, false, true, false, false,
    true, true, true, true, false, true, true, false, false, false, true, true, true, false,
    true, true, false, true, false, true, false, true, true, true, true, false, true, false,
    false, true, true, true, true, false, true, true, true, false, false, true, true, false,
    true, false, true, false, true, false, true, true, true, true, true, false, false, true,
    false, true, true, true, true, false, true, false, true, false, true, true, false, true,
    true, true, false, true, true, false, false, true, true, false, true, true, false, true,
    true, true, false, false, true, false, true, true, true, true, false, true, false, true,
    false, true, false, true, true, true, false, true, false, true, true, true, false, true,
    false, true, true, false, false, true, true, true, false, true, false, false, true, true,
    false, true, true, true, true, false, true, false, false, true, true, false, true, true,
    true, true, false, true, false, false, true, true, false, true, true, true, true, false,
    true, false, false, true, true, false, true, true, true, true, false, true, false, true,
    true, false, false, true, true, false, true, true, true, true, false, true, false, false,
    true, true, true, false, true, true, false, true, true, false, false, false, true, false,
    true, true, true, false, false, true, false, true, true, true, true, true, false, true,
    true, true, false, false, true, false, true, true, true, false, false, true, true, true,
    true, false, true, false, true, false, true, true, true, false, false, true, true, true,
    true, false, false, true, true, true, true, false, false, true, true, true, true, false,
    true, false, true, true, false, true, true, true, false, true, false, true, true, false,
    true, false, true, false, false, false, true, true, true, true, true, true, false, true,
    true, true, false, true, false, false, false, true, false, true, true, true, true, false,
    true, true, true, true, false, true, false, true, true, false, false, false, true, false,
    false, true, true, false, false]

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

theorem wordB128_len : wordB128.length = 999 := by decide +kernel

theorem wordBp128_len : wordBp128.length = 999 := by decide +kernel

theorem wordB128_oddcount : wordOdds 999 wordB128 = 631 := by decide +kernel

theorem wordBp128_oddcount : wordOdds 999 wordBp128 = 631 := by decide +kernel

theorem wordB128_heights :
    ∀ j < 1000, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordB128 := by decide +kernel

theorem wordBp128_heights :
    ∀ j < 1000, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordBp128 := by decide +kernel

theorem orbitWord_a128 : orbitWord a128 999 = wordB128 := by decide +kernel

theorem orbitWord_a128_add : orbitWord (a128 + 128) 999 = wordBp128 := by decide +kernel

theorem cB128_eq : wordC wordB128 = wordC wordBp128 + 128 * 3 ^ 631 := by decide +kernel

theorem affine_a128 :
    3 ^ 631 * a128 + wordC wordB128 = 3079002011101503807158741341951253192306305111921638495939933292945010801947007236674944573456240377724374582851742881593960308535815333064659382882506521763202318302953821088939236748493898369277046627118564652203369428743162382476478549347986566190080040240342779546773130438673122057943672165308772 * 2 ^ 999 := by decide +kernel

theorem affine_a128_add :
    3 ^ 631 * (a128 + 128) + wordC wordBp128 = 3079002011101503807158741341951253192306305111921638495939933292945010801947007236674944573456240377724374582851742881593960308535815333064659382882506521763202318302953821088939236748493898369277046627118564652203369428743162382476478549347986566190080040240342779546773130438673122057943672165308772 * 2 ^ 999 := by decide +kernel

theorem merge128 :
    shortcutStep^[999] a128 = 3079002011101503807158741341951253192306305111921638495939933292945010801947007236674944573456240377724374582851742881593960308535815333064659382882506521763202318302953821088939236748493898369277046627118564652203369428743162382476478549347986566190080040240342779546773130438673122057943672165308772 ∧
      shortcutStep^[999] (a128 + 128) = 3079002011101503807158741341951253192306305111921638495939933292945010801947007236674944573456240377724374582851742881593960308535815333064659382882506521763202318302953821088939236748493898369277046627118564652203369428743162382476478549347986566190080040240342779546773130438673122057943672165308772 ∧
      odd 999 a128 = 631 ∧ odd 999 (a128 + 128) = 631 := by
  decide +kernel

theorem a128_mem : a128 ∈ A 999 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a128_add_mem : a128 + 128 ∈ A 999 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J128_ge {H : ℕ} (hH : 999 ≤ H) : W (H - 999) ≤ J H 128 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge128
  exact J_ge_W hH a128_mem a128_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness128
