import Collatz.Community.Ledger.MergeExtension

/-!
# The `τ = 136` merging witness (length 1069) and `J_H(136) ≥ W_(H-1069)`

Formalizes findings note n-98c65f716b. With `T = shortcutStep` and
`A, W, J` as in `SurvivorModFour`, at
`a = 2472499026092709368125456926080869615721929906842863493088218874899436835231378114651783581241911587852490304438074314291309081303738797777435854426721718925019232797947480041755715522788641910918349274372349159230197659541733917765436738503351735670915743421645008454397614538061239114254541254326477956120947857516124775` and `L = 1069`:

* `wordB136`, `wordBp136`: the shortcut words of `a` and `a + 136`
  (`true` = odd step), each of length 1069 with 675 odd steps, both surviving
  (`2^j < 3^(odds in first j)` for every `1 ≤ j ≤ 1069`), pinned to the orbits
  by `orbitWord_a136`/`orbitWord_a136_add`;
* `cB136_eq`: the affine constants satisfy `c_b = c_b' + 136 * 3^675`, with
  endpoints pinned by `affine_a136`/`affine_a136_add`;
* `merge136`: `T^1069 a = T^1069 (a + 136)` and `odd 1069 a = odd 1069 (a+136) = 675`;
* `a136_mem`, `a136_add_mem`: `a, a + 136 ∈ A 1069`;
* `J136_ge`: `W (H - 1069) ≤ J H 136` for every `H ≥ 1069`, from
  `MergeExtension.J_ge_W`.

Serves `noDivergentOrbit`/`noNontrivialCycle` via the `StepOnS` overlap
coefficient (this part). Following the MergeWitness8/MergeWitness8488 pattern.
-/

namespace CollatzConjecture.MergeWitness136

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 136` merging pair (length 1069, `o = 675`). -/
def a136 : ℕ := 2472499026092709368125456926080869615721929906842863493088218874899436835231378114651783581241911587852490304438074314291309081303738797777435854426721718925019232797947480041755715522788641910918349274372349159230197659541733917765436738503351735670915743421645008454397614538061239114254541254326477956120947857516124775

/-- Shortcut word of `a136` over 1069 steps (`true` = odd step). -/
def wordB136 : List Bool :=
    [true, true, true, false, true, true, true, true, false, false, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, false, true, false, true, true, false, true, false, true, true, true,
    false, true, false, true, false, true, true, false, true, true, true, false, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, true, false,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    true, false, true, false, true, true, true, false, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, true, false, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, true, true, false, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, true, true, false, false, true, false, true, true,
    false, true, true, false, true, true, false, true, false, true, true, true, false, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, true, false, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, true, false, false, true, true, true, true,
    false, false, true, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true, true, false, true, false, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, true, true, false, false, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, true, false, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, true, false, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, false, true, true, true, true, false, true, false, false, true, true, false,
    true, true, true, false, true, false, true, false, true, true, true, false, true, false,
    true, true, false, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    true, true, false, false, true, true, false, true, true, true, false, true, false, true,
    false, true, true, false, true, false, true, true, true, false, true, false, true, true,
    false, true, false, true, true, false, true, true, true, false, false, true, true, false,
    true, true, true, false, false, true, true, true, false, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, true, false, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, false, true, true, false, true, true,
    false, true, true, true, false, false, true, true, true, false, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, true,
    false, true, false, true, true, true, false, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, true, true, false, false, true, false, true, true, true, false,
    true, false, true, true, true, false, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, false, true, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, false, true, true, false, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, true, false, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, true, false, true, true, false, true, false, true,
    false, true, true, false, true, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, true, true, false, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, false, true, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, true, true, false, false, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    true, false, true, false, true, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, false, true, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, true, false, true, true,
    false, true, true, false, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, true, true, false, true, false,
    false, true, true, true, true, false, true, false, false, true, true, false, true, true,
    false, true, true, true, true, false, true, false, false, true, true, false, true, true,
    false, true, false, true, true, false, true, true, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, true, false, true, false, true,
    true, false, true, false, true, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true]

/-- Shortcut word of `a136 + 136` over 1069 steps (`true` = odd step). -/
def wordBp136 : List Bool :=
    [true, true, true, true, false, true, true, true, true, false, true, false, true, true,
    true, false, true, true, true, true, true, false, true, false, true, true, true, true,
    true, false, true, true, true, true, false, true, false, false, false, false, false, true,
    true, true, true, false, true, false, false, true, true, true, true, true, true, false,
    true, false, true, true, false, true, true, true, true, false, true, false, true, false,
    true, true, false, false, true, true, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, false, false, true, false, true,
    true, true, false, true, false, false, true, false, true, true, true, true, false, true,
    true, true, true, false, true, true, true, false, false, false, true, true, false, true,
    true, true, true, false, true, false, false, true, true, true, true, false, false, true,
    false, true, true, true, true, true, false, true, true, false, false, true, false, true,
    true, true, true, false, false, false, true, false, true, false, true, true, true, true,
    true, false, false, true, false, true, true, true, true, false, true, false, false, false,
    true, false, true, true, true, false, true, true, true, true, true, true, false, true,
    true, false, false, true, true, true, true, false, true, false, false, false, true, false,
    true, true, true, false, true, true, false, true, false, true, false, true, false, true,
    true, true, true, true, true, true, false, true, false, false, true, true, true, false,
    false, false, true, true, true, true, false, true, true, true, false, true, true, false,
    false, true, true, true, false, true, true, false, true, false, false, true, false, false,
    true, true, true, true, true, false, true, true, false, false, true, false, true, false,
    false, true, false, true, true, true, true, true, true, false, true, false, true, true,
    true, false, true, true, false, true, true, false, false, true, true, true, false, true,
    false, true, true, true, true, false, true, false, true, false, true, false, true, true,
    true, true, true, false, true, false, false, false, false, true, false, true, true, true,
    true, true, true, false, true, false, true, true, true, true, false, false, false, true,
    false, true, true, true, false, true, true, false, true, true, false, true, false, true,
    true, true, true, false, false, false, true, true, false, false, true, true, true, true,
    true, false, true, true, false, true, true, false, false, false, false, true, true, true,
    true, true, true, false, true, true, false, true, true, false, true, false, false, true,
    false, true, true, true, true, false, true, true, false, false, true, true, true, true,
    false, false, true, true, true, true, true, true, false, true, false, true, true, false,
    true, false, false, true, false, true, true, true, true, true, false, true, false, false,
    true, false, true, true, false, true, false, true, true, true, false, false, true, false,
    true, false, true, true, true, true, true, true, false, false, true, false, true, false,
    true, true, true, true, true, false, true, false, false, true, true, true, true, false,
    true, false, true, false, false, true, true, false, true, true, true, false, true, true,
    false, true, true, true, false, true, false, false, true, false, true, true, true, false,
    true, true, false, true, true, true, true, false, false, true, true, false, false, true,
    true, true, true, true, false, false, false, true, false, true, true, true, true, false,
    true, true, false, true, false, true, false, true, true, true, false, false, true, false,
    false, true, true, true, false, true, true, false, true, false, false, true, true, true,
    true, true, true, false, true, false, true, true, true, false, true, false, true, false,
    false, true, true, true, false, true, true, true, false, true, false, true, false, false,
    true, false, true, false, true, true, true, true, true, true, false, false, true, true,
    true, false, false, true, true, true, true, false, true, false, true, true, false, true,
    false, true, true, false, false, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, true, true, false, true, true, true, false, false, true,
    true, true, false, false, true, false, true, true, false, true, false, true, false, true,
    true, true, false, true, false, true, true, true, true, false, true, true, true, false,
    false, true, false, true, false, true, true, false, true, true, false, true, false, true,
    false, false, true, true, true, true, true, true, true, false, true, false, true, true,
    true, false, false, true, false, true, false, true, true, false, true, true, false, true,
    true, true, true, false, false, true, true, false, false, true, false, true, true, true,
    true, false, true, true, true, false, true, false, true, true, false, false, false, true,
    true, true, true, false, false, true, true, true, true, true, false, true, true, false,
    false, false, true, true, false, true, true, false, true, true, true, true, true, false,
    true, false, false, true, true, true, false, false, true, false, true, false, true, true,
    true, false, true, false, true, false, false, true, true, true, true, true, true, false,
    true, true, false, false, true, false, true, true, true, false, true, false, true, false,
    false, true, true, true, true, true, true, true, false, true, true, false, false, true,
    true, false, true, true, false, true, true, true, false, false, true, false, true, true,
    true, true, false, false, false, false, true, true, true, true, true, false, false, true,
    true, false, true, false, true, false, true, true, true, false, true, true, true, true,
    false, true, false, false, true, true, false, true, true, true, true, false, true, false,
    false, true, true, false, true, true, true, true, false, true, false, false, true, true,
    false, true, true, true, true, false, true, false, true, true, false, false, true, true,
    false, true, true, true, true, false, true, false, false, true, true, true, false, true,
    true, false, true, true, false, false, false, true, false, true, true, true, false, false,
    true, false, true, true, true, true, true, false, true, true, true, false, true, true,
    true, false, true, false, false, true, true, true, true, false, false, true, true, true,
    false, true, true, false, true, false, true, false, true, true, false, true, true, true,
    false, true, true, false, true, false, true, false, true, true, false, true, true, true,
    false, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, true, false, true, false, true, true, false, true, false, true, false, true,
    true, false, true, true, false, true, true, false, true, true, false, true, false, false,
    false, true, false, true, true, true, true, false, true, true, true, false, false, false,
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

theorem wordB136_len : wordB136.length = 1069 := by decide +kernel

theorem wordBp136_len : wordBp136.length = 1069 := by decide +kernel

theorem wordB136_oddcount : wordOdds 1069 wordB136 = 675 := by decide +kernel

theorem wordBp136_oddcount : wordOdds 1069 wordBp136 = 675 := by decide +kernel

theorem wordB136_heights :
    ∀ j < 1070, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordB136 := by decide +kernel

theorem wordBp136_heights :
    ∀ j < 1070, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordBp136 := by decide +kernel

theorem orbitWord_a136 : orbitWord a136 1069 = wordB136 := by decide +kernel

theorem orbitWord_a136_add : orbitWord (a136 + 136) 1069 = wordBp136 := by decide +kernel

theorem cB136_eq : wordC wordB136 = wordC wordBp136 + 136 * 3 ^ 675 := by decide +kernel

theorem affine_a136 :
    3 ^ 675 * a136 + wordC wordB136 = 4455718034963237877060125142500539098477781376861331721158907078627127598283506348915683187262365735949486375865124193888180538725622409969673864549680800930670884372100720869607696719992009708944535919255108374732398124814707589369737020420799810586569789132205665113160387586193921866283182817049201339675053180690442499 * 2 ^ 1069 := by decide +kernel

theorem affine_a136_add :
    3 ^ 675 * (a136 + 136) + wordC wordBp136 = 4455718034963237877060125142500539098477781376861331721158907078627127598283506348915683187262365735949486375865124193888180538725622409969673864549680800930670884372100720869607696719992009708944535919255108374732398124814707589369737020420799810586569789132205665113160387586193921866283182817049201339675053180690442499 * 2 ^ 1069 := by decide +kernel

theorem merge136 :
    shortcutStep^[1069] a136 = 4455718034963237877060125142500539098477781376861331721158907078627127598283506348915683187262365735949486375865124193888180538725622409969673864549680800930670884372100720869607696719992009708944535919255108374732398124814707589369737020420799810586569789132205665113160387586193921866283182817049201339675053180690442499 ∧
      shortcutStep^[1069] (a136 + 136) = 4455718034963237877060125142500539098477781376861331721158907078627127598283506348915683187262365735949486375865124193888180538725622409969673864549680800930670884372100720869607696719992009708944535919255108374732398124814707589369737020420799810586569789132205665113160387586193921866283182817049201339675053180690442499 ∧
      odd 1069 a136 = 675 ∧ odd 1069 (a136 + 136) = 675 := by
  decide +kernel

theorem a136_mem : a136 ∈ A 1069 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a136_add_mem : a136 + 136 ∈ A 1069 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J136_ge {H : ℕ} (hH : 1069 ≤ H) : W (H - 1069) ≤ J H 136 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge136
  exact J_ge_W hH a136_mem a136_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness136
