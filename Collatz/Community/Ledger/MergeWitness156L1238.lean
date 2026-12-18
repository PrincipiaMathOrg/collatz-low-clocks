import Collatz.Community.Ledger.MergeExtension

/-!
# The `τ = 156` merging witness (length 1238) and `J_H(156) ≥ W_(H-1238)`

Formalizes findings note n-3d87e05529. With `T = shortcutStep` and
`A, W, J` as in `SurvivorModFour`, at
`a = 2516191914455738523774035193656918229941730225137558784924989406752185618743848777533722697450850456367815923308374438775107553347129135346151063409152753512052844611726065928745684529622950594827328838675090836830689893094521082307021696391230012981950820635116644013059534619728158499148372404310460266589655260305874387942956459494484531503752379223788413317301777964415` and `L = 1238`:

* `wordB156`, `wordBp156`: the shortcut words of `a` and `a + 156`
  (`true` = odd step), each of length 1238 with 782 odd steps, both surviving
  (`2^j < 3^(odds in first j)` for every `1 ≤ j ≤ 1238`), pinned to the orbits
  by `orbitWord_a156`/`orbitWord_a156_add`;
* `cB156_eq`: the affine constants satisfy `c_b = c_b' + 156 * 3^782`, with
  endpoints pinned by `affine_a156`/`affine_a156_add`;
* `merge156`: `T^1238 a = T^1238 (a + 156)` and `odd 1238 a = odd 1238 (a+156) = 782`;
* `a156_mem`, `a156_add_mem`: `a, a + 156 ∈ A 1238`;
* `J156_ge`: `W (H - 1238) ≤ J H 156` for every `H ≥ 1238`, from
  `MergeExtension.J_ge_W`.

Serves `noDivergentOrbit`/`noNontrivialCycle` via the `StepOnS` overlap
coefficient (this part). Following the MergeWitness8/MergeWitness8488 pattern.
-/

namespace CollatzConjecture.MergeWitness156L1238

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 156` merging pair (length 1238, `o = 782`). -/
def a156 : ℕ := 2516191914455738523774035193656918229941730225137558784924989406752185618743848777533722697450850456367815923308374438775107553347129135346151063409152753512052844611726065928745684529622950594827328838675090836830689893094521082307021696391230012981950820635116644013059534619728158499148372404310460266589655260305874387942956459494484531503752379223788413317301777964415

/-- Shortcut word of `a156` over 1238 steps (`true` = odd step). -/
def wordB156 : List Bool :=
    [true, true, true, true, true, true, true, false, false, false, true, false, true, false,
    true, true, false, true, false, true, true, true, true, false, false, true, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, true, false,
    true, true, true, false, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, true, true, false, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, true, false, false, true, false, true, true, false,
    true, true, false, true, true, true, false, false, true, true, false, true, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, false, true, true, false, true,
    true, false, true, false, true, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, false, true, true, true, false, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, true, false, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, true, false, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, false, true, true, false, true, true, true, false, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, false, true, true, true, false, true, false, true, false, true, true, false, true,
    true, true, true, false, false, true, false, true, true, false, true, true, false, true,
    false, true, true, false, true, true, true, false, true, true, false, false, true, true,
    false, true, true, true, false, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, true, true, false, false, false, true, true, true,
    false, true, false, true, false, true, true, false, true, true, true, false, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, true, false, false, true, false, true, true, false, true, true, false, true,
    true, false, true, false, true, true, true, false, true, true, false, false, true, true,
    false, true, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, false, false, true, true, true, false, true, false,
    true, false, true, true, false, true, true, true, false, false, true, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    false, true, true, false, true, true, false, true, true, false, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, false, true, false,
    true, true, true, false, true, true, false, true, false, true, false, true, true, true,
    false, true, false, true, true, false, true, true, false, true, true, false, true, true,
    false, false, true, true, false, true, true, true, false, false, true, true, true, false,
    true, false, true, true, false, true, false, true, true, true, false, true, true, false,
    false, true, true, false, true, true, true, false, false, true, true, true, false, true,
    true, false, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, false, true, true, true, false, true, true, false, true, false, true, false,
    true, true, true, false, false, true, true, false, true, true, false, true, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, true, true, false, false, true, true, true, false,
    false, true, true, false, true, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, false, true, true, true, false, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, true, true, false, false,
    true, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, false, true, true, false, true, true, true, false, false, true, true, false, true,
    true, false, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, true, true, false, false, true, false, true, true, false, true, true,
    false, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, true, true, false,
    true, true, false, true, true, false, true, true, false, false, true, true, false, true,
    true, false, true, true, true, false, false, true, true, true, false, true, false, true,
    false, true, true, false, true, true, true, false, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, true, false, true, false, true, false,
    true, true, false, true, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, true, false, true, false, true, true, true, false, true, false,
    true, false, true, true, false, true, true, true, false, false, true, true, false, true,
    true, false, true, true, false, true, false, true, true, true, true, false, false, true,
    false, true, true, true, false, true, false, true, false, true, true, false, true, true,
    false, true, true, false, true, true, false, true, false, true, true, false, true, false,
    true, true, true, false, true, false, true, true, false, true, false, true, true, false,
    true, true, false, true, false, true, true, true, false, true, true, false, true, false,
    true, false, true, true, false, true, true, true, false, false, true, true, false, true,
    true, false, true, true, true, false, false, true, true, true, false, true, false, true,
    false, true, true, false, true, true, true, false, false, true, true, false, true, true,
    false, true, true, false, true, false, true, true, true, true, false, false, true, false,
    true, true, false, true, true, false, true, true, false, true, true, false, true, false,
    true, true, false, true, false, true, true, true, true, false, true, false, true, false,
    true, true, false, true, true, false, true, false, true, false, true, true, false, true,
    true, true, false, false, true, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true, false, true, true, true, false, false, true, true,
    false, true, true, false, true, true, true, false, false, true, true, false, true, false,
    true, true, false, true, true, true, true, false, false, true, false, true, true, false,
    true, true, false, true, false, true, true, true, false, true, false, true, true, false,
    true, false, true, true, false, true, true, false, true, false, true, true, true, false,
    true, false, true, false, true, true, false, true, true, false, true, true, false, true,
    true, false, true, true, true, false, false, true, false, true, true, false, true, true,
    true, true, false, true, false, false, true, true, false, true, true, false, true, false,
    true, true, false, true, true, true, false, true, false, true, true, false, true, false,
    true, true, false, true, false, true, true, true, false, true, true, false, true, true,
    false, false, true, true, false, true, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, false, true, true, false, true, true, true, false,
    false, true, true, false, true, true]

/-- Shortcut word of `a156 + 156` over 1238 steps (`true` = odd step). -/
def wordBp156 : List Bool :=
    [true, true, false, true, true, true, true, true, false, false, true, true, true, true,
    false, true, true, true, true, false, true, true, true, true, true, true, false, true,
    false, false, true, true, true, true, true, false, true, true, false, false, true, false,
    true, true, false, true, true, false, true, true, true, false, true, true, false, false,
    true, true, false, true, true, true, false, false, false, true, true, true, true, true,
    false, true, false, false, true, true, false, false, true, true, true, true, true, false,
    false, true, true, false, true, true, true, false, true, true, false, false, true, false,
    true, false, true, true, true, false, true, true, false, true, true, false, true, false,
    false, true, false, true, true, true, true, false, true, false, true, false, true, true,
    true, true, false, true, false, true, true, true, false, true, false, false, true, true,
    true, true, false, true, false, true, false, true, true, true, false, true, false, true,
    true, true, true, false, false, true, false, true, false, true, false, false, true, false,
    true, true, true, true, true, true, true, true, false, true, false, true, false, false,
    false, true, false, true, true, true, true, true, false, true, true, true, false, true,
    false, false, true, true, false, false, true, true, false, true, true, true, true, true,
    false, false, true, true, true, false, true, true, false, false, true, false, true, true,
    false, false, true, true, false, true, true, true, false, true, true, true, false, true,
    false, true, false, false, true, true, true, true, true, true, true, false, true, false,
    false, true, false, true, false, true, false, true, true, true, true, false, true, true,
    true, false, false, false, true, true, true, true, true, false, false, false, true, true,
    false, true, true, true, true, false, true, false, true, false, true, true, false, false,
    true, true, true, true, false, true, true, true, true, false, false, false, true, false,
    true, true, false, true, true, false, true, true, true, false, true, true, false, true,
    false, true, true, true, false, true, false, false, false, true, false, true, true, true,
    false, true, true, true, true, false, true, true, false, true, false, true, true, true,
    true, false, true, false, false, true, false, true, true, true, false, true, true, true,
    false, true, false, true, true, false, false, true, true, true, false, true, false, false,
    true, true, true, false, true, false, true, true, false, false, true, false, true, true,
    false, true, true, false, true, true, true, true, true, true, false, true, false, false,
    true, false, true, false, true, false, false, true, true, true, true, false, true, true,
    true, true, true, false, true, true, true, true, false, false, false, true, false, true,
    true, false, true, true, false, true, true, false, true, false, true, true, false, false,
    true, true, false, false, true, true, true, true, true, false, true, false, true, true,
    true, false, true, true, false, true, false, true, true, false, false, false, true, true,
    false, true, true, false, true, true, true, false, true, false, true, true, true, false,
    false, true, true, false, true, false, true, true, true, true, false, false, true, true,
    true, true, false, true, false, true, true, false, true, true, false, false, true, true,
    true, false, true, true, true, false, true, false, true, true, false, true, true, false,
    true, true, false, true, false, true, true, false, true, true, false, false, false, true,
    true, true, false, true, true, true, false, true, true, true, true, false, true, false,
    true, false, false, true, true, false, true, false, true, true, true, false, true, true,
    false, true, false, true, true, true, true, false, false, true, true, true, false, false,
    true, true, false, false, true, true, true, true, false, true, false, true, true, true,
    false, true, false, true, true, false, false, false, true, true, true, false, true, true,
    true, false, true, false, false, true, true, true, true, true, false, true, false, false,
    true, true, false, false, true, false, true, true, true, true, false, true, true, false,
    true, true, true, true, false, true, false, true, true, false, false, false, false, true,
    true, false, true, true, true, true, true, true, true, false, false, true, true, true,
    false, true, false, true, true, false, false, true, false, true, false, true, true, true,
    false, false, true, false, true, true, true, false, true, false, true, true, true, false,
    true, true, true, false, false, true, true, true, false, true, true, false, true, true,
    false, true, false, false, true, false, true, true, true, false, true, true, true, false,
    true, true, false, true, true, false, false, true, true, true, false, false, true, true,
    false, true, false, true, true, true, false, true, true, true, false, false, true, true,
    true, false, true, true, false, true, true, false, true, false, true, true, true, false,
    true, true, false, false, true, true, true, false, false, false, true, true, true, true,
    true, false, true, true, false, true, false, true, false, true, true, false, true, true,
    false, false, true, false, true, true, false, true, true, true, true, true, false, true,
    false, true, true, false, true, false, false, true, false, true, true, false, true, false,
    true, false, true, true, true, false, true, false, true, true, true, true, false, true,
    true, true, false, false, true, true, true, false, false, true, false, true, true, false,
    true, false, true, false, true, true, true, false, true, false, true, true, true, true,
    false, true, true, true, false, false, true, false, true, false, true, true, false, true,
    true, false, true, false, true, false, false, true, true, true, true, true, true, true,
    false, true, false, true, true, true, false, false, false, false, true, true, true, false,
    true, true, false, true, true, true, true, true, false, false, true, true, false, false,
    true, false, true, true, true, true, false, true, true, true, false, true, false, true,
    true, false, false, false, true, true, true, true, false, false, true, true, true, true,
    true, false, true, true, false, false, false, true, true, false, true, true, false, true,
    true, true, true, true, false, true, false, false, true, true, true, false, false, true,
    false, true, false, true, true, true, true, false, true, false, true, false, true, true,
    true, true, false, false, false, true, true, false, true, true, true, true, false, true,
    false, false, true, true, true, false, true, true, false, true, true, true, true, false,
    true, false, true, false, false, true, true, true, true, true, false, true, true, false,
    false, true, true, false, true, true, false, true, true, false, false, true, false, true,
    true, true, true, false, true, true, false, false, true, false, true, true, true, true,
    false, true, true, false, false, true, false, true, true, true, true, false, true, true,
    false, false, true, false, true, true, true, true, false, true, true, false, false, false,
    true, true, true, true, true, false, true, false, false, true, true, true, false, true,
    true, false, true, true, false, true, true, false, false, false, true, true, false, true,
    true, false, true, true, true, false, true, true, true, false, false, false, true, false,
    true, false, true, true, true, true, true, false, true, false, true, true, false, true,
    true, true, false, true, false, true, true, false, true, true, true, false, true, true,
    false, true, false, true, false, true, true, false, true, true, true, false, true, false,
    true, true, false, true, true, false, true, false, true, true, false, true, true, false,
    false, false, true, true, true, false, true, true, true, true, true, false, true, false,
    true, false, true, false, true, false, true, false, true, true, true, true, false, true,
    true, false, true, true, true, false, true, true, false, true, false, true, false, true,
    false, true, false, false, false, false]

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

theorem wordB156_len : wordB156.length = 1238 := by decide +kernel

theorem wordBp156_len : wordBp156.length = 1238 := by decide +kernel

theorem wordB156_oddcount : wordOdds 1238 wordB156 = 782 := by decide +kernel

theorem wordBp156_oddcount : wordOdds 1238 wordBp156 = 782 := by decide +kernel

theorem wordB156_heights :
    ∀ j < 1239, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordB156 := by decide +kernel

theorem wordBp156_heights :
    ∀ j < 1239, j = 0 ∨ 2 ^ j < 3 ^ wordOdds j wordBp156 := by decide +kernel

theorem orbitWord_a156 : orbitWord a156 1238 = wordB156 := by decide +kernel

theorem orbitWord_a156_add : orbitWord (a156 + 156) 1238 = wordBp156 := by decide +kernel

theorem cB156_eq : wordC wordB156 = wordC wordBp156 + 156 * 3 ^ 782 := by decide +kernel

theorem affine_a156 :
    3 ^ 782 * a156 + wordC wordB156 = 6830151253401771089839537757733226019101693044422800568509248681745634784264439265861954389567272372360209372127995494169616921361062306838563115357365837087334443220039545096763121635713324294042701030715990972734204803834615724178182169905691585567499717024280837931858286081335406574118452942705273677676543436073038969156458618824218673861462759960605032976346496499143 * 2 ^ 1238 := by decide +kernel

theorem affine_a156_add :
    3 ^ 782 * (a156 + 156) + wordC wordBp156 = 6830151253401771089839537757733226019101693044422800568509248681745634784264439265861954389567272372360209372127995494169616921361062306838563115357365837087334443220039545096763121635713324294042701030715990972734204803834615724178182169905691585567499717024280837931858286081335406574118452942705273677676543436073038969156458618824218673861462759960605032976346496499143 * 2 ^ 1238 := by decide +kernel

theorem merge156 :
    shortcutStep^[1238] a156 = 6830151253401771089839537757733226019101693044422800568509248681745634784264439265861954389567272372360209372127995494169616921361062306838563115357365837087334443220039545096763121635713324294042701030715990972734204803834615724178182169905691585567499717024280837931858286081335406574118452942705273677676543436073038969156458618824218673861462759960605032976346496499143 ∧
      shortcutStep^[1238] (a156 + 156) = 6830151253401771089839537757733226019101693044422800568509248681745634784264439265861954389567272372360209372127995494169616921361062306838563115357365837087334443220039545096763121635713324294042701030715990972734204803834615724178182169905691585567499717024280837931858286081335406574118452942705273677676543436073038969156458618824218673861462759960605032976346496499143 ∧
      odd 1238 a156 = 782 ∧ odd 1238 (a156 + 156) = 782 := by
  decide +kernel

theorem a156_mem : a156 ∈ A 1238 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a156_add_mem : a156 + 156 ∈ A 1238 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J156_ge {H : ℕ} (hH : 1238 ≤ H) : W (H - 1238) ≤ J H 156 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge156
  exact J_ge_W hH a156_mem a156_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness156L1238
