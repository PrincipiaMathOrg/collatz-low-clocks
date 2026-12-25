import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Signed shortcut numerator: staged arithmetic core.
   Part lean-b09c8373c6e2.  Full injectivity at fixed odd
   count via binary valuation recovery remains the open
   remainder; this file lands the d/e recursion identity
   e = d + 3^count that the recovery argument uses. -/

namespace SignedShortcutNumeratorCore

/-- Signed numerator recursion: appending false keeps d;
    appending true at length j sends d to 3d + 2^j. -/
def dAux : Nat → Int → List Bool → Int
  | _, d, [] => d
  | j, d, false :: w => dAux (j + 1) d w
  | j, d, true :: w => dAux (j + 1) (3 * d + 2 ^ j) w

/-- Shifted numerator e = d + 3^count recursion:
    false keeps e; true sends e to 3e + 2^j. -/
def eAux : Nat → Int → List Bool → Int
  | _, e, [] => e
  | j, e, false :: w => eAux (j + 1) e w
  | j, e, true :: w => eAux (j + 1) (3 * e + 2 ^ j) w

/-- True count of a word. -/
def count : List Bool → Nat
  | [] => 0
  | false :: w => count w
  | true :: w => count w + 1

/-- The shift identity, generalized over starting values:
    if e = d + 3^c at entry then e = d + 3^(c + count w)
    at exit. -/
theorem e_eq_d_add (j : Nat) (d e : Int) (c : Nat) (w : List Bool)
    (h : e = d + 3 ^ c) :
    eAux j e w = dAux j d w + 3 ^ (c + count w) := by
  induction w generalizing j d e c with
  | nil => simpa [dAux, eAux, count] using h
  | cons b w ih =>
    cases b with
    | false =>
      simpa [dAux, eAux, count] using ih (j + 1) d e c h
    | true =>
      have h' : 3 * e + 2 ^ j = (3 * d + 2 ^ j) + 3 ^ (c + 1) := by
        rw [h]; ring
      have := ih (j + 1) (3 * d + 2 ^ j) (3 * e + 2 ^ j) (c + 1) h'
      have hexp : c + 1 + count w = c + (count w + 1) := by omega
      simpa [dAux, eAux, count, hexp] using this

/-- Base case: eAux from 0 equals dAux from -1 plus
    3^(true count). -/
theorem e_eq (w : List Bool) :
    eAux 0 0 w = dAux 0 (-1) w + 3 ^ count w := by
  have := e_eq_d_add 0 (-1) 0 0 w (by norm_num)
  simpa using this

/-- eAux stays nonnegative from a nonnegative start. -/
theorem e_nonneg (j : Nat) (e : Int) (w : List Bool) (he : 0 ≤ e) :
    0 ≤ eAux j e w := by
  induction w generalizing j e with
  | nil => simpa [eAux] using he
  | cons b w ih =>
    cases b with
    | false => exact ih (j + 1) e he
    | true =>
      apply ih
      have : (0 : Int) ≤ 2 ^ j := by positivity
      omega

/-- Examples: first-true position is visible in e:
    e([true]) = 1, e([false,true]) = 2, e([false,false,true]) = 4. -/
theorem examples :
    eAux 0 0 [true] = 1 ∧ eAux 0 0 [false, true] = 2 ∧
    eAux 0 0 [false, false, true] = 4 ∧ eAux 0 0 [true, true] = 5 := by
  decide

end SignedShortcutNumeratorCore
