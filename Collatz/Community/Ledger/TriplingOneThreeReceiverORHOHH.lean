import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeDepthSixTree

/-! # Row (3;1,3), u side: the receiver `ORHOHH` on `u = 59 mod 864`

Source of the computation: @mali's note n-7f4029fbfc (computed only).  This file is the kernel
check of it.

For every natural `t`, with `u = 59 + 864*t` the parent and `c = 10 + 144*t` the receiver:

* `receiver_mod_nine`  : `c % 9 = 1`;
* `parent_step`        : `shortcutStep u = 89 + 1296*t = 9*c - 1`;
* `receiver_orbit`     : `shortcutStep^[4] c = 2 + 27*t`;
* `receiver_below`     : `c < 2*u`           (the receiver sits under the original wallet `2u`);
* `exit_interval`      : `38*(2 + 27*t) < 2*u`  (the exit sits inside the 38-interval of `2u`).

`comparison` is the consequence: for every `P` invariant under `shortcutStep`, the single
comparison `P c ↔ P (9*c - 1)` gives `P u ↔ P (2 + 27*t)`.

The same leaf in certificate form, at the 29-class `TriplingClockThreeDepthSixTree.banned` list
and the original strict budget `F = den = 38`:
`gate_fiftyNine`, `gate_nineTwentyThree`, `gate_seventeenEightySeven` accept the one-word cover
`.word (digits "ORHOHH")` at the forms `(59, 23328)`, `(923, 23328)` and `(1787, 23328)`.
The stride `23328 = 27 * 864` is forced: the coarse receiver form `(10, 144)` meets the two
ternary classes `(4782969, 1)` and `(4782969, 4782952)` of `banned`, so no gate is permitted at
it, while the refined form `(10, 3888)` avoids all 29 classes.  See `receiver_form_meets` and
`refined_receiver_form_avoids`.
-/

namespace CollatzConjecture.TriplingOneThreeReceiverORHOHH

open Function
open TriplingLowClockTree (NCover)

/-! ### The five affine items -/

private theorem evenStep (n k : ℕ) (h : n = 2*k) : shortcutStep n = k := by
  rw [shortcutStep, if_pos (h ▸ even_two_mul k)]
  omega

private theorem oddStep (n k : ℕ) (h : n = 2*k+1) : shortcutStep n = 3*k+2 := by
  rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]
  omega

/-- (1) The receiver is an admitted base. -/
theorem receiver_mod_nine (t : ℕ) : (10 + 144*t) % 9 = 1 := by omega

/-- (2) One shortcut step from the parent lands on `9*c - 1`. -/
theorem parent_step (t : ℕ) : shortcutStep (59 + 864*t) = 89 + 1296*t :=
  (oddStep _ (29 + 432*t) (by ring)).trans (by ring)

/-- (2') `9*c - 1` is the same number. -/
theorem receiver_nine (t : ℕ) : 9*(10 + 144*t) - 1 = 89 + 1296*t := by omega

/-- (3) Four shortcut steps from the receiver reach the exit. -/
theorem receiver_orbit (t : ℕ) : shortcutStep^[4] (10 + 144*t) = 2 + 27*t := by
  rw [iterate_succ_apply, evenStep (10 + 144*t) (5 + 72*t) (by ring),
      iterate_succ_apply, oddStep (5 + 72*t) (2 + 36*t) (by ring),
      show 3*(2 + 36*t) + 2 = 8 + 108*t by ring,
      iterate_succ_apply, evenStep (8 + 108*t) (4 + 54*t) (by ring),
      iterate_succ_apply, evenStep (4 + 54*t) (2 + 27*t) (by ring),
      iterate_zero_apply]

/-- (4) The receiver is under the original wallet `2u`. -/
theorem receiver_below (t : ℕ) : 10 + 144*t < 2*(59 + 864*t) := by omega

/-- (5) The exit is inside the 38-interval of the original wallet `2u`. -/
theorem exit_interval (t : ℕ) : 38*(2 + 27*t) < 2*(59 + 864*t) := by omega

/-! ### The comparison the leaf pays -/

private theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply]; exact (hp n).trans (ih _)

/-- The leaf: one comparison at the receiver `c = 10 + 144*t` transfers the parent
`u = 59 + 864*t` to the exit `2 + 27*t`, for every shortcut-invariant `P`. -/
theorem comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (h : P (10 + 144*t) ↔ P (9*(10 + 144*t) - 1)) :
    P (59 + 864*t) ↔ P (2 + 27*t) := by
  have hpar : P (59 + 864*t) ↔ P (89 + 1296*t) := by
    rw [← parent_step t]; exact hp _
  rw [receiver_nine t] at h
  rw [hpar, ← h, iter_iff hp 4 (10 + 144*t), receiver_orbit t]

/-- `ReachesOne` form of the leaf. -/
theorem comparison_reachesOne (t : ℕ)
    (h : ReachesOne (10 + 144*t) ↔ ReachesOne (9*(10 + 144*t) - 1)) :
    ReachesOne (59 + 864*t) ↔ ReachesOne (2 + 27*t) := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  exact comparison hp t h

/-! ### The same leaf as a `gSafe` certificate at the 29-class depth-six list -/

set_option maxRecDepth 20000

/-- The digit encoding of the word, `D=0 H=1 O=2 I=3 G=4 R=5`. -/
theorem word_digits : TriplingTowerForkRoute.digits "ORHOHH" = [2,5,1,2,1,1] := by decide

/-- Base `59 mod 23328`. -/
theorem gate_fiftyNine :
    TriplingChargedClassRank.gSafe TriplingClockThreeDepthSixTree.banned 38 38
      (NCover.word (TriplingTowerForkRoute.digits "ORHOHH")) 59 23328 = true := by
  decide +kernel

/-- Base `923 mod 23328`. -/
theorem gate_nineTwentyThree :
    TriplingChargedClassRank.gSafe TriplingClockThreeDepthSixTree.banned 38 38
      (NCover.word (TriplingTowerForkRoute.digits "ORHOHH")) 923 23328 = true := by
  decide +kernel

/-- Base `1787 mod 23328`. -/
theorem gate_seventeenEightySeven :
    TriplingChargedClassRank.gSafe TriplingClockThreeDepthSixTree.banned 38 38
      (NCover.word (TriplingTowerForkRoute.digits "ORHOHH")) 1787 23328 = true := by
  decide +kernel

/-! ### Which classes of `banned` the receiver form can meet

`permit` is false at the coarse form `(10, 144)`, and the two witnesses are exactly the two
ternary classes `(4782969, 1)` and `(4782969, 4782952)`: the form avoids every other class of
`banned`, and refining the stride to `3888 = 27 * 144` avoids all 29. -/

/-- The coarse receiver form is not permitted. -/
theorem receiver_form_not_permitted :
    TriplingChargedClassRank.permit TriplingClockThreeDepthSixTree.banned (10, 144) = false := by
  decide +kernel

/-- Exactly the two ternary classes are met: the form avoids every other class of `banned`. -/
theorem receiver_form_meets :
    (TriplingClockThreeDepthSixTree.banned.filter
        (fun c => !TriplingIntervalChargedExcept.avoids (10, 144) c.1 c.2))
      = [(4782969, 1), (4782969, 4782952)] := by
  decide +kernel

/-- Refining the stride by 27 avoids all 29 classes, which is what the gate needs. -/
theorem refined_receiver_form_avoids :
    TriplingChargedClassRank.permit TriplingClockThreeDepthSixTree.banned (10, 3888) = true := by
  decide +kernel

#print axioms receiver_mod_nine
#print axioms parent_step
#print axioms receiver_nine
#print axioms receiver_orbit
#print axioms receiver_below
#print axioms exit_interval
#print axioms comparison
#print axioms comparison_reachesOne
#print axioms word_digits
#print axioms gate_fiftyNine
#print axioms gate_nineTwentyThree
#print axioms gate_seventeenEightySeven
#print axioms receiver_form_not_permitted
#print axioms receiver_form_meets
#print axioms refined_receiver_form_avoids

end CollatzConjecture.TriplingOneThreeReceiverORHOHH
