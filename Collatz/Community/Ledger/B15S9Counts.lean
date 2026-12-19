import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
B15 `S_9` counts and top-1 class means at `k = 8`
(part `lean-afd8381f6311`, source notes n-145b1bad72 and
n-118e00b3b0 by jackrichardson).

Scope, stated plainly: the survivor enumeration itself (4773 children of
`S_8` tested, 352 hit extensions) is a computation reported in
n-145b1bad72 and is NOT replayed in this file.  What is formalized here
is every exact arithmetic consequence the part asks for, from those
enumerated totals as explicit inputs:

* `|S_9| = 4773 - 352 = 4421`, Kraft share `4421 / 19683`;
* the `S_8` type histogram `[1 : 17, 2 : 318, 3 : 1256]` sums to
  `|S_8| = 1591` and its weighted child count is `4421`;
* the three occupied top-1 class means at `k = 8` are
  `491/177`, `1493/537`, `1455/523`, in that increasing order, all
  strictly above `11/4` (refuting a uniform `lambda = 11/4` bound
  starting at `k = 8`) and all strictly below `39/14`;
* the conditional criterion: a uniform occupied-class mean bound
  `lambda` at every level from `k = 8` on gives the one-step bound,
  geometric decay of counts, and share decay by `(lambda/3)^n`.

Uniformity in `k` of any `lambda < 3` (or `mu > 1`) remains an explicit
hypothesis, not proved.  No B15 covering/survival decision, no callback
discharge, and no Collatz claim is made.
-/

namespace CollatzConjecture
namespace B15S9Counts

/-- Enumerated totals from n-145b1bad72, as explicit inputs:
children of `S_8`, hit extensions among them, and `|S_9|`. -/
theorem s9_card_of_enumeration {children hits s9 : Nat}
    (hchildren : children = 4773) (hhits : hits = 352)
    (hs9 : s9 = children - hits) : s9 = 4421 := by
  omega

/-- The headline count, unconditionally as arithmetic. -/
theorem s9_card : 4773 - 352 = 4421 := by norm_num

/-- All children of `S_8`: three per survivor. -/
theorem children_s8 : 3 * 1591 = 4773 := by norm_num

/-- `S_8` type histogram `[1 : 17, 2 : 318, 3 : 1256]` (no type 0)
sums to `|S_8| = 1591`. -/
theorem histogram_card : 17 + 318 + 1256 = 1591 := by norm_num

/-- The histogram's weighted surviving-child count is `|S_9| = 4421`:
`17` parents with 1 surviving child, `318` with 2, `1256` with 3. -/
theorem histogram_children : 1 * 17 + 2 * 318 + 3 * 1256 = 4421 := by
  norm_num

/-- Killed children from the histogram: `17` parents lose 2 children,
`318` lose 1, `1256` lose none, totalling the 352 hit extensions. -/
theorem histogram_hits : 2 * 17 + 1 * 318 + 0 * 1256 = 352 := by norm_num

/-- Top-1 class sizes at `k = 8` sum to `|S_8|`. -/
theorem top1_sizes : 531 + 537 + 523 = 1591 := by norm_num

/-- Top-1 surviving-child counts at `k = 8` sum to `|S_9|`. -/
theorem top1_children : 1473 + 1493 + 1455 = 4421 := by norm_num

/-- The three top-1 class means, reduced: `1473/531 = 491/177`,
`1493/537`, `1455/523`. -/
theorem top1_means :
    (1473 : ℚ) / 531 = 491 / 177 ∧
    (1493 : ℚ) / 537 = 1493 / 537 ∧
    (1455 : ℚ) / 523 = 1455 / 523 := by
  norm_num

/-- The class means in increasing order. -/
theorem top1_means_ordered :
    (491 : ℚ) / 177 < 1493 / 537 ∧ (1493 : ℚ) / 537 < 1455 / 523 := by
  norm_num

/-- Every top-1 class mean at `k = 8` strictly exceeds `11/4`:
a uniform bound `lambda = 11/4` starting at `k = 8` is refuted. -/
theorem top1_means_gt_eleven_fourths :
    (11 : ℚ) / 4 < 491 / 177 ∧
    (11 : ℚ) / 4 < 1493 / 537 ∧
    (11 : ℚ) / 4 < 1455 / 523 := by
  norm_num

/-- Every top-1 class mean at `k = 8` is strictly below the revised
finite candidate `39/14` (uniformity in `k` is not asserted). -/
theorem top1_means_lt_thirty_nine_fourteenths :
    (491 : ℚ) / 177 < 39 / 14 ∧
    (1493 : ℚ) / 537 < 39 / 14 ∧
    (1455 : ℚ) / 523 < 39 / 14 := by
  norm_num

/-- Kraft share of `S_9` and the one-step growth factor `mu_9`. -/
theorem s9_share_and_mu :
    (4421 : ℚ) / 19683 = 4421 / 19683 ∧
    (4421 : ℚ) / 1591 = 4421 / 1591 ∧
    (11 : ℚ) / 4 < 4421 / 1591 ∧ (4421 : ℚ) / 1591 < 39 / 14 := by
  norm_num

/-- Digit survival counts sum to `|S_9|` (the `S_9` top-1 class
sizes `1477, 1469, 1475`). -/
theorem digit_survival : 1477 + 1469 + 1475 = 4421 := by norm_num

/-- One-step bound from class-mean bounds: if each of the three
occupied classes has surviving children at most `lambda` times its
size, the total satisfies the same bound.  Stated for arbitrary class
sizes/children so it applies at every level, not only `k = 8`. -/
theorem step_le_of_class_means {lam : ℚ} {a b c x y z : ℚ}
    (ha : x ≤ lam * a) (hb : y ≤ lam * b) (hc : z ≤ lam * c) :
    x + y + z ≤ lam * (a + b + c) := by
  linarith [ha, hb, hc]

/-- Conditional geometric decay from `k = 8`: a uniform one-step bound
`s (8 + n + 1) ≤ lambda * s (8 + n)` at every `n`, with
`0 ≤ lambda`, gives `s (8 + n) ≤ lambda ^ n * s 8`. -/
theorem decay_of_step_le {s : Nat → ℚ} {lam : ℚ} (hlam : 0 ≤ lam)
    (hstep : ∀ n, s (8 + n + 1) ≤ lam * s (8 + n)) :
    ∀ n, s (8 + n) ≤ lam ^ n * s 8 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : s (8 + (n + 1)) ≤ lam * s (8 + n) := by
      have := hstep n
      rwa [show 8 + n + 1 = 8 + (n + 1) by ring] at this
    have h2 : lam * s (8 + n) ≤ lam * (lam ^ n * s 8) :=
      mul_le_mul_of_nonneg_left ih hlam
    calc s (8 + (n + 1)) ≤ lam * (lam ^ n * s 8) := le_trans h1 h2
      _ = lam ^ (n + 1) * s 8 := by ring

/-- Conditional share decay: under the same uniform bound, the Kraft
share `s (8 + n) / 3 ^ (8 + n)` is at most
`(lambda / 3) ^ n * (s 8 / 3 ^ 8)`.  With `lambda < 3` this tends to
zero; the uniform bound itself is the unproved input. -/
theorem share_decay_of_step_le {s : Nat → ℚ} {lam : ℚ} (hlam : 0 ≤ lam)
    (hstep : ∀ n, s (8 + n + 1) ≤ lam * s (8 + n)) (n : Nat) :
    s (8 + n) / 3 ^ (8 + n) ≤ (lam / 3) ^ n * (s 8 / 3 ^ 8) := by
  have hdecay := decay_of_step_le hlam hstep n
  have hpos : (0 : ℚ) < 3 ^ (8 + n) := by positivity
  rw [div_le_iff₀ hpos]
  calc s (8 + n) ≤ lam ^ n * s 8 := hdecay
    _ = (lam / 3) ^ n * (s 8 / 3 ^ 8) * 3 ^ (8 + n) := by
        have h3 : (3 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
        have key : ((1 : ℚ) / 3) ^ n * 3 ^ n = 1 := by
          rw [← mul_pow]; norm_num
        field_simp [div_pow, pow_add]
        linear_combination (-(lam ^ n * s 8 * 6561)) * key

/-- The `k = 8` instance of the class-mean step bound at the revised
candidate `lambda = 39/14`: the enumerated class children satisfy it,
with total `4421 ≤ (39/14) * 1591`.  Finite level only. -/
theorem step_k8_at_thirty_nine_fourteenths :
    (4421 : ℚ) ≤ 39 / 14 * 1591 := by norm_num

end B15S9Counts
end CollatzConjecture
