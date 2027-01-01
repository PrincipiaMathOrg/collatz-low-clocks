import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Negative-window slope lemma, abstract form (lean-385ff4ce839d).
   Classification n-0b16f3c3b0; source note n-51c9732efe
   (tcejvan19, bounded-gaps race).

   Plain significance: in the bounded-gaps mechanism, a negative
   window forces the drop slope `theta` to be at least
   `1 / (L + 2^(v2 m))`, so at Mersenne lengths `L = 2^a - 1`
   (with `m` odd) the slope constant is exactly `1 / 2^a`; in
   particular `S(7, D) = 1/8` for `D >= 3`.  The source note does
   not pin landed definitions of `sigma`, `theta`, or `S`, so, as
   the part goal permits, this file formalizes the abstract
   deduction with explicit hypotheses: the negative-window bound
   `1/|n| <= sigma j n` for `n < 0`, a window witness
   `|n| <= L + 2^(v2 m)` with `sigma j n <= theta`, and the
   matching upper bound `S (2^a - 1) D <= 1 / 2^a` for `D >= a`.
   Instantiating these at landed definitions remains separate.
   No callback is discharged. -/
namespace NegativeWindowSlope

/-- 2-adic valuation, elementary recursion (`v2 0 = 0` by
    convention, as only odd/even behaviour is used here). -/
def v2 : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then v2 ((n + 1) / 2) + 1 else 0
termination_by n => n
decreasing_by
  have h : (n + 1) / 2 < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by decide)
  exact h

/-- Odd numbers have valuation zero. -/
theorem v2_of_odd {m : Nat} (hm : m % 2 = 1) : v2 m = 0 := by
  match m with
  | 0 => simp at hm
  | n + 1 =>
    rw [v2]
    simp [show ¬ (n + 1) % 2 = 0 by omega]

/-- Reciprocal antitonicity on positive rationals, in the form
    used below: `0 < x <= y` gives `1 / y <= 1 / x`. -/
theorem one_div_le_one_div {x y : Rat} (hx : 0 < x) (hxy : x ≤ y) :
    1 / y ≤ 1 / x := by
  rw [div_le_div_iff₀ (lt_of_lt_of_le hx hxy) hx]
  simp only [one_mul]
  exact hxy

/-- Theta lower bound from the negative-window lemma.  If some
    window index `j` and negative `n` satisfy
    `|n| <= L + 2^(v2 m)`, the negative-window bound
    `1/|n| <= sigma j n` holds, and `sigma j n <= theta`, then
    `1 / (L + 2^(v2 m)) <= theta`.  The parameters `D` (depth)
    and `s` (shift) of the source statement are universally
    quantified in `theta`, so the bound holds for all `D`. -/
theorem theta_ge {sigma : Nat → Int → Rat}
    {theta : Nat → Nat → Nat → Nat → Rat}
    {L D m s j : Nat} {n : Int}
    (hn : n < 0)
    (hwindow : (n.natAbs : Rat) ≤ L + 2 ^ (v2 m))
    (hsigma : 1 / (n.natAbs : Rat) ≤ sigma j n)
    (hle : sigma j n ≤ theta L D m s) :
    1 / ((L : Rat) + 2 ^ (v2 m)) ≤ theta L D m s := by
  have hpos : (0 : Rat) < n.natAbs := by
    have : 0 < n.natAbs := Int.natAbs_pos.mpr (ne_of_lt hn)
    exact_mod_cast this
  exact le_trans (one_div_le_one_div hpos hwindow)
    (le_trans hsigma hle)

/-- Mersenne-length slope constant.  At `L = 2^a - 1` with `m`
    odd (so `v2 m = 0` and `L + 2^(v2 m) = 2^a`), the theta lower
    bound gives `1 / 2^a <= S (2^a - 1) D` whenever
    `theta (2^a - 1) D m s <= S (2^a - 1) D`; combined with the
    explicit upper bound `S (2^a - 1) D <= 1 / 2^a` for `D >= a`,
    the constant is exactly `1 / 2^a`. -/
theorem S_mersenne_eq {sigma : Nat → Int → Rat}
    {theta : Nat → Nat → Nat → Nat → Rat} {S : Nat → Nat → Rat}
    {a D m s j : Nat} {n : Int} (_ha : 0 < a) (_hD : a ≤ D)
    (hm : m % 2 = 1) (hn : n < 0)
    (hwindow : (n.natAbs : Rat) ≤ ((2 ^ a - 1 : Nat) : Rat) + 2 ^ (v2 m))
    (hsigma : 1 / (n.natAbs : Rat) ≤ sigma j n)
    (hle : sigma j n ≤ theta (2 ^ a - 1) D m s)
    (hS_theta : theta (2 ^ a - 1) D m s ≤ S (2 ^ a - 1) D)
    (hS_upper : S (2 ^ a - 1) D ≤ 1 / (2 : Rat) ^ a) :
    S (2 ^ a - 1) D = 1 / (2 : Rat) ^ a := by
  have hlower := theta_ge (L := 2 ^ a - 1) hn hwindow hsigma hle
  rw [v2_of_odd hm] at hlower
  have hdenom : ((2 ^ a - 1 : Nat) : Rat) + 2 ^ (0 : Nat)
      = (2 : Rat) ^ a := by
    have h1 : (1 : Nat) ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
    have hcast : ((2 ^ a - 1 : Nat) : Rat) = (2 : Rat) ^ a - 1 := by
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [hcast]
    norm_num
  rw [hdenom] at hlower
  exact le_antisymm hS_upper (le_trans hlower hS_theta)

/-- The `a = 3` case: `S(7, D) = 1/8` for all `D >= 3`, under
    the same explicit hypotheses. -/
theorem S_seven_eq {sigma : Nat → Int → Rat}
    {theta : Nat → Nat → Nat → Nat → Rat} {S : Nat → Nat → Rat}
    {D m s j : Nat} {n : Int} (hD : 3 ≤ D)
    (hm : m % 2 = 1) (hn : n < 0)
    (hwindow : (n.natAbs : Rat) ≤ ((2 ^ 3 - 1 : Nat) : Rat) + 2 ^ (v2 m))
    (hsigma : 1 / (n.natAbs : Rat) ≤ sigma j n)
    (hle : sigma j n ≤ theta (2 ^ 3 - 1) D m s)
    (hS_theta : theta (2 ^ 3 - 1) D m s ≤ S (2 ^ 3 - 1) D)
    (hS_upper : S (2 ^ 3 - 1) D ≤ 1 / (2 : Rat) ^ 3) :
    S 7 D = 1 / 8 := by
  have h := S_mersenne_eq (a := 3) (by decide) hD hm hn hwindow
    hsigma hle hS_theta hS_upper
  norm_num at h ⊢
  exact h

end NegativeWindowSlope

#print axioms NegativeWindowSlope.v2_of_odd
#print axioms NegativeWindowSlope.theta_ge
#print axioms NegativeWindowSlope.S_mersenne_eq
#print axioms NegativeWindowSlope.S_seven_eq
