import Collatz.Community.Ledger.TriplingIntervalChargedExcept

/-! # The four recorded 36-receiver purchase failures under the clock-six 6B charge

Findings n-f7373d1279 lists four priced gate occurrences of `TriplingInitialIntervalThirtySix`
whose recorded purchase stops working once the proposed amendment charges the class
`1702 mod 2304` by the factor six. This file certifies the four rows exactly.

For each row the published letter word is replayed with the `move`/`walk` checker of
`TriplingIntervalChargedExcept` (`D=0, H=1, O=2, I=3, G=4, R=5`), with the trivial
affordability oracle `fun _ => true`, so what is certified is the affine geometry of the
word and not its price:

* `rootPrefixGates` the root word `ODGOHHIDIIDIDIIIIDDIID` carries `(54097647, 60466176)` to
  `(607912102, 679477248)` and `(23864559, 60466176)` to `(268173478, 679477248)`. These are the
  arguments of the `G` that follows, since `move … 4` prices the form it is applied to.
* `directWordGate` the 23-direct word `OOOOHODDIIIIODDDDDDIR` carries `(151279, 559872)` to
  `(3227302, 11943936)`, the argument of the reverse purchase, since `move … 5` prices its result.
* `wideWordGate` the wide word `ODDDDDDIR` starts at `3n+2` and carries
  `(3*20971519+2, 3*573308928)` to `(447392422, 12230590464)`.
* `rootPrefixEarlierGateUncharged` the only other priced occurrence inside these prefixes, the
  third letter of the root word, sits at `1486 mod 2304` for every cofactor, so the charge meets
  each listed prefix exactly once, at its last gate.

For the four (receiver input, charged gate) pairs of `rows`, `charged_class` proves the gate lies
in `1702 mod 2304` at every cofactor, `over_wallet` proves `36n+19 < 6c` at every cofactor, and
`gate_price_exceeds_wallet` turns this into the obstruction: for *any* price function `W`, the
weight that charges `1702 mod 2304` by six prices the listed gate strictly above the `36n+19`
wallet guaranteed to the receiver input. `purchase_fails_at_six` is the same failure at the level
of the checker's affordability test, for any fee at least six.

What this does not show: nothing here excludes a replacement word for these four leaves, a larger
original-parent wallet, or a different charge factor. The old affine fee one of each listed gate
is reported in n-f7373d1279 and is not re-checked here. Part lean-59c0f65992fc. -/

namespace CollatzConjecture.TriplingSixReceiverPurchaseFailures

open TriplingIntervalChargedExcept (Form value walk)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- `ODGOHHIDIIDIDIIIIDDIID`, the root word of n-f7373d1279 up to its last gate. -/
def rootPrefix : List ℕ := [2,0,4,2,1,1,3,0,3,3,0,3,0,3,3,3,3,0,0,3,3,0]

/-- `OOOOHODDIIIIODDDDDDIR`, the 23-direct word, ending with its reverse purchase. -/
def directWord : List ℕ := [2,2,2,2,1,2,0,0,3,3,3,3,2,0,0,0,0,0,0,3,5]

/-- `ODDDDDDIR`, the wide word, ending with its reverse purchase. -/
def wideWord : List ℕ := [2,0,0,0,0,0,0,3,5]

/-- Both root inputs reach the listed gate form, the argument of the final `G`. -/
theorem rootPrefixGates :
    walk (fun _ => true) (54097647, 60466176) rootPrefix = some (607912102, 679477248) ∧
    walk (fun _ => true) (23864559, 60466176) rootPrefix = some (268173478, 679477248) := by
  constructor <;> rfl

/-- The 23-direct input reaches the listed gate form, the result of its reverse purchase. -/
theorem directWordGate :
    walk (fun _ => true) (151279, 559872) directWord = some (3227302, 11943936) := by rfl

/-- The wide comparison starts at `3n+2` and reaches the listed gate form. -/
theorem wideWordGate :
    walk (fun _ => true) (3 * 20971519 + 2, 3 * 573308928) wideWord
      = some (447392422, 12230590464) := by rfl

/-- The one earlier priced occurrence in the root prefix stays off the charged class. -/
theorem rootPrefixEarlierGateUncharged :
    walk (fun _ => true) (54097647, 60466176) [2,0] = some (162292942, 181398528) ∧
    walk (fun _ => true) (23864559, 60466176) [2,0] = some (71593678, 181398528) ∧
    ∀ k, value (162292942, 181398528) k % 2304 = 1486 ∧
         value (71593678, 181398528) k % 2304 = 1486 := by
  refine ⟨rfl, rfl, fun k => ⟨?_, ?_⟩⟩ <;> simp only [value] <;> omega

/-- (receiver input form, charged gate form) for the four rows of n-f7373d1279. -/
def rows : List (Form × Form) :=
  [((54097647, 60466176), (607912102, 679477248)),
   ((23864559, 60466176), (268173478, 679477248)),
   ((151279, 559872), (3227302, 11943936)),
   ((20971519, 573308928), (447392422, 12230590464))]

/-- Every listed gate lies in the charged class at every cofactor. -/
theorem charged_class : ∀ r ∈ rows, ∀ k, value r.2 k % 2304 = 1702 := by
  intro r hr k
  fin_cases hr <;> simp only [value] <;> omega

/-- Six times every listed gate exceeds the guaranteed wallet of its input at every cofactor. -/
theorem over_wallet : ∀ r ∈ rows, ∀ k, 36 * value r.1 k + 19 < 6 * value r.2 k := by
  intro r hr k
  fin_cases hr <;> simp only [value] <;> omega

/-- The checker's affordability test on these four gates fails for every fee at least six. -/
theorem purchase_fails_at_six (fee : ℕ) (six : 6 ≤ fee) :
    ∀ r ∈ rows, ¬ (fee * r.2.1 < 36 * r.1.1 + 19) := by
  intro r hr
  have key : ∀ r ∈ rows, 36 * r.1.1 + 19 < 6 * r.2.1 := by
    intro r hr; fin_cases hr <;> norm_num
  have h6 := key r hr
  have : 6 * r.2.1 ≤ fee * r.2.1 := Nat.mul_le_mul_right _ six
  omega

/-- A weight that charges the class `1702 mod 2304` by the factor six. -/
def surcharged (W : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2304 = 1702 then max (W n) (6 * n) else W n

/-- The obstruction: whatever the underlying price function, the surcharged price of each listed
gate is strictly above the `36n+19` wallet of its receiver input, at every cofactor. -/
theorem gate_price_exceeds_wallet (W : ℕ → ℕ) :
    ∀ r ∈ rows, ∀ k, 36 * value r.1 k + 19 < surcharged W (value r.2 k) := by
  intro r hr k
  have hc := charged_class r hr k
  have hw := over_wallet r hr k
  simp only [surcharged, if_pos hc]
  exact lt_of_lt_of_le hw (le_max_right _ _)

end CollatzConjecture.TriplingSixReceiverPurchaseFailures

#print axioms CollatzConjecture.TriplingSixReceiverPurchaseFailures.rootPrefixGates
#print axioms CollatzConjecture.TriplingSixReceiverPurchaseFailures.directWordGate
#print axioms CollatzConjecture.TriplingSixReceiverPurchaseFailures.wideWordGate
#print axioms CollatzConjecture.TriplingSixReceiverPurchaseFailures.gate_price_exceeds_wallet
#print axioms CollatzConjecture.TriplingSixReceiverPurchaseFailures.purchase_fails_at_six
