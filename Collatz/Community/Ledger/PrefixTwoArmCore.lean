import Mathlib

/-!
Prefix-sensitive two-arm savings: exact residue/prefix arithmetic
and assembly core (explicit hypotheses).

Source part `lean-fd04f725dad9`. The part states: starting from
`WalletSuffixKernel.force` and the original H1 `B = 82 + 576*q`,
certify a sharper suffix budget using observed odd counts or exact
affine constants of the prescribed `q mod 2^h` prefix, proving a
numerical class family strictly below the current depth `D` on
whole prefixes in the same original Below wallet, retaining the
unshortened Source and previous Paid hypotheses.

This file proves only the exact arithmetic and assembly:
* `B = 82 + 576*q` satisfies `B % 576 = 82` and `B % 288 = 82`
  for every `q` (exact-verified);
* `q mod 2^h` determines `q mod 2^k` for `k ≤ h` (prefix
  refinement), so a budget proved on a whole `2^h` prefix applies
  to every sub-prefix class;
* assembly: if a class family has budget strictly below `D`
  (suffix-kernel/affine-constant input, explicit hypothesis) and
  the wallet criterion removes classes below `D` (explicit
  hypothesis), then those classes are removed.

NOT established here: `WalletSuffixKernel.force`, the observed
odd counts, the exact affine constants, the sharper budget
itself, or the Below-wallet removal criterion. Neither open
Collatz step (`noDivergentOrbit`, `noNontrivialCycle`) is
discharged.
-/

namespace CollatzConjecture.PrefixTwoArmCore

/-- Exact H1 residues. -/
theorem B_residues (q : ℕ) :
    (82 + 576 * q) % 576 = 82 ∧ (82 + 576 * q) % 288 = 82 := by
  constructor <;> omega

/-- Prefix refinement: agreement mod `2^h` implies agreement
mod `2^k` for `k ≤ h`. -/
theorem prefix_refine {q r h k : ℕ} (hk : k ≤ h)
    (hqr : q % 2 ^ h = r % 2 ^ h) :
    q % 2 ^ k = r % 2 ^ k := by
  have hdvd : 2 ^ k ∣ 2 ^ h := Nat.pow_dvd_pow 2 hk
  have := Nat.ModEq.of_dvd hdvd (by exact hqr)
  exact this

/-- Assembly from budget and wallet-removal hypotheses. -/
theorem removed_of_budget {α : Type*} (budget : α → ℕ) (D : ℕ)
    (removed : α → Prop)
    (hwallet : ∀ a, budget a < D → removed a)
    (a : α) (ha : budget a < D) :
    removed a :=
  hwallet a ha

end CollatzConjecture.PrefixTwoArmCore
