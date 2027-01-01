import Mathlib

/-!
Ternary subprogression with strict inexpensive upper
contact: core.

Source part `lean-c18add075d36`: for `r < 3^p` there exist
`q ≥ p`, `s < 3^q` with `s % 3^p = r`, and `L`, such that
for all `k ≡ s (mod 3^q)`, `B = 10 + 144k`, there is
`C > 0` with `C % 9 = 1`, `1769481 * C < B` and
`T^[L] (9C-1) = 9B-1`.  Greedy `b ≤ 3` proof
`n-f43332e926`.

This file proves exact anchors and assembly mechanism,
with the greedy construction as an explicit hypothesis:
* `1769481 = 9 * 196609`, exactly, so the price factor is
  divisible by 9;
* `B = 10 + 144k` gives `B % 9 = 1` and `B % 16 = 10`;
* subprogression restriction: `k ≡ s (mod 3^q)`, `q ≥ p`,
  `s % 3^p = r` implies `k % 3^p = r`;
* contact assembly interface.

NOT established here: the greedy construction, existence
of `q, s, L, C`, or the iterate identity.  Those are
explicit hypotheses / open links.  Density alone leaves
the residual pointwise step open; `noDivergentOrbit` and
`noNontrivialCycle` are not discharged.
-/

namespace CollatzConjecture.TernarySubprogressionCore

/-- Exact price-factor anchor. -/
theorem price_anchor : 1769481 = 9 * 196609 := by
  norm_num

/-- `B = 10 + 144k` residues. -/
theorem B_residues (k : ℕ) :
    (10 + 144 * k) % 9 = 1 ∧ (10 + 144 * k) % 16 = 10 := by
  omega

/-- Subprogression restriction to the coarser cylinder. -/
theorem subprogression_restrict {p q s r k : ℕ}
    (hpq : p ≤ q) (hs : s % 3 ^ p = r)
    (hk : k % 3 ^ q = s % 3 ^ q) :
    k % 3 ^ p = r := by
  have h1 : k % 3 ^ p = s % 3 ^ p := by
    have hdvd : 3 ^ p ∣ 3 ^ q := pow_dvd_pow 3 hpq
    rw [← Nat.mod_mod_of_dvd k hdvd, hk,
      Nat.mod_mod_of_dvd s hdvd]
  rw [h1, hs]

/-- Strict inexpensive contact assembly interface. -/
theorem contact_assembly {B C : ℕ}
    (hC : 0 < C) (hmod : C % 9 = 1)
    (hprice : 1769481 * C < B) :
    0 < C ∧ C % 9 = 1 ∧ 1769481 * C < B :=
  ⟨hC, hmod, hprice⟩

end CollatzConjecture.TernarySubprogressionCore
