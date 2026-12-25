import Mathlib
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert

/-!
[lean-h] Stage6 draft (DO NOT SUBMIT until ancestor
follow-up taken and stage5 landed): partial residue at
level c is the truncated P-value (evens with odd-count
<= c) divided by 2^(length) mod 3^(c+1).  Hence each
feasibility partial pins the truncated P-value.
Ancestor representation remains caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319PartialBridge

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert

/-- Truncated P: evens with odd-count `<= c` contribute. -/
def pvalLeFrom (c : ℕ) : ℕ → List Bool → ℕ
  | _, [] => 0
  | b, true :: W => pvalLeFrom c (b + 1) W
  | b, false :: W =>
      (if b ≤ c then 2 ^ W.length * 3 ^ b else 0)
        + pvalLeFrom c b W

def pvalLe (c : ℕ) (W : List Bool) : ℕ :=
  pvalLeFrom c 0 W

theorem two_pow_mul_inv_pow_general (m n : ℕ) :
    (2 : ZMod (3 ^ m)) ^ n
        * ((2 : ZMod (3 ^ m))⁻¹) ^ n = 1 := by
  obtain ⟨t, ht⟩ : Odd (3 ^ m) :=
    Odd.pow ⟨1, rfl⟩
  have hk : (2 : ZMod (3 ^ m))
      * (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)) = 1 := by
    have h2k : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := by
      omega
    calc (2 : ZMod (3 ^ m))
          * (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m))
        = ((2 * ((3 ^ m + 1) / 2) : ℕ) : ZMod (3 ^ m)) := by
          push_cast
          ring
      _ = ((3 ^ m + 1 : ℕ) : ZMod (3 ^ m)) := by rw [h2k]
      _ = 1 := by
          rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one,
            zero_add]
  have hunit : IsUnit (2 : ZMod (3 ^ m)) :=
    ⟨⟨2, (((3 ^ m + 1) / 2 : ℕ) : ZMod (3 ^ m)), hk,
      by rw [mul_comm]; exact hk⟩, rfl⟩
  rw [← mul_pow, ZMod.mul_inv_of_unit _ hunit, one_pow]

theorem partialFrom_eq_pvalLeFrom (c : ℕ) (W : List Bool) :
    ∀ {b i : ℕ}, partialFrom c b i W
      = (pvalLeFrom c b W : ZMod (3 ^ (c + 1)))
        * ((2 : ZMod (3 ^ (c + 1)))⁻¹)
          ^ (W.length + b + i) := by
  induction W with
  | nil =>
    intro b i
    simp [partialFrom, pvalLeFrom]
  | cons a W ih =>
    intro b i
    cases a with
    | true =>
      simp only [partialFrom, pvalLeFrom, List.length_cons]
      rw [ih]
      have e : W.length + (b + 1) + i
          = W.length + 1 + b + i := by omega
      rw [e]
    | false =>
      simp only [partialFrom, pvalLeFrom, List.length_cons]
      rw [ih]
      have e1 : W.length + b + (i + 1)
          = W.length + 1 + b + i := by omega
      rw [e1]
      by_cases hb : b ≤ c
      · rw [if_pos hb, if_pos hb]
        have key : ((2 ^ W.length * 3 ^ b : ℕ)
              : ZMod (3 ^ (c + 1)))
            * ((2 : ZMod (3 ^ (c + 1)))⁻¹)
              ^ (W.length + 1 + b + i)
            = termC (c + 1) b i := by
          have e2 : W.length + 1 + b + i
              = W.length + (b + i + 1) := by omega
          calc ((2 ^ W.length * 3 ^ b : ℕ)
                  : ZMod (3 ^ (c + 1)))
                * ((2 : ZMod (3 ^ (c + 1)))⁻¹)
                  ^ (W.length + 1 + b + i)
              = ((2 : ZMod (3 ^ (c + 1))) ^ W.length
                  * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ W.length)
                * ((3 : ZMod (3 ^ (c + 1))) ^ b
                  * ((2 : ZMod (3 ^ (c + 1)))⁻¹)
                    ^ (b + i + 1)) := by
                rw [e2, pow_add]
                push_cast
                ring
            _ = termC (c + 1) b i := by
                rw [two_pow_mul_inv_pow_general, one_mul]
                rfl
        rw [Nat.cast_add, add_mul, key, add_comm]
      · rw [if_neg hb, if_neg hb]
        simp

/-- Feasibility partial at level `c < 4` pins the
truncated P-value: `2^d * P_le(c) = 68 * 2^(length)`
in `ZMod (3^(c+1))`. -/
theorem two_pow_mul_pvalLe_of_feasible {d c : ℕ}
    (hc : c < 4) {W : List Bool}
    (hfeas : FeasibleWordC (zcellC d) (targetC d) W) :
    (2 : ZMod (3 ^ (c + 1))) ^ d
        * (pvalLe c W : ZMod (3 ^ (c + 1)))
      = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length := by
  have hpart := hfeas.2 c hc
  have h := partialFrom_eq_pvalLeFrom c W (b := 0) (i := 0)
  simp only [Nat.add_zero] at h
  rw [h] at hpart
  unfold targetC at hpart
  have hple : (pvalLe c W : ZMod (3 ^ (c + 1)))
      = (2 : ZMod (3 ^ (c + 1))) ^ W.length
        * (68 * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ d) := by
    calc (pvalLe c W : ZMod (3 ^ (c + 1)))
        = (2 : ZMod (3 ^ (c + 1))) ^ W.length
            * ((pvalLe c W : ZMod (3 ^ (c + 1)))
              * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ W.length) := by
          rw [mul_comm ((pvalLe c W : ZMod (3 ^ (c + 1))))
              (((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ W.length),
            ← mul_assoc, two_pow_mul_inv_pow_general,
            one_mul]
      _ = (2 : ZMod (3 ^ (c + 1))) ^ W.length
            * (68 * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ d) := by
          rw [show pvalLe c W = pvalLeFrom c 0 W from rfl]
          rw [hpart]
  calc (2 : ZMod (3 ^ (c + 1))) ^ d
        * (pvalLe c W : ZMod (3 ^ (c + 1)))
      = (2 : ZMod (3 ^ (c + 1))) ^ d
          * ((2 : ZMod (3 ^ (c + 1))) ^ W.length
            * (68 * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ d)) := by
        rw [hple]
    _ = 68 * ((2 : ZMod (3 ^ (c + 1))) ^ d
          * ((2 : ZMod (3 ^ (c + 1)))⁻¹) ^ d)
          * (2 : ZMod (3 ^ (c + 1))) ^ W.length := by ring
    _ = 68 * (2 : ZMod (3 ^ (c + 1))) ^ W.length := by
        rw [two_pow_mul_inv_pow_general, mul_one]

end CollatzConjecture.F319PartialBridge
