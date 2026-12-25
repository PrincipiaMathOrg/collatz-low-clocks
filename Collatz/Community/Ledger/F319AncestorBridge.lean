import Mathlib
import Collatz.Community.Ledger.F319PRecurrence
import Collatz.Community.Ledger.F319GminCert

/-!
[lean-h] Stage5 draft (DO NOT SUBMIT until F319PRecurrence
lands and ancestor-representation follow-up is taken):
the correct-model residue of a word is its P-value divided
by 2^(length) mod 243.  Hence feasibility pins
P = 2^(length) * zcell in ZMod 243.  Ancestor
representation itself remains a caller obligation;
Step-on-S/Gamma NOT established.
-/

namespace CollatzConjecture.F319AncestorBridge

open CollatzConjecture.F319ConcreteWord
open CollatzConjecture.F319PRecurrence
open CollatzConjecture.F319GminCert

theorem two_pow_mul_inv_pow (n : ℕ) :
    (2 : ZMod (3 ^ 5)) ^ n
        * ((2 : ZMod (3 ^ 5))⁻¹) ^ n = 1 := by
  rw [← mul_pow,
    ZMod.mul_inv_of_unit _
      ⟨⟨2, 122, by decide, by decide⟩, rfl⟩, one_pow]

theorem residueFrom_eq_pvalFrom (W : List Bool) :
    ∀ {b i : ℕ}, residueFrom b i W
      = (pvalFrom b W : ZMod (3 ^ 5))
        * ((2 : ZMod (3 ^ 5))⁻¹) ^ (W.length + b + i) := by
  induction W with
  | nil =>
    intro b i
    simp [residueFrom, pvalFrom]
  | cons a W ih =>
    intro b i
    cases a with
    | true =>
      simp only [residueFrom, pvalFrom, List.length_cons]
      rw [ih]
      have e : W.length + (b + 1) + i
          = W.length + 1 + b + i := by omega
      rw [e]
    | false =>
      simp only [residueFrom, pvalFrom, List.length_cons]
      rw [ih]
      have e1 : W.length + b + (i + 1)
          = W.length + 1 + b + i := by omega
      rw [e1]
      have key : ((2 ^ W.length * 3 ^ b : ℕ)
            : ZMod (3 ^ 5))
          * ((2 : ZMod (3 ^ 5))⁻¹)
            ^ (W.length + 1 + b + i)
          = termC 5 b i := by
        unfold termC
        have e2 : W.length + 1 + b + i
            = W.length + (b + i + 1) := by omega
        rw [e2, pow_add]
        push_cast
        calc (2 : ZMod (3 ^ 5)) ^ W.length
              * (3 : ZMod (3 ^ 5)) ^ b
              * (((2 : ZMod (3 ^ 5))⁻¹) ^ W.length
                * ((2 : ZMod (3 ^ 5))⁻¹) ^ (b + i + 1))
            = ((2 : ZMod (3 ^ 5)) ^ W.length
                * ((2 : ZMod (3 ^ 5))⁻¹) ^ W.length)
              * ((3 : ZMod (3 ^ 5)) ^ b
                * ((2 : ZMod (3 ^ 5))⁻¹)
                  ^ (b + i + 1)) := by ring
          _ = (3 : ZMod (3 ^ 5)) ^ b
                * ((2 : ZMod (3 ^ 5))⁻¹)
                  ^ (b + i + 1) := by
              rw [two_pow_mul_inv_pow, one_mul]
      rw [Nat.cast_add, add_mul, key, add_comm]

theorem residue_eq_pval (W : List Bool) :
    residueFrom 0 0 W
      = (pval W : ZMod (3 ^ 5))
        * ((2 : ZMod (3 ^ 5))⁻¹) ^ W.length := by
  have h := residueFrom_eq_pvalFrom W (b := 0) (i := 0)
  simpa [pval] using h

/-- Feasibility pins the P-value mod 243:
`P = 2^(length) * zcell`. -/
theorem pval_eq_of_feasibleWordC {zcell : ZMod (3 ^ 5)}
    {target : (c : ℕ) → ZMod (3 ^ (c + 1))}
    {W : List Bool}
    (hfeas : FeasibleWordC zcell target W) :
    (pval W : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5)) ^ W.length * zcell := by
  have hres := hfeas.1
  rw [residue_eq_pval] at hres
  calc (pval W : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5)) ^ W.length
          * ((pval W : ZMod (3 ^ 5))
            * ((2 : ZMod (3 ^ 5))⁻¹) ^ W.length) := by
        rw [mul_comm ((pval W : ZMod (3 ^ 5)))
            (((2 : ZMod (3 ^ 5))⁻¹) ^ W.length),
          ← mul_assoc, two_pow_mul_inv_pow, one_mul]
    _ = (2 : ZMod (3 ^ 5)) ^ W.length * zcell := by
        rw [hres]

/-- Cell specialization: a feasible word for cell `d`
has `2^d * P = 68 * 2^(length)` in `ZMod 243`
(no nat subtraction). -/
theorem two_pow_mul_pval_of_feasible {d : ℕ} {W : List Bool}
    (hfeas : FeasibleWordC (zcellC d) (targetC d) W) :
    (2 : ZMod (3 ^ 5)) ^ d * (pval W : ZMod (3 ^ 5))
      = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
  have h := pval_eq_of_feasibleWordC hfeas
  unfold zcellC at h
  calc (2 : ZMod (3 ^ 5)) ^ d * (pval W : ZMod (3 ^ 5))
      = (2 : ZMod (3 ^ 5)) ^ d
          * ((2 : ZMod (3 ^ 5)) ^ W.length
            * (68 * ((2 : ZMod (3 ^ 5))⁻¹) ^ d)) := by
        rw [h]
    _ = 68 * ((2 : ZMod (3 ^ 5)) ^ d
          * ((2 : ZMod (3 ^ 5))⁻¹) ^ d)
          * (2 : ZMod (3 ^ 5)) ^ W.length := by ring
    _ = 68 * (2 : ZMod (3 ^ 5)) ^ W.length := by
        rw [two_pow_mul_inv_pow, mul_one]

end CollatzConjecture.F319AncestorBridge
