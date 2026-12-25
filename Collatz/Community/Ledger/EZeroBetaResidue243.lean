import Mathlib

/-!
# Actual e=0 join forces an exact β residue modulo 243

Exact necessary residue condition: if `5 ≤ a`, `3 ^ a < 2 ^ (m + s)`,
`2 ^ h * w ≡ 17 [MOD 243]`, and `w * (2 ^ (m + s) - 3 ^ a) = 2 ^ s + β`,
then `2 ^ h * (2 ^ s + β) ≡ 17 * 2 ^ (m + s) [MOD 243]`, obtained by
reducing the e=0 quotient modulo 243 and using `3 ^ a ≡ 0 [MOD 243]`.
No assumption that β is a fixed word and no size hypotheses are added.
Necessary condition only; this does not prove StepOnS or Collatz.
-/

namespace EZeroBetaResidue243

theorem beta_residue_mod_243 (h m s a w β : ℕ) (ha : 5 ≤ a)
    (hlt : 3 ^ a < 2 ^ (m + s))
    (hw : Nat.ModEq 243 (2 ^ h * w) 17)
    (heq : w * (2 ^ (m + s) - 3 ^ a) = 2 ^ s + β) :
    Nat.ModEq 243 (2 ^ h * (2 ^ s + β)) (17 * 2 ^ (m + s)) := by
  rw [← ZMod.natCast_eq_natCast_iff] at hw ⊢
  have h3 : (3 : ZMod 243) ^ a = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
    rw [pow_add]
    have h243 : (3 : ZMod 243) ^ 5 = 0 := by decide
    rw [h243, zero_mul]
  have heq' : (w : ZMod 243) * ((2 ^ (m + s) : ℕ) - (3 ^ a : ℕ))
      = (2 ^ s : ℕ) + β := by
    have := congrArg (fun n : ℕ => (n : ZMod 243)) heq
    rwa [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt), Nat.cast_add] at this
  push_cast at hw heq' ⊢
  rw [h3] at heq'
  simp at heq'
  calc (2 : ZMod 243) ^ h * (2 ^ s + β)
      = (2 ^ h * w) * 2 ^ (m + s) := by
        rw [← heq']; ring
    _ = 17 * 2 ^ (m + s) := by rw [hw]

end EZeroBetaResidue243
