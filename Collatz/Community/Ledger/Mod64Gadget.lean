import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace Mod64Gadget

/-- Common-tail mod-64 gadget: with prefix congruences
    Kw' ≡ 251 * 3^(o-1) and 9*Kw + 3^o ≡ 75 * 3^(o-1) (mod 64),
    D = Kw' - (9*Kw + 3^o) satisfies D ≡ 16 * 3^o (mod 64)
    in integer form.  Hypotheses are the exact prefix computations:
    w odd positions {3}, w' odd positions {0,1,2,4,5}, o' = o+4. -/
theorem common_tail (o Kw Kw' : ℕ) (ho : 1 ≤ o)
    (h' : Kw' % 64 = (251 * 3 ^ (o - 1)) % 64)
    (h : (9 * Kw + 3 ^ o) % 64 = (75 * 3 ^ (o - 1)) % 64) :
    (Kw' : ℤ) - (9 * Kw + 3 ^ o) ≡ 16 * 3 ^ o [ZMOD 64] := by
  have h1 : (Kw' : ℤ) ≡ 251 * 3 ^ (o - 1) [ZMOD 64] := by exact_mod_cast h'
  have h2 : ((9 * Kw + 3 ^ o : ℕ) : ℤ) ≡ 75 * 3 ^ (o - 1) [ZMOD 64] := by exact_mod_cast h
  have h3 : (251 : ℤ) * 3 ^ (o - 1) - 75 * 3 ^ (o - 1) ≡ 16 * 3 ^ o [ZMOD 64] := by
    obtain ⟨k, rfl⟩ : ∃ k, o = k + 1 := ⟨o - 1, by omega⟩
    rw [Int.modEq_iff_dvd]
    use -(2 * 3 ^ k)
    simp [pow_succ]
    ring
  calc (Kw' : ℤ) - (9 * Kw + 3 ^ o)
      ≡ 251 * 3 ^ (o - 1) - 75 * 3 ^ (o - 1) [ZMOD 64] := by
        exact Int.ModEq.sub h1 (by push_cast; exact h2)
    _ ≡ 16 * 3 ^ o [ZMOD 64] := h3

/-- In particular 16 ∣ D and 32 ∤ D in the common-tail case,
    since 16*3^o ≡ 16 or 48 (mod 64). -/
theorem v2_exact (o : ℕ) : (16 * 3 ^ o) % 64 = 16 ∨ (16 * 3 ^ o) % 64 = 48 := by
  induction o with
  | zero => left; rfl
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> omega

#print axioms common_tail
#print axioms v2_exact

end Mod64Gadget
