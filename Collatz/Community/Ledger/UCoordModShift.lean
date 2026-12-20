import Mathlib

/-!
[lean-b] Companion to UCoordAuxTransitions / UCoordHTransfer
(n-bcc1412fb8, think-595aeec44b96): the mod-9/27 facts for
u = 27a - 2b + 9 by v3(b) regime, and the exact H shift-aux
conditional for the n0-odd ell-bound. Abstract only: the
shift hypothesis (odd part of u+27 at most -5) is NOT proved
for reachable u, the invariant is NOT established, and the
u = -91 counterexample chain is recorded explicitly.
-/

namespace CollatzConjecture.UCoordModShift

/-- n = v3(b) >= 2 (b = 3^(n+2) * b') gives 9 ∣ u. -/
theorem nine_dvd_u_of_v3_ge_two {u a b b' : ℤ} {n : ℕ}
    (hu : u = 27 * a - 2 * b + 9) (hb : b = 3 ^ (n + 2) * b') :
    9 ∣ u := by
  rw [hu, hb, pow_add]
  exact ⟨3 * a - 2 * 3 ^ n * b' + 1, by ring⟩

/-- n = v3(b) >= 3 (b = 3^(n+3) * b') gives u ≡ 9 (mod 27),
in particular u ≠ 0. -/
theorem u_mod27_of_v3_ge_three {u a b b' : ℤ} {n : ℕ}
    (hu : u = 27 * a - 2 * b + 9) (hb : b = 3 ^ (n + 3) * b') :
    u % 27 = 9 ∧ u ≠ 0 := by
  have h : u = 27 * (a - 2 * 3 ^ n * b') + 9 := by
    rw [hu, hb, pow_add]; ring
  constructor <;> omega

/-- n = v3(b) = 1 (b = 3 * b', 3 ∤ b') gives u % 9 ∈ {3, 6}. -/
theorem u_mod9_of_v3_eq_one {u a b b' : ℤ}
    (hu : u = 27 * a - 2 * b + 9) (hb : b = 3 * b')
    (hb' : ¬ 3 ∣ b') : u % 9 = 3 ∨ u % 9 = 6 := by
  omega

/-- n = v3(b) = 0 (3 ∤ b) gives 3 ∤ u. -/
theorem three_not_dvd_u_of_v3_eq_zero {u a b : ℤ}
    (hu : u = 27 * a - 2 * b + 9) (hb : ¬ 3 ∣ b) : ¬ 3 ∣ u := by
  omega

/-- u = 9 is impossible at v3(b) = 2 (b = 9 * b', 3 ∤ b'):
27a = 2b would force 3 ∣ b'. -/
theorem u_ne_nine_of_v3_eq_two {u a b b' : ℤ}
    (hu : u = 27 * a - 2 * b + 9) (hb : b = 9 * b')
    (hb' : ¬ 3 ∣ b') : u ≠ 9 := by
  omega

/-- H ell-bound, shift-aux conditional: if u + 27 = 2^(k+1) * w
with w odd and w ≤ -5, then the H output u' = (u+9)/2 satisfies
u' + 9 = 2^k * w and the ell-bound u' ≤ -9 - 5 * 2^k in
factorization form. The shift hypothesis itself is the open
595a gap; it is assumed here, not proved. -/
theorem H_ell_of_shift {u w : ℤ} {k : ℕ}
    (hf : u + 27 = 2 ^ (k + 1) * w) (hw : Odd w) (hb : w ≤ -5) :
    (u + 9) / 2 + 9 = 2 ^ k * w ∧ Odd w ∧
      (u + 9) / 2 ≤ -9 - 5 * 2 ^ k := by
  have h2 : (2 : ℤ) ^ (k + 1) * w = 2 * (2 ^ k * w) := by
    rw [pow_succ]; ring
  have hpos : (0 : ℤ) < 2 ^ k := pow_pos (by norm_num) k
  have heq : (u + 9) / 2 + 9 = 2 ^ k * w := by omega
  have hle : 2 ^ k * w ≤ 2 ^ k * (-5) :=
    mul_le_mul_of_nonneg_left hb (le_of_lt hpos)
  refine ⟨heq, hw, by linarith [heq, hle]⟩

/-- The exceptional H input u = -67 maps to u' = -29, which meets
the ell-bound with equality at v2(u' + 9) = 2. -/
theorem H_ell_exception :
    (-67 + 9) / 2 = -29 ∧ (-29 : ℤ) = -9 - 5 * 2 ^ 2 := by
  norm_num

/-- Counterexample chain to the aux set alone (n-bcc1412fb8):
u = -91 maps under H to -41 (violates ell-bound at v2 = 5),
under H again to -16 (violates n0-even aux -5 * 2^4), and
under J to -4 (violates U = -10). No invariant is asserted. -/
theorem counterexample_chain :
    (-91 + 9) / 2 = -41 ∧ (-41 + 9) / 2 = -16 ∧ (-16 : ℤ) / 4 = -4 ∧
      ¬ (-41 ≤ -9 - 5 * 2 ^ 5) ∧ ¬ (-16 ≤ -5 * 2 ^ 4) ∧
      ¬ (-4 ≤ -10) := by
  norm_num

end CollatzConjecture.UCoordModShift
