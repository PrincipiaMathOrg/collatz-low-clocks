import Collatz.Community.Ledger.ShortcutBasics
import Mathlib.Tactic.Ring

/-!
# The signed shortcut cycle through −41

The first coordinate records the magnitude of the negative orbit point.
The second counts odd steps in the unfinished lap. The smallest prefix
multiplier is 27/64, attained after six steps.
-/

namespace CollatzConjecture.PairedSignedCycle
open Function

private def row : ℕ → ℕ × ℕ
  | 0 => (41, 0)
  | 1 => (61, 1)
  | 2 => (91, 2)
  | 3 => (136, 3)
  | 4 => (68, 3)
  | 5 => (34, 3)
  | 6 => (17, 3)
  | 7 => (25, 4)
  | 8 => (37, 5)
  | 9 => (55, 6)
  | _ => (82, 7)

private def d (s : ℕ) := (row (s % 11)).1
private def k (s : ℕ) := 7 * (s / 11) + (row (s % 11)).2

private theorem bounds : ∀ i : Fin 11,
    2 ≤ (row i).1 ∧ (row i).1 ≤ 136 ∧ (row i).2 ≤ i.val ∧
    27 * 2^i.val ≤ 64 * 3^(row i).2 := by decide +kernel

private theorem edges : ∀ i : Fin 11,
    ((row i).1 = 2 * d (i.val + 1) ∧ k (i.val + 1) = (row i).2) ∨
    (3 * (row i).1 = 2 * d (i.val + 1) + 1 ∧ k (i.val + 1) = (row i).2 + 1) := by
  decide +kernel

private theorem edge (s : ℕ) :
    (d s = 2 * d (s + 1) ∧ k (s + 1) = k s) ∨
    (3 * d s = 2 * d (s + 1) + 1 ∧ k (s + 1) = k s + 1) := by
  have e := edges ⟨s % 11, by omega⟩
  have m : (s + 1) % 11 = (s % 11 + 1) % 11 := by omega
  unfold d k at e ⊢
  dsimp only at e
  rw [m]
  rcases e with ⟨h, t⟩ | ⟨h, t⟩
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩

private theorem lift {h W y : ℕ} (start : y + 41 = 3 * 2^h * W)
    (s : ℕ) (hs : s ≤ h) :
    shortcutStep^[s] y + d s = 3^(k s + 1) * 2^(h-s) * W := by
  induction s with
  | zero => exact start
  | succ s ih =>
    let a := 3^(k s + 1) * 2^(h-(s+1)) * W
    have e : shortcutStep^[s] y + d s = 2 * a := by
      rw [ih (by omega), show h - s = h - (s+1) + 1 by omega, pow_succ]
      unfold a
      ring
    rw [iterate_succ_apply', shortcutStep]
    rcases edge s with ⟨hd, hk⟩ | ⟨hd, hk⟩
    · rw [ite_eq_left (by rw [Nat.even_iff]; omega), hk]
      change _ + d (s + 1) = a
      omega
    · rw [ite_eq_right (by rw [Nat.even_iff]; omega), hk,
          show 3^(k s + 1 + 1) * 2^(h-(s+1)) * W = 3 * a by
            unfold a
            rw [pow_succ]
            ring]
      omega

theorem cycle {h W y : ℕ} (start : y + 41 = 3 * 2^h * W) (s : ℕ) (hs : s ≤ h) :
    ∃ d k : ℕ, 2 ≤ d ∧ d ≤ 136 ∧ 7 * (s / 11) ≤ k ∧ k + 4 * (s / 11) ≤ s ∧
      shortcutStep^[s] y + d = 3^(k+1) * 2^(h-s) * W ∧
      27 * 2^s * 2187^(s/11) ≤ 64 * 3^k * 2048^(s/11) := by
  obtain ⟨lo, hi, cnt, gain⟩ := bounds ⟨s % 11, by omega⟩
  dsimp only at cnt gain
  refine ⟨d s, k s, lo, hi, Nat.le_add_right _ _, ?_, lift start s hs, ?_⟩
  · unfold k
    omega
  · have twos : 2^s = 2^(s%11) * 2048^(s/11) := by
      conv => lhs; arg 2; rw [← Nat.mod_add_div s 11]
      rw [pow_add, pow_mul, show (2 : ℕ)^11 = 2048 by decide]
    have threes : 3^(k s) = 3^(row (s%11)).2 * 2187^(s/11) := by
      rw [k, pow_add, pow_mul, show (3 : ℕ)^7 = 2187 by decide, mul_comm]
    rw [twos, threes]
    convert Nat.mul_le_mul_right (2048^(s/11) * 2187^(s/11)) gain using 1 <;> ring

#print axioms cycle

end CollatzConjecture.PairedSignedCycle
