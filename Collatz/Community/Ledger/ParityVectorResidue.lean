import Mathlib
import Collatz.Community.Ledger.AffineSync

/-! # Terras: parity vectors determine residues modulo `2^k`

For the shortcut map `T`, the first `k` parities `T^i n % 2` (`i < k`) agree for `n` and `m`
exactly when `n ≡ m [MOD 2^k]`.  The proof of the hard direction tracks affine progressions
`c + s n` with odd `s`: one step of `T` maps `c + s (q + 2a)` to `c' + s' a` with `s'` odd. -/

namespace CollatzConjecture.ParityVectorResidue


open CollatzConjecture AffineSync

/-- Same first `k` parities along `c + s n` and `c + s m` (odd `s`) forces `n ≡ m [MOD 2^k]`. -/
theorem mod_eq_of_parity_affine : ∀ (k c s n m : ℕ), s % 2 = 1 →
    (∀ i < k, shortcutStep^[i] (c + s * n) % 2 = shortcutStep^[i] (c + s * m) % 2) →
    n % 2 ^ k = m % 2 ^ k := by
  intro k
  induction k with
  | zero => intro c s n m _ _; simp [Nat.mod_one]
  | succ k ih =>
    intro c s n m hs h
    have h0 := h 0 (Nat.succ_pos k)
    simp only [Function.iterate_zero, id] at h0
    have hnm : n % 2 = m % 2 := by
      have e1 : (c + s * n) % 2 = (c + n) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, hs, one_mul, Nat.mod_mod, ← Nat.add_mod]
      have e2 : (c + s * m) % 2 = (c + m) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, hs, one_mul, Nat.mod_mod, ← Nat.add_mod]
      omega
    have hn : n = n % 2 + 2 * (n / 2) := by omega
    have hm : m = n % 2 + 2 * (m / 2) := by omega
    have step : ∀ x, x = n % 2 + 2 * (x / 2) → shortcutStep (c + s * x) =
        shortcutStep (c + s * (n % 2)) + 3 ^ ((c + s * (n % 2)) % 2) * s * (x / 2) := by
      intro x hx
      have e : c + s * x = (c + s * (n % 2)) + 2 * (s * (x / 2)) := by
        conv_lhs => rw [hx]
        ring
      rw [e, step_add_two_mul, mul_assoc]
    have hs' : (3 ^ ((c + s * (n % 2)) % 2) * s) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod, hs]; simp
    have key := ih (shortcutStep (c + s * (n % 2))) (3 ^ ((c + s * (n % 2)) % 2) * s)
      (n / 2) (m / 2) hs' (fun i hi => by
        have := h (i + 1) (by omega)
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step n hn, step m hm] at this
        exact this)
    rw [pow_succ', Nat.mod_mul, Nat.mod_mul, key, hnm]

theorem parity_of_mod_eq {k n m : ℕ} (h : n % 2 ^ k = m % 2 ^ k) :
    ∀ i < k, shortcutStep^[i] n % 2 = shortcutStep^[i] m % 2 := by
  intro i hi
  have key : ∀ x, x % 2 ^ k = n % 2 ^ k →
      shortcutStep^[i] x % 2 = shortcutStep^[i] (n % 2 ^ k) % 2 := by
    intro x hx
    have e : x = n % 2 ^ k + 2 ^ i * (2 ^ (k - i) * (x / 2 ^ k)) := by
      rw [← mul_assoc, ← pow_add, show i + (k - i) = k by omega, ← hx]
      exact (Nat.mod_add_div x (2 ^ k)).symm
    rw [e, shortcutIterate_add_pow]
    have : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    obtain ⟨w, hw⟩ := this
    rw [hw]
    generalize shortcutSlope i (n % 2 ^ k) = S
    generalize x / 2 ^ k = Q
    rw [show S * (2 * w * Q) = 2 * (S * w * Q) by ring, Nat.add_mul_mod_self_left]
  rw [key n rfl, key m h.symm]

/-- **Terras.** The first `k` shortcut parities of `n` and `m` agree iff `n ≡ m [MOD 2^k]`. -/
theorem parity_iff_mod_eq (k n m : ℕ) :
    (∀ i < k, shortcutStep^[i] n % 2 = shortcutStep^[i] m % 2) ↔ n % 2 ^ k = m % 2 ^ k := by
  constructor
  · intro h
    have := mod_eq_of_parity_affine k 0 1 n m rfl (by simpa using h)
    exact this
  · exact parity_of_mod_eq

end CollatzConjecture.ParityVectorResidue
