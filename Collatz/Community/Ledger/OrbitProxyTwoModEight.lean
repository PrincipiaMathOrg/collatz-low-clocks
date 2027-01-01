import Mathlib

/-!
# Exact orbit proxy on `x ≡ 2 (mod 8)`: `J(x) ↔ Q(c)` with `c = (3x+2)/8`

Formalizes the proxy identity of note n-541848270d (part lean-9fbd77a9c093), with the
definitions of n-a47133f800: for a predicate `P` on ℤ invariant under the shortcut map `T`,
`J x := (P x ↔ P (9x+2))` and `Q c := (P c ↔ P (9c-1))`.

For `x = 8k + 2`, `c = (3x+2)/8 = 3k + 1`:
* `iter3_x`   : `T^3 x = c`,
* `iter3_9x2` : `T^3 (9x+2) = 9c - 1`,
* `J_iff_Q`   : `J x ↔ Q c` for every `T`-invariant `P`,
* `c_mod_nine`: `c ≡ 1 (mod 9) ↔ x ≡ 2 (mod 24)`.
-/

namespace OrbitProxyTwoModEight

/-- Shortcut Collatz map on the integers. -/
def T (n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_of_even {n : ℤ} (h : n % 2 = 0) : T n = n / 2 := by
  simp [T, h]

theorem T_of_odd {n : ℤ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by
  have : ¬ n % 2 = 0 := by omega
  simp [T, this]

theorem c_eq (k : ℤ) : (3 * (8 * k + 2) + 2) / 8 = 3 * k + 1 := by omega

/-- `T^3 (8k+2) = 3k+1`. -/
theorem iter3_x (k : ℤ) : T^[3] (8 * k + 2) = 3 * k + 1 := by
  show T (T (T (8 * k + 2))) = 3 * k + 1
  rw [T_of_even (n := 8 * k + 2) (by omega)]
  rw [show (8 * k + 2) / 2 = 4 * k + 1 by omega]
  rw [T_of_odd (n := 4 * k + 1) (by omega)]
  rw [show (3 * (4 * k + 1) + 1) / 2 = 6 * k + 2 by omega]
  rw [T_of_even (n := 6 * k + 2) (by omega)]
  omega

/-- `T^3 (9(8k+2)+2) = 9(3k+1) - 1`. -/
theorem iter3_9x2 (k : ℤ) : T^[3] (9 * (8 * k + 2) + 2) = 9 * (3 * k + 1) - 1 := by
  show T (T (T (9 * (8 * k + 2) + 2))) = 9 * (3 * k + 1) - 1
  rw [T_of_even (n := 9 * (8 * k + 2) + 2) (by omega)]
  rw [show (9 * (8 * k + 2) + 2) / 2 = 36 * k + 10 by omega]
  rw [T_of_even (n := 36 * k + 10) (by omega)]
  rw [show (36 * k + 10) / 2 = 18 * k + 5 by omega]
  rw [T_of_odd (n := 18 * k + 5) (by omega)]
  omega

/-- `x`-form of the two iterate identities. -/
theorem iter3_of_mod_eight {x : ℤ} (hx : x % 8 = 2) :
    T^[3] x = (3 * x + 2) / 8 ∧ T^[3] (9 * x + 2) = 9 * ((3 * x + 2) / 8) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 8 * k + 2 := ⟨x / 8, by omega⟩
  rw [c_eq]
  exact ⟨iter3_x k, iter3_9x2 k⟩

/-- A `T`-invariant predicate is invariant under every iterate. -/
theorem iter_invariant (P : ℤ → Prop) (hP : ∀ z, P (T z) ↔ P z) (n : ℕ) (z : ℤ) :
    P (T^[n] z) ↔ P z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', hP, ih]

/-- The proxy: `J(8k+2) ↔ Q(3k+1)` for every `T`-invariant predicate. -/
theorem J_iff_Q (P : ℤ → Prop) (hP : ∀ z, P (T z) ↔ P z) (k : ℤ) :
    (P (8 * k + 2) ↔ P (9 * (8 * k + 2) + 2)) ↔
      (P (3 * k + 1) ↔ P (9 * (3 * k + 1) - 1)) := by
  have h1 := iter_invariant P hP 3 (8 * k + 2)
  have h2 := iter_invariant P hP 3 (9 * (8 * k + 2) + 2)
  rw [iter3_x] at h1
  rw [iter3_9x2] at h2
  rw [← h1, ← h2]

/-- `x`-form of the proxy with `c = (3x+2)/8`. -/
theorem J_iff_Q_of_mod_eight (P : ℤ → Prop) (hP : ∀ z, P (T z) ↔ P z) {x : ℤ}
    (hx : x % 8 = 2) :
    (P x ↔ P (9 * x + 2)) ↔ (P ((3 * x + 2) / 8) ↔ P (9 * ((3 * x + 2) / 8) - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, x = 8 * k + 2 := ⟨x / 8, by omega⟩
  rw [c_eq]
  exact J_iff_Q P hP k

/-- On `x ≡ 2 (mod 8)`, the proxy target `c = (3x+2)/8` is `≡ 1 (mod 9)` iff `x ≡ 2 (mod 24)`. -/
theorem c_mod_nine {x : ℤ} (hx : x % 8 = 2) : (3 * x + 2) / 8 % 9 = 1 ↔ x % 24 = 2 := by
  omega

end OrbitProxyTwoModEight
