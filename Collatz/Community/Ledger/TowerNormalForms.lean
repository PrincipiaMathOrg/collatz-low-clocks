import Collatz.Ledger.ShortcutBlockTransport

/-!
# Tower normal forms of B(k) = 10 + 144k and X(k) = 89 + 1296k

With t(k) = 17 + 243k = 2^L * u, for T = shortcutStep:
* `X_tower`: T^[a] X(k) = 3^(a-2) * 2^(L+4-a) * u - 1 for 2 ≤ a ≤ L + 4;
* `B_tower`: T^[a] B(k) = y_a + 3^(a/2-3) * 2^(L+4-a) * u for 7 ≤ a ≤ L + 3,
  with y_a = 1 for odd a and y_a = 2 for even a, i.e.
  (y_a, o_a) = (1,3), (2,4), (1,4), (2,5), ... with o_a = a / 2.
Oddness of u and 3 ∤ u are not needed.
-/

namespace CollatzConjecture
namespace TowerNormalForms

open Function

theorem T_even {n m : ℕ} (h : n = 2 * m) : shortcutStep n = m := by
  unfold shortcutStep
  split_ifs with h'
  · omega
  · exfalso; apply h'; first | exact ⟨m, by omega⟩ | omega

theorem T_odd {n m : ℕ} (hn : n % 2 = 1) (h : 2 * m = 3 * n + 1) : shortcutStep n = m := by
  unfold shortcutStep
  split_ifs with h'
  · exfalso
    first | (obtain ⟨r, hr⟩ := h'; omega) | omega
  · omega

/-- One odd step on a minus-one tower. -/
theorem tower_step (i j u : ℕ) (hu : 0 < u) :
    shortcutStep (3 ^ i * 2 ^ (j + 1) * u - 1) = 3 ^ (i + 1) * 2 ^ j * u - 1 := by
  have e1 : 3 ^ i * 2 ^ (j + 1) * u = 2 * (3 ^ i * 2 ^ j * u) := by ring
  have e2 : 3 ^ (i + 1) * 2 ^ j * u = 3 * (3 ^ i * 2 ^ j * u) := by ring
  have hm : 0 < 3 ^ i * 2 ^ j * u := by positivity
  rw [e1, e2]
  generalize 3 ^ i * 2 ^ j * u = m at hm ⊢
  exact T_odd (by omega) (by omega)

theorem tower_iter (r : ℕ) : ∀ (i j u : ℕ), 0 < u →
    shortcutStep^[r] (3 ^ i * 2 ^ (j + r) * u - 1) = 3 ^ (i + r) * 2 ^ j * u - 1 := by
  induction r with
  | zero => intro i j u _; simp
  | succ r ih =>
    intro i j u hu
    rw [iterate_succ_apply, show j + (r + 1) = (j + r) + 1 by omega,
      tower_step i (j + r) u hu, ih (i + 1) j u hu, show i + 1 + r = i + (r + 1) by omega]

/-- Normal form of the X(k) tower. -/
theorem X_tower (k L u a : ℕ) (ht : 17 + 243 * k = 2 ^ L * u) (h2 : 2 ≤ a)
    (ha : a ≤ L + 4) :
    shortcutStep^[a] (89 + 1296 * k) = 3 ^ (a - 2) * 2 ^ (L + 4 - a) * u - 1 := by
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; rw [mul_zero] at ht; omega
    · exact h
  obtain ⟨r, rfl⟩ : ∃ r, a = r + 2 := ⟨a - 2, by omega⟩
  have h0 : shortcutStep^[2] (89 + 1296 * k) = 3 ^ 0 * 2 ^ ((L + 2 - r) + r) * u - 1 := by
    have e : 3 ^ 0 * 2 ^ ((L + 2 - r) + r) * u = 4 * (2 ^ L * u) := by
      rw [show L + 2 - r + r = L + 2 by omega]; ring
    rw [e, ← ht]
    show shortcutStep (shortcutStep (89 + 1296 * k)) = _
    rw [T_odd (n := 89 + 1296 * k) (m := 134 + 1944 * k) (by omega) (by omega),
      T_even (n := 134 + 1944 * k) (m := 67 + 972 * k) (by omega)]
    omega
  rw [iterate_add_apply, h0, tower_iter r 0 (L + 2 - r) u hu,
    show r + 2 - 2 = 0 + r by omega, show L + 4 - (r + 2) = L + 2 - r by omega]

theorem T_one (i j u : ℕ) :
    shortcutStep (1 + 3 ^ i * 2 ^ (j + 1) * u) = 2 + 3 ^ (i + 1) * 2 ^ j * u := by
  have e1 : 3 ^ i * 2 ^ (j + 1) * u = 2 * (3 ^ i * 2 ^ j * u) := by ring
  have e2 : 3 ^ (i + 1) * 2 ^ j * u = 3 * (3 ^ i * 2 ^ j * u) := by ring
  rw [e1, e2]
  generalize 3 ^ i * 2 ^ j * u = m
  exact T_odd (by omega) (by omega)

theorem T_two (i j u : ℕ) :
    shortcutStep (2 + 3 ^ i * 2 ^ (j + 1) * u) = 1 + 3 ^ i * 2 ^ j * u := by
  have e1 : 3 ^ i * 2 ^ (j + 1) * u = 2 * (3 ^ i * 2 ^ j * u) := by ring
  rw [e1]
  generalize 3 ^ i * 2 ^ j * u = m
  exact T_even (by omega)

/-- Two steps (odd, even) of the plus-one tower. -/
theorem pair_iter (s : ℕ) : ∀ i j u : ℕ,
    shortcutStep^[2 * s] (1 + 3 ^ i * 2 ^ (j + 2 * s) * u) = 1 + 3 ^ (i + s) * 2 ^ j * u := by
  induction s with
  | zero => intro i j u; simp
  | succ s ih =>
    intro i j u
    rw [show 2 * (s + 1) = 2 * s + 1 + 1 by ring, iterate_succ_apply, iterate_succ_apply,
      show j + (2 * s + 1 + 1) = (j + 2 * s + 1) + 1 by omega, T_one i (j + 2 * s + 1) u,
      T_two (i + 1) (j + 2 * s) u, ih (i + 1) j u, show i + 1 + s = i + (s + 1) by omega]

/-- The first seven steps from B with 27 B + 2 = 256 w. -/
theorem B_seven (B w : ℕ) (h : 27 * B + 2 = 256 * w) : shortcutStep^[7] B = 2 * w + 1 := by
  show shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep B)))))) = _
  rw [T_even (n := B) (m := (128 * w - 1) / 27) (by omega),
    T_odd (n := (128 * w - 1) / 27) (m := (64 * w + 4) / 9) (by omega) (by omega),
    T_even (n := (64 * w + 4) / 9) (m := (32 * w + 2) / 9) (by omega),
    T_even (n := (32 * w + 2) / 9) (m := (16 * w + 1) / 9) (by omega),
    T_odd (n := (16 * w + 1) / 9) (m := (8 * w + 2) / 3) (by omega) (by omega),
    T_even (n := (8 * w + 2) / 3) (m := (4 * w + 1) / 3) (by omega),
    T_odd (n := (4 * w + 1) / 3) (m := 2 * w + 1) (by omega) (by omega)]

/-- Normal form of the B(k) tower: y_a = 1 for odd a, 2 for even a, o_a = a / 2. -/
theorem B_tower (k L u a : ℕ) (ht : 17 + 243 * k = 2 ^ L * u) (h7 : 7 ≤ a)
    (ha : a ≤ L + 3) :
    shortcutStep^[a] (10 + 144 * k) =
      (if a % 2 = 1 then 1 else 2) + 3 ^ (a / 2 - 3) * 2 ^ (L + 4 - a) * u := by
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 4 := ⟨L - 4, by omega⟩
  have hw : 27 * (10 + 144 * k) + 2 = 256 * (2 ^ l * u) := by
    have e : 2 ^ (l + 4) * u = 16 * (2 ^ l * u) := by ring
    rw [e] at ht
    generalize 2 ^ l * u = w at ht ⊢
    omega
  have h7' := B_seven _ _ hw
  have hB7 : shortcutStep^[7] (10 + 144 * k) = 1 + 3 ^ 0 * 2 ^ (l + 1) * u := by
    rw [h7']; ring
  obtain ⟨s, hs⟩ : ∃ s, a = 7 + 2 * s ∨ a = 8 + 2 * s := ⟨(a - 7) / 2, by omega⟩
  rcases hs with rfl | rfl
  · have e : 2 * s + 7 = 7 + 2 * s := by omega
    have hc : (2 * s + 7) % 2 = 1 := by omega
    rw [← e, iterate_add_apply, hB7, show l + 1 = (l + 1 - 2 * s) + 2 * s by omega,
      pair_iter, if_pos hc, show (2 * s + 7) / 2 - 3 = 0 + s by omega,
      show l + 4 + 4 - (2 * s + 7) = l + 1 - 2 * s by omega]
  · have e : 2 * s + 7 + 1 = 8 + 2 * s := by omega
    have hc : ¬ ((2 * s + 7 + 1) % 2 = 1) := by omega
    rw [← e, iterate_succ_apply', iterate_add_apply, hB7,
      show l + 1 = (l - 2 * s + 1) + 2 * s by omega, pair_iter, T_one, if_neg hc,
      show (2 * s + 7 + 1) / 2 - 3 = 0 + s + 1 by omega,
      show l + 4 + 4 - (2 * s + 7 + 1) = l - 2 * s by omega]

end TowerNormalForms
end CollatzConjecture
