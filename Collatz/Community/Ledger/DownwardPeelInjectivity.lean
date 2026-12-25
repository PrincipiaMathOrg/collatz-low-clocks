import Mathlib.Tactic

/-!
# Downward peel injectivity, abstract general k

Abstract chain algebra: odd positive `b 0, ..., b k` with
`b i + 3^(i-1) = 2^(g i) * b (i-1)` for `1 <= i <= k`
(equivalently `g i = v2 (b i + 3^(i-1))` and
`b (i-1) = (b i + 3^(i-1)) / 2^(g i)`, since `b (i-1)` is odd).
Then `b k` determines every `b i` and `g i` by forced downward peel,
and conversely `b 0` together with the word `g` determines `b k`.
No census numbers and no Collatz-orbit identification are claimed;
window transfer and both open steps remain unproved.
-/

namespace DownwardPeelInjectivity

/-- Unique factorisation of a positive integer as `2^g * odd`. -/
theorem pow_two_mul_odd_unique {g h x y : ℕ} (hx : Odd x) (hy : Odd y)
    (heq : 2 ^ g * x = 2 ^ h * y) : g = h ∧ x = y := by
  rcases le_total g h with hle | hle
  · obtain ⟨d, rfl⟩ : ∃ d, h = g + d := ⟨h - g, by omega⟩
    rw [pow_add] at heq
    have hxy : x = 2 ^ d * y := by
      have h2 : 2 ^ g * x = 2 ^ g * (2 ^ d * y) := by
        rw [heq]; ring
      exact Nat.mul_left_cancel (pow_pos (by norm_num : (0:ℕ) < 2) g) h2
    have hd : d = 0 := by
      by_contra hd
      have h2dvd : 2 ∣ x := by
        rw [hxy]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 hd) y
      obtain ⟨m, hm⟩ := h2dvd
      obtain ⟨k, hk⟩ := hx
      omega
    subst hd
    simp at hxy
    exact ⟨rfl, hxy⟩
  · obtain ⟨d, rfl⟩ : ∃ d, g = h + d := ⟨g - h, by omega⟩
    rw [pow_add] at heq
    have hyx : y = 2 ^ d * x := by
      have h2 : 2 ^ h * y = 2 ^ h * (2 ^ d * x) := by
        rw [← heq]; ring
      exact Nat.mul_left_cancel (pow_pos (by norm_num : (0:ℕ) < 2) h) h2
    have hd : d = 0 := by
      by_contra hd
      have h2dvd : 2 ∣ y := by
        rw [hyx]
        exact Dvd.dvd.mul_right (dvd_pow_self 2 hd) x
      obtain ⟨m, hm⟩ := h2dvd
      obtain ⟨k, hk⟩ := hy
      omega
    subst hd
    simp at hyx
    exact ⟨rfl, hyx.symm⟩

/-- A peel chain of length `k`: odd entries and the slot relation. -/
structure Chain (k : ℕ) where
  b : ℕ → ℕ
  g : ℕ → ℕ
  odd_b : ∀ i, i ≤ k → Odd (b i)
  pos_b : ∀ i, i ≤ k → 0 < b i
  slot : ∀ i, 1 ≤ i → i ≤ k → b i + 3 ^ (i - 1) = 2 ^ (g i) * b (i - 1)

/-- Peel division formula at each step. -/
theorem Chain.peel {k : ℕ} (c : Chain k) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (c.b i + 3 ^ (i - 1)) / 2 ^ (c.g i) = c.b (i - 1) := by
  rw [c.slot i hi1 hik]
  exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num : (0:ℕ) < 2) _)

/-- One downward step is forced: equal `b i` gives equal `g i` and `b (i-1)`. -/
theorem Chain.step_unique {k : ℕ} (c c' : Chain k) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) (hbi : c.b i = c'.b i) :
    c.g i = c'.g i ∧ c.b (i - 1) = c'.b (i - 1) := by
  have heq : 2 ^ (c.g i) * c.b (i - 1) = 2 ^ (c'.g i) * c'.b (i - 1) := by
    rw [← c.slot i hi1 hik, ← c'.slot i hi1 hik, hbi]
  exact pow_two_mul_odd_unique
    (c.odd_b (i - 1) (by omega)) (c'.odd_b (i - 1) (by omega)) heq

/-- Downward peel injectivity: `b k` determines every `b i` (`i <= k`)
and every word entry `g i` (`1 <= i <= k`). -/
theorem Chain.downward_unique {k : ℕ} (c c' : Chain k)
    (hk : c.b k = c'.b k) :
    (∀ i, i ≤ k → c.b i = c'.b i) ∧
    (∀ i, 1 ≤ i → i ≤ k → c.g i = c'.g i) := by
  have key : ∀ d, d ≤ k → c.b (k - d) = c'.b (k - d) := by
    intro d
    induction d with
    | zero => intro _; simpa using hk
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hi1 : 1 ≤ k - d := by omega
      have hik : k - d ≤ k := by omega
      have hstep := c.step_unique c' hi1 hik hprev
      have hidx : k - (d + 1) = (k - d) - 1 := by omega
      rw [hidx]
      exact hstep.2
  constructor
  · intro i hi
    have h := key (k - i) (by omega)
    rwa [Nat.sub_sub_self hi] at h
  · intro i hi1 hik
    have hbi : c.b i = c'.b i := by
      have h := key (k - i) (by omega)
      rwa [Nat.sub_sub_self hik] at h
    exact (c.step_unique c' hi1 hik hbi).1

/-- Conversely `b 0` and the word determine `b k` (slot identity upward). -/
theorem Chain.upward_unique {k : ℕ} (c c' : Chain k)
    (h0 : c.b 0 = c'.b 0)
    (hg : ∀ i, 1 ≤ i → i ≤ k → c.g i = c'.g i) :
    ∀ i, i ≤ k → c.b i = c'.b i := by
  intro i
  induction i with
  | zero => intro _; exact h0
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hslot := c.slot (i + 1) (by omega) hi
    have hslot' := c'.slot (i + 1) (by omega) hi
    have hgi := hg (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel] at hslot hslot'
    rw [← hgi, ← hprev] at hslot'
    omega

/-- Integer slot form: `b i = 2^(g i) * b (i-1) - 3^(i-1)`. -/
theorem Chain.slot_int {k : ℕ} (c : Chain k) {i : ℕ}
    (hi1 : 1 ≤ i) (hik : i ≤ k) :
    (c.b i : ℤ) = 2 ^ (c.g i) * (c.b (i - 1) : ℤ) - 3 ^ (i - 1) := by
  have h := c.slot i hi1 hik
  have h2 : (c.b i : ℤ) + 3 ^ (i - 1) = 2 ^ (c.g i) * (c.b (i - 1) : ℤ) := by
    exact_mod_cast h
  linarith

end DownwardPeelInjectivity
