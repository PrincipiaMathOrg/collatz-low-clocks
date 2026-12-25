import Mathlib
import Collatz.Community.Ledger.SignedPrefixGate
import Collatz.Community.Ledger.TenHalvingMerger

/-!
# The 64-step block lower bound of the proof brief n-a9bd8a5d1a, section 3

`T = shortcutStep`, `J_L(x) = oddCount L x`, `W_j = D_64(T^{64 j} r) = 2 J_64(T^{64 j} r) - 64`.
If the orbit of `r ≤ 2^ρ` stays at least `16` for `64 m` steps and `T^{64 m} r ≥ 1`, then
`28 m - 24 ρ ≤ ∑_{j<m} (W_j^2 - 128) ≤ 3968 m`.

This is the inequality `28 m_n - 24 log₂ R ≤ ∑ F_nj ≤ 3968 m_n` of the brief, with
`R = 2^ρ`. Ingredients: `growth` (`2^L 16^J T^L x ≤ 49^J x` while every departure is `≥ 16`),
`drift_lower` (`3 L ≤ 5 J + 3 ρ`, from `49^3 ≤ 2^17`), `oddCount_add`, and `W^2 ≥ 20 W - 100`.
-/

namespace CollatzConjecture.BlockDriftLower

open Finset Function CollatzConjecture.SignedPrefixGate

theorem oc_succ (n x : ℕ) : oddCount (n + 1) x = oddCount n (shortcutStep x) + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [oddCount, if_pos (Nat.even_iff.mpr h)]; omega
  · rw [oddCount, if_neg (by rw [Nat.even_iff]; omega)]; omega

theorem oddCount_add : ∀ (a b x : ℕ),
    oddCount (a + b) x = oddCount a x + oddCount b (shortcutStep^[a] x)
  | 0, b, x => by simp [oddCount]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by ring, oc_succ, oddCount_add a b, oc_succ,
      iterate_succ_apply]
    ring

/-- While every departure is at least `16`: `2^L 16^J T^L x ≤ 49^J x`. -/
theorem growth : ∀ (L x : ℕ), (∀ i < L, 16 ≤ shortcutStep^[i] x) →
    2 ^ L * 16 ^ oddCount L x * shortcutStep^[L] x ≤ 49 ^ oddCount L x * x
  | 0, x, _ => by simp [oddCount]
  | L + 1, x, h => by
    have ih := growth L (shortcutStep x) (fun i hi => by
      have := h (i + 1) (by omega); rwa [iterate_succ_apply] at this)
    have h0 : 16 ≤ x := h 0 (by omega)
    rw [oc_succ, iterate_succ_apply]
    set J := oddCount L (shortcutStep x)
    set y := shortcutStep^[L] (shortcutStep x)
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · have ht : 2 * shortcutStep x = x := by rw [TenHalvingMerger.step_of_even hx]; omega
      rw [hx, add_zero, pow_succ]
      calc 2 ^ L * 2 * 16 ^ J * y = 2 * (2 ^ L * 16 ^ J * y) := by ring
        _ ≤ 2 * (49 ^ J * shortcutStep x) := Nat.mul_le_mul_left 2 ih
        _ = 49 ^ J * (2 * shortcutStep x) := by ring
        _ = 49 ^ J * x := by rw [ht]
    · have ht : 32 * shortcutStep x ≤ 49 * x := by
        rw [TenHalvingMerger.step_of_odd hx]; omega
      rw [hx, pow_succ, pow_succ, pow_succ]
      calc 2 ^ L * 2 * (16 ^ J * 16) * y = 32 * (2 ^ L * 16 ^ J * y) := by ring
        _ ≤ 32 * (49 ^ J * shortcutStep x) := Nat.mul_le_mul_left 32 ih
        _ = 49 ^ J * (32 * shortcutStep x) := by ring
        _ ≤ 49 ^ J * (49 * x) := Nat.mul_le_mul_left _ ht
        _ = 49 ^ J * 49 * x := by ring

/-- **Drift lower bound.** From `x ≤ 2^ρ`, departures `≥ 16` for `L` steps and `T^L x ≥ 1`:
`3 L ≤ 5 J_L(x) + 3 ρ`, i.e. `D_L(x) ≥ L/5 - (6/5) ρ`. -/
theorem drift_lower {L ρ x : ℕ} (hx : x ≤ 2 ^ ρ) (h16 : ∀ i < L, 16 ≤ shortcutStep^[i] x)
    (h1 : 1 ≤ shortcutStep^[L] x) : 3 * L ≤ 5 * oddCount L x + 3 * ρ := by
  set J := oddCount L x
  have g := growth L x h16
  have a : 2 ^ (L + 4 * J) ≤ 49 ^ J * 2 ^ ρ :=
    calc 2 ^ (L + 4 * J) = 2 ^ L * 16 ^ J * 1 := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ L * 16 ^ J * shortcutStep^[L] x := Nat.mul_le_mul_left _ h1
      _ ≤ 49 ^ J * x := g
      _ ≤ 49 ^ J * 2 ^ ρ := Nat.mul_le_mul_left _ hx
  have b : 2 ^ (3 * (L + 4 * J)) ≤ 2 ^ (17 * J + 3 * ρ) :=
    calc 2 ^ (3 * (L + 4 * J)) = (2 ^ (L + 4 * J)) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ (49 ^ J * 2 ^ ρ) ^ 3 := Nat.pow_le_pow_left a 3
      _ = (49 ^ 3) ^ J * 2 ^ (3 * ρ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm J 3, pow_mul, mul_comm ρ 3]
      _ ≤ (2 ^ 17) ^ J * 2 ^ (3 * ρ) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) J)
      _ = 2 ^ (17 * J + 3 * ρ) := by rw [← pow_mul, ← pow_add]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp b
  omega

theorem oddCount_blocks (r : ℕ) : ∀ m : ℕ,
    oddCount (64 * m) r = ∑ j ∈ range m, oddCount 64 (shortcutStep^[64 * j] r)
  | 0 => by simp [oddCount]
  | m + 1 => by
    rw [show 64 * (m + 1) = 64 * m + 64 by ring, oddCount_add, oddCount_blocks r m,
      sum_range_succ]

theorem sum_lin (W : ℕ → ℤ) : ∀ m : ℕ,
    ∑ j ∈ range m, (20 * W j - 228) = 20 * ∑ j ∈ range m, W j - 228 * m
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ, sum_range_succ, sum_lin W m]; push_cast; ring

theorem sum_const' : ∀ m : ℕ, ∑ _j ∈ range m, (3968 : ℤ) = 3968 * m
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ, sum_const' m]; push_cast; ring

theorem sum_affine (f : ℕ → ℕ) : ∀ m : ℕ,
    ∑ j ∈ range m, (2 * (f j : ℤ) - 64) = 2 * ((∑ j ∈ range m, f j : ℕ) : ℤ) - 64 * m
  | 0 => by simp
  | m + 1 => by rw [sum_range_succ, sum_affine f m, sum_range_succ]; push_cast; ring

/-- `W_j = D_64(T^{64 j} r)`. -/
def blockW (r j : ℕ) : ℤ := 2 * (oddCount 64 (shortcutStep^[64 * j] r) : ℤ) - 64

/-- **Block bounds of n-a9bd8a5d1a §3.** `28 m - 24 ρ ≤ ∑_{j<m} (W_j^2 - 128) ≤ 3968 m`
for `r ≤ 2^ρ`, every departure `≥ 16` through `64 m` steps and `T^{64 m} r ≥ 1`. -/
theorem block_bounds {r m ρ : ℕ} (hr : r ≤ 2 ^ ρ)
    (h16 : ∀ i < 64 * m, 16 ≤ shortcutStep^[i] r) (h1 : 1 ≤ shortcutStep^[64 * m] r) :
    28 * (m : ℤ) - 24 * (ρ : ℤ) ≤ ∑ j ∈ range m, (blockW r j ^ 2 - 128) ∧
      ∑ j ∈ range m, (blockW r j ^ 2 - 128) ≤ 3968 * (m : ℤ) := by
  have hb : ∀ j, -64 ≤ blockW r j ∧ blockW r j ≤ 64 := by
    intro j
    have := oddCount_le 64 (shortcutStep^[64 * j] r)
    unfold blockW; constructor <;> omega
  have dl := drift_lower hr h16 h1
  rw [oddCount_blocks] at dl
  have hsum : ∑ j ∈ range m, blockW r j =
      2 * ((∑ j ∈ range m, oddCount 64 (shortcutStep^[64 * j] r) : ℕ) : ℤ) - 64 * m := by
    unfold blockW; exact sum_affine _ m
  generalize (∑ j ∈ range m, oddCount 64 (shortcutStep^[64 * j] r)) = S at dl hsum
  have d2 : 192 * m ≤ 5 * S + 3 * ρ := by omega
  have dlz : (192 * m : ℤ) ≤ 5 * (S : ℤ) + 3 * ρ := by exact_mod_cast d2
  have lo : ∑ j ∈ range m, (20 * blockW r j - 228) ≤ ∑ j ∈ range m, (blockW r j ^ 2 - 128) :=
    sum_le_sum fun j _ => by nlinarith [sq_nonneg (blockW r j - 10)]
  have hi : ∑ j ∈ range m, (blockW r j ^ 2 - 128) ≤ ∑ _j ∈ range m, (3968 : ℤ) :=
    sum_le_sum fun j _ => by nlinarith [hb j]
  rw [sum_lin, hsum] at lo
  rw [sum_const'] at hi
  exact ⟨by linarith, hi⟩

end CollatzConjecture.BlockDriftLower
