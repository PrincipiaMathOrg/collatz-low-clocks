import Collatz.Community.Ledger.CaseBSlopeExplicit
import Mathlib.Tactic

/-!
# Case B budget ⇒ slope side conditions

Pure arithmetic: the Case B budgets (`o ≤ N + 4`, `o ≤ N + 5`,
`o ≤ N + r + 6`) together with `B ≥ 2^(4N+100)` and `K ≤ 2^18`
(`K = 196609 = 3 * 2^16 + 1`) imply the side conditions of
`CaseBSlopeExplicit.slope_zero / slope_one / slope_run`.
-/

namespace CollatzConjecture.CaseBSlopeBudget

theorem four_pow_eq (n : ℕ) : (4 : ℕ) ^ n = 2 ^ (2 * n) := by
  rw [pow_mul]; norm_num

/-- `2^r 3^o 2^M ≤ 2^o 3^r 3^M` whenever `o ≤ M + r`
(i.e. `(3/2)^(o - r) ≤ (3/2)^M`). -/
theorem ratio {o r M : ℕ} (h : o ≤ M + r) :
    2 ^ r * 3 ^ o * 2 ^ M ≤ 2 ^ o * 3 ^ r * 3 ^ M := by
  rcases Nat.le_total o r with hor | hor
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hor
    have h1 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
    have h2 : 2 ^ M ≤ 3 ^ M := Nat.pow_le_pow_left (by norm_num) M
    calc 2 ^ (o + d) * 3 ^ o * 2 ^ M = (2 ^ o * 3 ^ o) * (2 ^ d * 2 ^ M) := by ring
      _ ≤ (2 ^ o * 3 ^ o) * (3 ^ d * 3 ^ M) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ = 2 ^ o * 3 ^ (o + d) * 3 ^ M := by ring
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hor
    obtain ⟨e, rfl⟩ : ∃ e, M = d + e := ⟨M - d, by omega⟩
    have h1 : 2 ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
    calc 2 ^ r * 3 ^ (r + d) * 2 ^ (d + e)
        = (2 ^ r * 3 ^ r * 3 ^ d * 2 ^ d) * 2 ^ e := by ring
      _ ≤ (2 ^ r * 3 ^ r * 3 ^ d * 2 ^ d) * 3 ^ e := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (r + d) * 3 ^ r * 3 ^ (d + e) := by ring

/-- Side condition of `slope_zero` from the class-0 budget `o ≤ N + 4`. -/
theorem side_zero {N o B K : ℕ} (ho : o ≤ N + 4) (hK0 : 0 < K) (hK : K ≤ 2 ^ 18)
    (hB : 2 ^ (4 * N + 100) ≤ B) :
    3 ^ o * K ≤ 2 ^ o * (B + 8 * K - 1) := by
  have a1 : 3 ^ o ≤ 4 ^ (N + 4) :=
    (Nat.pow_le_pow_left (by norm_num) o).trans (Nat.pow_le_pow_right (by norm_num) ho)
  have a2 : 4 ^ (N + 4) * 2 ^ 18 = 2 ^ (2 * N + 26) := by
    rw [four_pow_eq, ← pow_add]; congr 1 <;> omega
  have a3 : 2 ^ (2 * N + 26) ≤ 2 ^ (4 * N + 100) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have a4 : 1 ≤ 2 ^ o := Nat.one_le_two_pow
  calc 3 ^ o * K ≤ 4 ^ (N + 4) * 2 ^ 18 := Nat.mul_le_mul a1 hK
    _ ≤ B := by rw [a2]; exact a3.trans hB
    _ ≤ B + 8 * K - 1 := by omega
    _ = 1 * (B + 8 * K - 1) := (one_mul _).symm
    _ ≤ 2 ^ o * (B + 8 * K - 1) := Nat.mul_le_mul_right _ a4

/-- Side condition of `slope_one` from the class-1 budget `o ≤ N + 5`. -/
theorem side_one {N o B K : ℕ} (ho : o ≤ N + 5) (hK0 : 0 < K) (hK : K ≤ 2 ^ 18)
    (hB : 2 ^ (4 * N + 100) ≤ B) :
    2 * 3 ^ o * K ≤ 2 ^ o * (B + 25 * K - 1) := by
  have a1 : 3 ^ o ≤ 4 ^ (N + 5) :=
    (Nat.pow_le_pow_left (by norm_num) o).trans (Nat.pow_le_pow_right (by norm_num) ho)
  have a2 : 2 * (4 ^ (N + 5) * 2 ^ 18) = 2 ^ (2 * N + 29) := by
    rw [four_pow_eq, ← pow_add, ← pow_succ']; congr 1 <;> omega
  have a3 : 2 ^ (2 * N + 29) ≤ 2 ^ (4 * N + 100) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have a4 : 1 ≤ 2 ^ o := Nat.one_le_two_pow
  calc 2 * 3 ^ o * K = 2 * (3 ^ o * K) := by ring
    _ ≤ 2 * (4 ^ (N + 5) * 2 ^ 18) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a1 hK)
    _ ≤ B := by rw [a2]; exact a3.trans hB
    _ ≤ B + 25 * K - 1 := by omega
    _ = 1 * (B + 25 * K - 1) := (one_mul _).symm
    _ ≤ 2 ^ o * (B + 25 * K - 1) := Nat.mul_le_mul_right _ a4

/-- Side condition of `slope_run` from the class-`3+r` budget
`o ≤ N + r + 6`; uniform in `r`. -/
theorem side_run {N o r B K : ℕ} (ho : o ≤ N + r + 6) (hK0 : 0 < K) (hK : K ≤ 2 ^ 18)
    (hB : 2 ^ (4 * N + 100) ≤ B) :
    8 * 2 ^ r * 3 ^ o * K + 8 * 2 ^ r * 2 ^ o * K
      ≤ 2 ^ o * 3 ^ r * (B + 81 * K - 1) := by
  have hr := ratio (o := o) (r := r) (M := N + 6) (by omega)
  have h23 : 2 ^ o ≤ 3 ^ o := Nat.pow_le_pow_left (by norm_num) o
  have hK3 : 16 * K * 3 ^ (N + 6) ≤ 2 ^ (N + 6) * B := by
    have a1 : 3 ^ (N + 6) ≤ 4 ^ (N + 6) := Nat.pow_le_pow_left (by norm_num) _
    have a2 : 16 * (2 ^ 18 * 4 ^ (N + 6)) = 2 ^ (2 * N + 34) := by
      rw [four_pow_eq, ← pow_add,
        show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      congr 1 <;> omega
    have a3 : 2 ^ (2 * N + 34) ≤ 2 ^ (N + 6) * 2 ^ (4 * N + 100) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 16 * K * 3 ^ (N + 6) = 16 * (K * 3 ^ (N + 6)) := by ring
      _ ≤ 16 * (2 ^ 18 * 4 ^ (N + 6)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hK a1)
      _ ≤ 2 ^ (N + 6) * 2 ^ (4 * N + 100) := by rw [a2]; exact a3
      _ ≤ 2 ^ (N + 6) * B := Nat.mul_le_mul_left _ hB
  have main : (8 * 2 ^ r * 3 ^ o * K + 8 * 2 ^ r * 2 ^ o * K) * 2 ^ (N + 6)
      ≤ (2 ^ o * 3 ^ r * B) * 2 ^ (N + 6) := by
    have s1 : 8 * 2 ^ r * 2 ^ o * K ≤ 8 * 2 ^ r * 3 ^ o * K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h23)
    calc (8 * 2 ^ r * 3 ^ o * K + 8 * 2 ^ r * 2 ^ o * K) * 2 ^ (N + 6)
        ≤ (8 * 2 ^ r * 3 ^ o * K + 8 * 2 ^ r * 3 ^ o * K) * 2 ^ (N + 6) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add_left s1 _)
      _ = 16 * K * (2 ^ r * 3 ^ o * 2 ^ (N + 6)) := by ring
      _ ≤ 16 * K * (2 ^ o * 3 ^ r * 3 ^ (N + 6)) := Nat.mul_le_mul_left _ hr
      _ = 2 ^ o * 3 ^ r * (16 * K * 3 ^ (N + 6)) := by ring
      _ ≤ 2 ^ o * 3 ^ r * (2 ^ (N + 6) * B) := Nat.mul_le_mul_left _ hK3
      _ = (2 ^ o * 3 ^ r * B) * 2 ^ (N + 6) := by ring
  have h1 := Nat.le_of_mul_le_mul_right main (by positivity)
  calc _ ≤ 2 ^ o * 3 ^ r * B := h1
    _ ≤ 2 ^ o * 3 ^ r * (B + 81 * K - 1) := Nat.mul_le_mul_left _ (by omega)

/-! ## Slope lemmas from the Case B budget alone -/

/-- Class `i = 0`: profitability `K * y < B` and budget `o ≤ N + 4` give
`P₀ m o`. -/
theorem slope_zero_budget {m y B K N : ℕ}
    (hpath : shortcutStep^[m] y = 9 * B - 1) (hK0 : 0 < K) (hK : K ≤ 2 ^ 18)
    (hy : K * y < B) (ho : shortcutOddCount m y ≤ N + 4)
    (hB : 2 ^ (4 * N + 100) ≤ B) :
    (9 * K - 1) * 2 ^ m ≤ 3 ^ shortcutOddCount m y :=
  CaseBSlopeExplicit.slope_zero hpath hK0 hy (side_zero ho hK0 hK hB)

/-- Class `i = 1`: budget `o ≤ N + 5`. -/
theorem slope_one_budget {m y X B K N : ℕ}
    (hpath : shortcutStep^[m] y = X) (hX : 2 * (X + 1) = 27 * B)
    (hK0 : 0 < K) (hK : K ≤ 2 ^ 18)
    (hy : K * y < B) (ho : shortcutOddCount m y ≤ N + 5)
    (hB : 2 ^ (4 * N + 100) ≤ B) :
    (27 * K - 1) * 2 ^ m ≤ 2 * 3 ^ shortcutOddCount m y :=
  CaseBSlopeExplicit.slope_one hpath hX hK0 hy (side_one ho hK0 hK hB)

/-- Class `i = 3 + r`: budget `o ≤ N + r + 6`. -/
theorem slope_run_budget {m y X B K N r : ℕ}
    (hpath : shortcutStep^[m] y = X)
    (hX : 81 * 3 ^ r * B ≤ 8 * 2 ^ r * (X + 1))
    (hK0 : 0 < K) (hK : K ≤ 2 ^ 18)
    (hy : K * y < B) (ho : shortcutOddCount m y ≤ N + r + 6)
    (hB : 2 ^ (4 * N + 100) ≤ B) :
    (81 * K - 1) * 3 ^ r * 2 ^ m ≤ 8 * 2 ^ r * 3 ^ shortcutOddCount m y :=
  CaseBSlopeExplicit.slope_run hpath hX hK0 hy (side_run ho hK0 hK hB)

end CollatzConjecture.CaseBSlopeBudget
