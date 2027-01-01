import Mathlib

/-!
# Size bound for iterated finite differences

`Δ_h^0 u = u`, `Δ_h^(r+1) u i = Δ_h^r u (i+h) - Δ_h^r u i`. If `|u i| ≤ B` for all `i`
then `|Δ_h^r u i| ≤ 2^r B` (Rossi n-5f80078fa9 §3: "the ordinary size bound
`|Δ_h^r u_i| ≤ K 2^r`", with `0 ≤ u_i ≤ S - K < K`).
-/

namespace CollatzConjecture.FiniteDifferenceSize

/-- Iterated forward difference with step `h`. -/
def diff (h : ℕ) (u : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => u i
  | r + 1, i => diff h u r (i + h) - diff h u r i

theorem abs_le {h : ℕ} {u : ℕ → ℤ} {B : ℤ} (hB : ∀ i, |u i| ≤ B) :
    ∀ r i, |diff h u r i| ≤ 2 ^ r * B := by
  intro r
  induction r with
  | zero => intro i; simp [diff, hB i]
  | succ r ih =>
    intro i
    simp only [diff]
    calc |diff h u r (i + h) - diff h u r i| ≤ |diff h u r (i + h)| + |diff h u r i| :=
          abs_sub _ _
      _ ≤ 2 ^ r * B + 2 ^ r * B := add_le_add (ih _) (ih _)
      _ = 2 ^ (r + 1) * B := by ring

theorem eq_zero_of_dvd {h : ℕ} {u : ℕ → ℤ} {B : ℤ} (hB : ∀ i, |u i| ≤ B) {r i : ℕ}
    {M : ℤ} (hM : 2 ^ r * B < M) (hdvd : M ∣ diff h u r i) : diff h u r i = 0 := by
  have h1 := abs_le (h := h) hB r i
  obtain ⟨k, hk⟩ := hdvd
  by_contra hne
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hne hk
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hMpos : 0 < M := by
    have : 0 ≤ (2 : ℤ) ^ r * B := by positivity
    linarith
  have : M ≤ |diff h u r i| := by
    rw [hk, abs_mul, abs_of_pos hMpos]
    have : 1 ≤ |k| := Int.one_le_abs hk0
    nlinarith
  linarith

end CollatzConjecture.FiniteDifferenceSize
