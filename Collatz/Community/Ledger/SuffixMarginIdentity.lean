import Mathlib.Tactic

namespace CollatzConjecture.SuffixMarginIdentity

/-- Suffix count identity: total count splits as pre count plus
    suf count. -/
theorem suf_count_identity {total pre suf : ℕ}
    (h : total = pre + suf) : suf = total - pre := by
  omega

/-- Margin form: suf margin equals total margin minus pre
    margin, over integers. -/
theorem suf_margin_identity {total pre suf : ℤ}
    (h : total = pre + suf) : suf = total - pre := by
  linarith

/-- Density threshold repair: if the density bound `count k ≤ c * k`
    holds at `Kreq` and the count grows at most linearly with slope
    at most `c` thereafter, it holds for all `k ≥ Kreq`. -/
theorem density_threshold {count : ℕ → ℚ} {c : ℚ} {Kreq : ℕ}
    (hbase : count Kreq ≤ c * Kreq)
    (hstep : ∀ k, Kreq ≤ k → count (k + 1) ≤ count k + c)
    {k : ℕ} (hk : Kreq ≤ k) : count k ≤ c * k := by
  obtain ⟨d, rfl⟩ : ∃ d, k = Kreq + d := ⟨k - Kreq, by omega⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have h1 : count (Kreq + d + 1) ≤ count (Kreq + d) + c :=
      hstep (Kreq + d) (by omega)
    have h2 : count (Kreq + d) ≤ c * ((Kreq + d : ℕ) : ℚ) := ih (by omega)
    push_cast at h2
    have : Kreq + (d + 1) = Kreq + d + 1 := by ring
    rw [this]
    push_cast
    linarith

/-- Small-density form: a density bound with `c < 1` gives a strict
    margin below the trivial count for positive `k`. -/
theorem density_small_margin {count : ℕ → ℚ} {c : ℚ} (hc : c < 1)
    {k : ℕ} (hk : 0 < k) (h : count k ≤ c * k) :
    count k < k := by
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  calc count k ≤ c * k := h
    _ < 1 * k := by exact mul_lt_mul_of_pos_right hc hkq
    _ = k := one_mul _

end CollatzConjecture.SuffixMarginIdentity
