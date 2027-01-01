import Collatz.Community.Ledger.PairEscape

/-!
# PAIR escape without a cycle hypothesis

For the PAIR map of `PairEscape.lean`: if `a₀ ≥ 1` and `u₀ = b₀ - a₀ > 0`, then
`a_n → ∞`. No hypothesis on the `3x - 1` orbit of `u₀` is needed.

Proof. Comparison: `a₀ u_n ≤ u₀ a_n` for all `n` (from `2^n u_n ≤ 3^J u₀` and
`3^J a₀ ≤ 2^n a_n`). The `u`-orbit stays positive. Either it repeats a value, so it
is eventually periodic and the cycle theorem `pair_escape` applies from that time;
or it is injective, so it visits each value of `[1, M]` at most once, hence
`u_n → ∞`, and then `a_n ≥ u_n / u₀ → ∞`.
-/

namespace CollatzConjecture.PairEscape

/-- `3x - 1` maps positive integers to positive integers. -/
theorem tm_pos (u : ℤ) (hu : 0 < u) : 0 < tm u := by
  unfold tm; split_ifs <;> omega

theorem tm_iterate_pos (n : ℕ) (u : ℤ) (hu : 0 < u) : 0 < tm^[n] u := by
  induction n generalizing u with
  | zero => exact hu
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih _ (tm_pos u hu)

/-- Comparison of fibre and base: `a₀ u_n ≤ u₀ a_n` (for `a₀ ≥ 1`, `u₀ ≥ 0`). -/
theorem pair_compare (p : ℤ × ℤ) (ha : 1 ≤ p.1) (hu : 0 ≤ p.2 - p.1) (n : ℕ) :
    p.1 * tm^[n] (p.2 - p.1) ≤ (p.2 - p.1) * (step^[n] p).1 := by
  have h1 := tm_iterate_le n (p.2 - p.1)
  have h2 := (a_iterate_bound n p ha).2
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have key : 2 ^ n * (p.1 * tm^[n] (p.2 - p.1)) ≤ 2 ^ n * ((p.2 - p.1) * (step^[n] p).1) := by
    calc 2 ^ n * (p.1 * tm^[n] (p.2 - p.1)) = p.1 * (2 ^ n * tm^[n] (p.2 - p.1)) := by ring
      _ ≤ p.1 * (3 ^ oddCount n (p.2 - p.1) * (p.2 - p.1)) :=
          mul_le_mul_of_nonneg_left h1 (by omega)
      _ = (p.2 - p.1) * (3 ^ oddCount n (p.2 - p.1) * p.1) := by ring
      _ ≤ (p.2 - p.1) * (2 ^ n * (step^[n] p).1) := mul_le_mul_of_nonneg_left h2 hu
      _ = 2 ^ n * ((p.2 - p.1) * (step^[n] p).1) := by ring
  exact le_of_mul_le_mul_left key hp

/-- An injective sequence of positive integers tends to `+∞`. -/
theorem tendsto_of_injective_pos (f : ℕ → ℤ) (hf : Function.Injective f) (hpos : ∀ n, 0 < f n) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  have hfin : (f ⁻¹' Set.Icc 1 M).Finite :=
    (Set.finite_Icc (1 : ℤ) M).preimage hf.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hc
  push Not at hc
  have : n ∈ f ⁻¹' Set.Icc 1 M := ⟨by have := hpos n; omega, hc.le⟩
  have := hN this
  omega

/-- **Unconditional PAIR escape.** If `a₀ ≥ 1` and `u₀ = b₀ - a₀ > 0`, then `a_n → ∞`. -/
theorem pair_escape_all (p : ℤ × ℤ) (ha : 1 ≤ p.1) (hu : 0 < p.2 - p.1) :
    Filter.Tendsto (fun n => (step^[n] p).1) Filter.atTop Filter.atTop := by
  by_cases hinj : Function.Injective (fun n => tm^[n] (p.2 - p.1))
  · -- the base orbit never repeats, so `u_n → ∞`, and `u₀ a_n ≥ a₀ u_n ≥ u_n`
    have hT := tendsto_of_injective_pos _ hinj (fun n => tm_iterate_pos n _ hu)
    rw [Filter.tendsto_atTop_atTop] at hT ⊢
    intro M
    obtain ⟨N, hN⟩ := hT ((p.2 - p.1) * M)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    have h2 := pair_compare p ha hu.le n
    have h3 : 0 < tm^[n] (p.2 - p.1) := tm_iterate_pos n _ hu
    have h4 : (p.2 - p.1) * M ≤ (p.2 - p.1) * (step^[n] p).1 := by nlinarith
    exact le_of_mul_le_mul_left h4 hu
  · -- the base orbit repeats: it is eventually periodic, apply `pair_escape`
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    set q := step^[i] p with hq
    have hq1 : 1 ≤ q.1 := (a_iterate_bound i p ha).1
    have hqu : q.2 - q.1 = tm^[i] (p.2 - p.1) := pair_diff_iterate i p
    have hper : tm^[j - i] (q.2 - q.1) = q.2 - q.1 := by
      rw [hqu, ← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact hij.symm
    have hesc := pair_escape q hq1 (j - i) (by omega) (by rw [hqu]; exact tm_iterate_pos i _ hu) hper
    rw [← Filter.tendsto_add_atTop_iff_nat i]
    refine hesc.congr (fun n => ?_)
    simp only [hq, ← Function.iterate_add_apply]

/-- Plain unbounded form. -/
theorem pair_unbounded_all (p : ℤ × ℤ) (ha : 1 ≤ p.1) (hu : 0 < p.2 - p.1) (M : ℤ) :
    ∃ n, M ≤ (step^[n] p).1 :=
  ((pair_escape_all p ha hu).eventually (Filter.eventually_ge_atTop M)).exists

/-- The boundary case `u₀ = 0` does not escape: `a_n ≤ max a₀ 1`. -/
theorem pair_zero_bounded (a : ℤ) (n : ℕ) : (step^[n] (a, a)).1 ≤ max a 1 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hs : step (a, a) = ((a + 1) / 2, (a + 1) / 2) := by
      simp only [step]; split_ifs <;> simp <;> omega
    rw [hs]
    have := ih ((a + 1) / 2)
    have : max ((a + 1) / 2) 1 ≤ max a 1 := by omega
    linarith

end CollatzConjecture.PairEscape
