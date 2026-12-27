import Mathlib
import Collatz.Ledger.BasinDensityBridge
import Collatz.Community.Ledger.TerrasScaled
import Collatz.Community.Ledger.KorecDensity

/-! # Terras and Korec as density-one statements

`TerrasScaled.density_zero_mul` and `KorecDensity.density_zero` say that an exceptional set of
starts `n < N` has density `0`. Here they are restated in the ledger's standard form, as
`positiveStartsFraction P → 1` for the good property `P`:

* `terras_density_one` (Terras 1976, Everett 1977): almost every start has a finite stopping
  time, `∃ k, T^k n < n`; `terras_scaled_density_one` is the same with `M · T^k n < n`.
* `korec_density_one` (Korec 1994, Theorem 1): for `c > log 3 / log 4`, almost every start has
  an iterate below `n^c`; `korec_density_one_collatz` is the same for `collatzStep`.

The bridge `tendsto_one_of_bad_subset` is general: if the starts `n < N` failing `P` lie in a
finite set `f N` with `|f N| / N → 0`, then `positiveStartsFraction P → 1`.
-/

namespace CollatzConjecture.DensityOneForms

open CollatzConjecture Finset Filter Topology

/-- If every `n < N + 1` failing `P` lies in `f (N + 1)`, then the starts `j + 1 ≤ N` with `P`
together with `f (N + 1)` number at least `N`. -/
theorem card_ge (P : ℕ → Prop) (f : ℕ → Finset ℕ)
    (hsub : ∀ N n, n < N → ¬ P n → n ∈ f N) (N : ℕ) (s : Finset ℕ)
    (hs : ∀ j, j ∈ s ↔ j < N ∧ P (j + 1)) :
    N ≤ s.card + (f (N + 1)).card := by
  have hcov : range N ⊆ s ∪ (f (N + 1)).image (fun n => n - 1) := by
    intro j hj
    have hjN : j < N := mem_range.1 hj
    by_cases hP : P (j + 1)
    · exact mem_union_left _ ((hs j).2 ⟨hjN, hP⟩)
    · exact mem_union_right _
        (mem_image.2 ⟨j + 1, hsub (N + 1) (j + 1) (by omega) hP, by simp⟩)
  calc N = (range N).card := (card_range N).symm
    _ ≤ (s ∪ (f (N + 1)).image (fun n => n - 1)).card := card_le_card hcov
    _ ≤ s.card + ((f (N + 1)).image (fun n => n - 1)).card := card_union_le _ _
    _ ≤ s.card + (f (N + 1)).card := Nat.add_le_add_left card_image_le _

/-- A proportion of starts is at most `1`. -/
theorem positiveStartsFraction_le_one (P : ℕ → Prop) (N : ℕ) :
    positiveStartsFraction P N ≤ 1 := by
  have key : ∀ s : Finset ℕ, (∀ j, j ∈ s ↔ j < N ∧ P (j + 1)) → (s.card : ℝ) / N ≤ 1 := by
    intro s hs
    have hc : s.card ≤ N :=
      calc s.card ≤ (range N).card := card_le_card fun j hj => mem_range.2 ((hs j).1 hj).1
        _ = N := card_range N
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0
      simp
    · have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hpos
      rw [div_le_iff₀ hNr, one_mul]
      exact_mod_cast hc
  unfold positiveStartsFraction
  exact key _ (fun j => by simp)

/-- The proportion of starts with `P` is at least `1 - 2 |f (N + 1)| / (N + 1)`. -/
theorem positiveStartsFraction_ge (P : ℕ → Prop) (f : ℕ → Finset ℕ)
    (hsub : ∀ N n, n < N → ¬ P n → n ∈ f N) (N : ℕ) (hN : 1 ≤ N) :
    1 - 2 * (((f (N + 1)).card : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ positiveStartsFraction P N := by
  have key : ∀ s : Finset ℕ, (∀ j, j ∈ s ↔ j < N ∧ P (j + 1)) →
      1 - 2 * (((f (N + 1)).card : ℝ) / ((N + 1 : ℕ) : ℝ)) ≤ (s.card : ℝ) / N := by
    intro s hs
    have hc : (N : ℝ) ≤ (s.card : ℝ) + ((f (N + 1)).card : ℝ) := by
      exact_mod_cast card_ge P f hsub N s hs
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hN1 : (N : ℝ) + 1 ≠ 0 := by linarith
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_num
    rw [le_div_iff₀ hN0, hcast]
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℝ, ((f (N + 1)).card : ℝ) / ((N : ℝ) + 1) = q ∧
        q * ((N : ℝ) + 1) = ((f (N + 1)).card : ℝ) :=
      ⟨_, rfl, by first | exact div_mul_cancel₀ _ hN1 | field_simp⟩
    have hq0 : 0 ≤ q := by
      rw [← hq1]
      exact div_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [hq1]
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 hNr)]
  unfold positiveStartsFraction
  exact key _ (fun j => by simp)

/-- **Bridge.** If the starts `n < N` failing `P` lie in `f N` and `|f N| / N → 0`, then the
proportion of positive starts with `P` tends to `1`. -/
theorem tendsto_one_of_bad_subset (P : ℕ → Prop) (f : ℕ → Finset ℕ)
    (hf : Tendsto (fun N : ℕ => ((f N).card : ℝ) / N) atTop (𝓝 0))
    (hsub : ∀ N n, n < N → ¬ P n → n ∈ f N) :
    Tendsto (positiveStartsFraction P) atTop (𝓝 1) := by
  have hshift : Tendsto (fun N : ℕ => ((f (N + 1)).card : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (f := fun N : ℕ => ((f N).card : ℝ) / N) 1).2 hf
  have hlow : Tendsto (fun N : ℕ => 1 - 2 * (((f (N + 1)).card : ℝ) / ((N + 1 : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have h := (hshift.const_mul 2).const_sub 1
    have e : (1 : ℝ) - 2 * 0 = 1 := by norm_num
    rw [e] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact positiveStartsFraction_ge P f hsub N hN
  · exact Filter.Eventually.of_forall fun N => positiveStartsFraction_le_one P N

/-- **Terras, scaled.** For every `M`, the starts `n` with an iterate `M · T^k n < n` have
natural density one. -/
theorem terras_scaled_density_one (M : ℕ) :
    Tendsto (positiveStartsFraction fun n => ∃ k, M * shortcutStep^[k] n < n)
      atTop (𝓝 1) := by
  refine tendsto_one_of_bad_subset _ _ (TerrasScaled.density_zero_mul M) ?_
  intro N n hn hP
  classical
  refine mem_filter.2 ⟨mem_range.2 hn, fun j => ?_⟩
  by_contra hlt
  exact hP ⟨j, not_le.1 hlt⟩

/-- **Terras 1976 / Everett 1977.** The starts with a finite stopping time, `∃ k, T^k n < n`,
have natural density one. -/
theorem terras_density_one :
    Tendsto (positiveStartsFraction fun n => ∃ k, shortcutStep^[k] n < n) atTop (𝓝 1) := by
  simpa only [one_mul] using terras_scaled_density_one 1

/-- **Korec 1994, Theorem 1.** For every `c > log 3 / log 4`, the starts `n` with a shortcut
iterate below `n^c` have natural density one. -/
theorem korec_density_one (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    Tendsto
      (positiveStartsFraction fun n => ∃ k, ((shortcutStep^[k] n : ℕ) : ℝ) < (n : ℝ) ^ c)
      atTop (𝓝 1) := by
  refine tendsto_one_of_bad_subset _ _ (KorecDensity.density_zero c hc) ?_
  intro N n hn hP
  classical
  refine mem_filter.2 ⟨mem_range.2 hn, fun j => ?_⟩
  by_contra hlt
  exact hP ⟨j, not_le.1 hlt⟩

/-- **Korec's theorem for `collatzStep`.** For every `c > log 3 / log 4`, the starts `n` with a
Collatz iterate below `n^c` have natural density one. -/
theorem korec_density_one_collatz (c : ℝ) (hc : Real.log 3 / Real.log 4 < c) :
    Tendsto
      (positiveStartsFraction fun n => ∃ k, ((collatzStep^[k] n : ℕ) : ℝ) < (n : ℝ) ^ c)
      atTop (𝓝 1) := by
  refine tendsto_one_of_bad_subset _ _ (KorecDensity.density_zero_collatz c hc) ?_
  intro N n hn hP
  classical
  refine mem_filter.2 ⟨mem_range.2 hn, fun j => ?_⟩
  by_contra hlt
  exact hP ⟨j, not_le.1 hlt⟩

end CollatzConjecture.DensityOneForms
