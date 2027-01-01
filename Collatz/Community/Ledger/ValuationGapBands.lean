import Mathlib

/-!
# Valuation gaps and bands (effsep, Theorem S, step 7)

Elementary core of step 7 of Theorem S in `notes/swarm/effsep.md`.

* (A) `min_val_attained_twice`: if `Σ_{i ∈ s} f i = 0` over `ℤ` and some term is nonzero,
  the minimal `p`-adic valuation of the nonzero terms is attained at two distinct indices.
* (B) `exists_gap_eq`: if `Σ c_i x_i = 0`, `c ≠ 0` on `s`, and all `x_i ≠ 0`, then for some
  `l < l'` in the support of `c`, `v(x_{l'}) − v(x_l) = v(c_l) − v(c_{l'})`.
  `gap_mem_gapSet`: this gap lies in the finite set `gapSet p s c` of at most `C(|s|, 2)`
  integers determined by `c` alone (`card_gapSet_le`).
  `sum_ne_zero_of_disjoint`: if every gap of `x` lies in a window `W` and `gapSet p s c` misses
  `W`, then `Σ c_i x_i ≠ 0` (the whole hyperplane `c^⊥` is excluded at once).
* (C) `band_of_window`: `ε m < g ≤ (2C+1) m` implies `g/(2C+1) ≤ m < g/ε`.
  `bad_scale_mem_bands`: a scale `m` at which some `g ∈ 𝔅` lies in `(εm, (2C+1)m]`
  lies in `⋃_{g ∈ 𝔅} [g/(2C+1), g/ε)`.
-/

namespace CollatzConjecture.Ledger.ValuationGapBands

open Finset

/-! ## (A) The ultrametric lemma -/

/-- If `D` divides every term except `f i` and the sum vanishes, then `D` divides `f i`. -/
theorem dvd_of_sum_eq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ)
    (hsum : ∑ k ∈ s, f k = 0) {i : ι} (hi : i ∈ s) {D : ℤ}
    (hD : ∀ k ∈ s, k ≠ i → D ∣ f k) : D ∣ f i := by
  have h := Finset.add_sum_erase s f hi
  rw [hsum] at h
  have hrest : D ∣ ∑ k ∈ s.erase i, f k :=
    Finset.dvd_sum fun k hk => hD k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk)
  have : f i = -∑ k ∈ s.erase i, f k := by linarith
  rw [this]; exact (dvd_neg).2 hrest

/-- **Ultrametric lemma (A).** For a vanishing integer sum with at least one nonzero term,
the minimal `p`-adic valuation over the nonzero terms is attained at two distinct indices. -/
theorem min_val_attained_twice {ι : Type*} [DecidableEq ι] (p : ℕ) [hp : Fact p.Prime]
    (s : Finset ι) (f : ι → ℤ) (hsum : ∑ k ∈ s, f k = 0) (hne : ∃ k ∈ s, f k ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i ≠ 0 ∧ f j ≠ 0 ∧
      padicValInt p (f i) = padicValInt p (f j) ∧
      ∀ k ∈ s, f k ≠ 0 → padicValInt p (f i) ≤ padicValInt p (f k) := by
  classical
  set t := s.filter (fun k => f k ≠ 0) with ht
  have htne : t.Nonempty := by
    obtain ⟨k, hk, hfk⟩ := hne
    exact ⟨k, Finset.mem_filter.2 ⟨hk, hfk⟩⟩
  obtain ⟨i, hit, hmin⟩ := t.exists_min_image (fun k => padicValInt p (f k)) htne
  rw [Finset.mem_filter] at hit
  have hmin' : ∀ k ∈ s, f k ≠ 0 → padicValInt p (f i) ≤ padicValInt p (f k) :=
    fun k hk hfk => hmin k (Finset.mem_filter.2 ⟨hk, hfk⟩)
  have hj : ∃ j ∈ s, j ≠ i ∧ f j ≠ 0 ∧ padicValInt p (f i) = padicValInt p (f j) := by
    by_contra hcon
    -- every other term is divisible by p^(μ+1)
    have hD : ∀ k ∈ s, k ≠ i → ((p : ℤ) ^ (padicValInt p (f i) + 1)) ∣ f k := by
      intro k hk hki
      rw [padicValInt_dvd_iff]
      by_cases hfk : f k = 0
      · exact Or.inl hfk
      · right
        have h1 := hmin' k hk hfk
        have h2 : padicValInt p (f i) ≠ padicValInt p (f k) :=
          fun heq => hcon ⟨k, hk, hki, hfk, heq⟩
        omega
    have hdi := dvd_of_sum_eq_zero s f hsum hit.1 hD
    rw [padicValInt_dvd_iff] at hdi
    rcases hdi with h | h
    · exact hit.2 h
    · omega
  obtain ⟨j, hj, hji, hfj, heq⟩ := hj
  exact ⟨i, hit.1, j, hj, Ne.symm hji, hit.2, hfj, heq, hmin'⟩

/-! ## (B) One normal vector gives one valuation gap -/

/-- **(B), pair form.** If `Σ_{l ∈ s} c_l x_l = 0`, `c` is not identically zero on `s`, and
all `x_l ≠ 0` on `s`, then there are `l < l'` in `s` with `c_l ≠ 0 ≠ c_{l'}` and
`v(x_{l'}) − v(x_l) = v(c_l) − v(c_{l'})`. -/
theorem exists_gap_eq {ι : Type*} [LinearOrder ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (c x : ι → ℤ) (hsum : ∑ l ∈ s, c l * x l = 0)
    (hc : ∃ l ∈ s, c l ≠ 0) (hx : ∀ l ∈ s, x l ≠ 0) :
    ∃ l ∈ s, ∃ l' ∈ s, l < l' ∧ c l ≠ 0 ∧ c l' ≠ 0 ∧
      (padicValInt p (x l') : ℤ) - padicValInt p (x l) =
        (padicValInt p (c l) : ℤ) - padicValInt p (c l') := by
  classical
  have hne : ∃ k ∈ s, c k * x k ≠ 0 := by
    obtain ⟨l, hl, hcl⟩ := hc
    exact ⟨l, hl, mul_ne_zero hcl (hx l hl)⟩
  obtain ⟨i, hi, j, hj, hij, hfi, hfj, heq, -⟩ :=
    min_val_attained_twice p s (fun l => c l * x l) hsum hne
  have hci : c i ≠ 0 := left_ne_zero_of_mul hfi
  have hcj : c j ≠ 0 := left_ne_zero_of_mul hfj
  rw [padicValInt.mul hci (hx i hi), padicValInt.mul hcj (hx j hj)] at heq
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, hi, j, hj, h, hci, hcj, by omega⟩
  · exact ⟨j, hj, i, hi, h, hcj, hci, by omega⟩

/-- The ordered pairs `l < l'` in `s` on which `c` is nonzero at both ends. -/
def gapPairs {ι : Type*} [LinearOrder ι] (s : Finset ι) (c : ι → ℤ) : Finset (ι × ι) :=
  (s ×ˢ s).filter (fun q => q.1 < q.2 ∧ c q.1 ≠ 0 ∧ c q.2 ≠ 0)

/-- The gap set of `c`: `{v(c_l) − v(c_{l'}) : l < l' in s, c_l c_{l'} ≠ 0}`. -/
noncomputable def gapSet {ι : Type*} [LinearOrder ι] (p : ℕ) (s : Finset ι) (c : ι → ℤ) : Finset ℤ :=
  (gapPairs s c).image (fun q => (padicValInt p (c q.1) : ℤ) - padicValInt p (c q.2))

theorem card_gapPairs_le {ι : Type*} [LinearOrder ι] (s : Finset ι) (c : ι → ℤ) :
    (gapPairs s c).card ≤ s.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun q => ({q.1, q.2} : Finset ι)) ?_ ?_
  · intro q hq
    rw [Finset.mem_coe, gapPairs, Finset.mem_filter, Finset.mem_product] at hq
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair (ne_of_lt hq.2.1)⟩
    intro y hy
    rcases Finset.mem_insert.1 hy with h | h
    · exact h ▸ hq.1.1
    · exact (Finset.mem_singleton.1 h) ▸ hq.1.2
  · intro q hq r hr hqr
    rw [Finset.mem_coe, gapPairs, Finset.mem_filter, Finset.mem_product] at hq hr
    simp only at hqr
    have h1 : q.1 ∈ ({r.1, r.2} : Finset ι) := hqr ▸ Finset.mem_insert_self _ _
    have h2 : q.2 ∈ ({r.1, r.2} : Finset ι) := hqr ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have hq' := hq.2.1
    have hr' := hr.2.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (ne_of_lt hq')
    · exact Prod.ext h1 h2
    · rw [h1, h2] at hq'; exact absurd (lt_trans hq' hr') (lt_irrefl _)
    · exact absurd (h1.trans h2.symm) (ne_of_lt hq')

/-- `|gapSet p s c| ≤ C(|s|, 2)`: at most `C(d+1, 2)` values when `s` has `d+1` indices. -/
theorem card_gapSet_le {ι : Type*} [LinearOrder ι] (p : ℕ) (s : Finset ι) (c : ι → ℤ) :
    (gapSet p s c).card ≤ s.card.choose 2 :=
  Finset.card_image_le.trans (card_gapPairs_le s c)

/-- **(B), set form.** Under the hypotheses of `exists_gap_eq`, some coordinate gap
`v(x_{l'}) − v(x_l)` with `l < l'` lies in the gap set of `c`. -/
theorem gap_mem_gapSet {ι : Type*} [LinearOrder ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (c x : ι → ℤ) (hsum : ∑ l ∈ s, c l * x l = 0)
    (hc : ∃ l ∈ s, c l ≠ 0) (hx : ∀ l ∈ s, x l ≠ 0) :
    ∃ l ∈ s, ∃ l' ∈ s, l < l' ∧
      (padicValInt p (x l') : ℤ) - padicValInt p (x l) ∈ gapSet p s c := by
  obtain ⟨l, hl, l', hl', hll', hcl, hcl', heq⟩ := exists_gap_eq p s c x hsum hc hx
  refine ⟨l, hl, l', hl', hll', ?_⟩
  rw [heq]
  exact Finset.mem_image.2 ⟨(l, l'), Finset.mem_filter.2
    ⟨Finset.mem_product.2 ⟨hl, hl'⟩, hll', hcl, hcl'⟩, rfl⟩

/-- **(B), exclusion form (step 7).** If every coordinate gap `v(x_{l'}) − v(x_l)`, `l < l'`,
lies in a window `W`, all `x_l ≠ 0`, `c ≠ 0` on `s`, and no element of `gapSet p s c` lies in
`W`, then `Σ c_l x_l ≠ 0`. -/
theorem sum_ne_zero_of_disjoint {ι : Type*} [LinearOrder ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (c x : ι → ℤ) (W : Set ℤ)
    (hc : ∃ l ∈ s, c l ≠ 0) (hx : ∀ l ∈ s, x l ≠ 0)
    (hW : ∀ l ∈ s, ∀ l' ∈ s, l < l' → (padicValInt p (x l') : ℤ) - padicValInt p (x l) ∈ W)
    (hdisj : ∀ g ∈ gapSet p s c, g ∉ W) :
    ∑ l ∈ s, c l * x l ≠ 0 := by
  intro hsum
  obtain ⟨l, hl, l', hl', hll', hmem⟩ := gap_mem_gapSet p s c x hsum hc hx
  exact hdisj _ hmem (hW l hl l' hl' hll')

/-- **(B), window form.** With the window `(εm, (2C+1)m]` of step 4: if all gaps of `x` lie
there and `Σ c_l x_l = 0`, then some `g ∈ gapSet p s c` with `g > 0` lies in that window. -/
theorem exists_gapSet_mem_window {ι : Type*} [LinearOrder ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (c x : ι → ℤ) (hsum : ∑ l ∈ s, c l * x l = 0)
    (hc : ∃ l ∈ s, c l ≠ 0) (hx : ∀ l ∈ s, x l ≠ 0) (ε C : ℚ) (m : ℕ) (hε : 0 ≤ ε)
    (hW : ∀ l ∈ s, ∀ l' ∈ s, l < l' →
      ε * m < ((padicValInt p (x l') : ℤ) - padicValInt p (x l) : ℤ) ∧
      (((padicValInt p (x l') : ℤ) - padicValInt p (x l) : ℤ) : ℚ) ≤ (2 * C + 1) * m) :
    ∃ g ∈ gapSet p s c, 0 < g ∧ ε * m < g ∧ (g : ℚ) ≤ (2 * C + 1) * m := by
  obtain ⟨l, hl, l', hl', hll', hmem⟩ := gap_mem_gapSet p s c x hsum hc hx
  obtain ⟨h1, h2⟩ := hW l hl l' hl' hll'
  refine ⟨_, hmem, ?_, h1, h2⟩
  have : (0 : ℚ) < (((padicValInt p (x l') : ℤ) - padicValInt p (x l) : ℤ) : ℚ) :=
    lt_of_le_of_lt (mul_nonneg hε (Nat.cast_nonneg m)) h1
  exact_mod_cast this

/-! ## (C) Band arithmetic -/

/-- **(C).** If `εm < g ≤ (2C+1)m` with `ε > 0`, `C ≥ 0`, then `g/(2C+1) ≤ m < g/ε`. -/
theorem band_of_window (g m ε C : ℚ) (hε : 0 < ε) (hC : 0 ≤ C)
    (h1 : ε * m < g) (h2 : g ≤ (2 * C + 1) * m) :
    g / (2 * C + 1) ≤ m ∧ m < g / ε := by
  have hC' : 0 < 2 * C + 1 := by linarith
  constructor
  · rw [div_le_iff₀ hC']; linarith
  · rw [lt_div_iff₀ hε]; linarith

/-- (C) from integer cross-multiplied hypotheses, for `ε = a/b`, `C = c₀ ∈ ℕ`:
if `a m < b g` and `g ≤ (2c₀+1) m` then `g/(2c₀+1) ≤ m < g/(a/b)`. -/
theorem band_of_window_int (g m a b c₀ : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h1 : a * m < b * g) (h2 : g ≤ (2 * c₀ + 1) * m) :
    (g : ℚ) / (2 * c₀ + 1) ≤ m ∧ (m : ℚ) < g / ((a : ℚ) / b) := by
  apply band_of_window g m ((a : ℚ) / b) c₀ (by positivity) (by positivity)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by exact_mod_cast hb)]
    have : ((a * m : ℕ) : ℚ) < ((b * g : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at this; linarith
  · exact_mod_cast h2

/-- **Bad scales lie in the bands.** If some `g ∈ 𝔅` lies in `(εm, (2C+1)m]`, then `m` lies in
`⋃_{g ∈ 𝔅} [g/(2C+1), g/ε)`: at most `|𝔅|` intervals, each of ratio `(2C+1)/ε`. -/
theorem bad_scale_mem_bands (𝔅 : Finset ℤ) (ε C : ℚ) (hε : 0 < ε) (hC : 0 ≤ C) (m : ℚ)
    (hbad : ∃ g ∈ 𝔅, ε * m < g ∧ (g : ℚ) ≤ (2 * C + 1) * m) :
    m ∈ ⋃ g ∈ 𝔅, Set.Ico ((g : ℚ) / (2 * C + 1)) ((g : ℚ) / ε) := by
  obtain ⟨g, hg, h1, h2⟩ := hbad
  have := band_of_window g m ε C hε hC h1 h2
  exact Set.mem_biUnion hg ⟨this.1, this.2⟩

/-- **Step 7 assembled.** If `𝔅` contains the positive part of the gap set of `c`, a nonzero
`x` (all coordinates nonzero) lies on the hyperplane `c^⊥`, and all coordinate gaps lie in
`(εm, (2C+1)m]`, then `m ∈ ⋃_{g ∈ 𝔅} [g/(2C+1), g/ε)`. Contrapositive: outside the bands,
no such `x` lies on `c^⊥`. -/
theorem step7 {ι : Type*} [LinearOrder ι] (p : ℕ) [Fact p.Prime]
    (s : Finset ι) (c x : ι → ℤ) (hsum : ∑ l ∈ s, c l * x l = 0)
    (hc : ∃ l ∈ s, c l ≠ 0) (hx : ∀ l ∈ s, x l ≠ 0) (ε C : ℚ) (m : ℕ)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (hW : ∀ l ∈ s, ∀ l' ∈ s, l < l' →
      ε * m < ((padicValInt p (x l') : ℤ) - padicValInt p (x l) : ℤ) ∧
      (((padicValInt p (x l') : ℤ) - padicValInt p (x l) : ℤ) : ℚ) ≤ (2 * C + 1) * m)
    (𝔅 : Finset ℤ) (h𝔅 : ∀ g ∈ gapSet p s c, 0 < g → g ∈ 𝔅) :
    (m : ℚ) ∈ ⋃ g ∈ 𝔅, Set.Ico ((g : ℚ) / (2 * C + 1)) ((g : ℚ) / ε) := by
  obtain ⟨g, hg, hpos, h1, h2⟩ :=
    exists_gapSet_mem_window p s c x hsum hc hx ε C m hε.le hW
  exact bad_scale_mem_bands 𝔅 ε C hε hC m ⟨g, h𝔅 g hg hpos, h1, h2⟩

/-- Specialisation of (A) to `p = 2` over `Fin (d+1)`. -/
theorem min_val_two_attained_twice (d : ℕ) (f : Fin (d + 1) → ℤ) (hsum : ∑ k, f k = 0)
    (hne : ∃ k, f k ≠ 0) :
    ∃ i j : Fin (d + 1), i ≠ j ∧ f i ≠ 0 ∧ f j ≠ 0 ∧
      padicValInt 2 (f i) = padicValInt 2 (f j) ∧
      ∀ k, f k ≠ 0 → padicValInt 2 (f i) ≤ padicValInt 2 (f k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hne
  obtain ⟨i, -, j, -, h⟩ :=
    min_val_attained_twice 2 Finset.univ f hsum ⟨k, Finset.mem_univ _, hk⟩
  exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun k hk => h.2.2.2.2 k (Finset.mem_univ _) hk⟩

end CollatzConjecture.Ledger.ValuationGapBands
