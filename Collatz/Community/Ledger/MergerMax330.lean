import Mathlib

namespace CollatzConjecture.MergerMax330

/- Abstract conditional core for lean-de6f4d79b690
(merger max330 finite residual).

`mergerTime h` is an abstract merger time and `Below h` an
abstract merger-below predicate. The finite computation
(even `h < 20000`, max time 330) and the identification with
Row314 residual parents are explicit unproved links; nothing
here performs or proves that computation. Proved from the
stated finite hypothesis alone:
(1) every even `h < 20000` has merger time at most 330;
(2) the finite residual set of such `h` is bounded, with
    cardinality at most 20000;
(3) descent form: merger-below within 330 steps;
(4) max over the finite set is at most 330. -/

theorem merger_time_le_330 {mergerTime : ℕ → ℕ}
    (hfin : ∀ h : ℕ, Even h → h < 20000 → mergerTime h ≤ 330)
    {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    mergerTime h ≤ 330 :=
  hfin h heven hlt

theorem residual_finset_card_le :
    (Finset.range 20000).card ≤ 20000 := by
  simp

theorem residual_subset_range :
    {h : ℕ | Even h ∧ h < 20000} ⊆ {h : ℕ | h < 20000} := by
  intro h hh
  exact hh.2

theorem merger_below_within_330 {mergerTime : ℕ → ℕ} {Below : ℕ → ℕ → Prop}
    (hfin : ∀ h : ℕ, Even h → h < 20000 → mergerTime h ≤ 330)
    (hbelow : ∀ h : ℕ, Below h (mergerTime h))
    (hmono : ∀ h t₁ t₂ : ℕ, Below h t₁ → t₁ ≤ t₂ → Below h t₂)
    {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    Below h 330 :=
  hmono h (mergerTime h) 330 (hbelow h) (hfin h heven hlt)

theorem max_merger_time_le_330 {mergerTime : ℕ → ℕ}
    (hfin : ∀ h : ℕ, Even h → h < 20000 → mergerTime h ≤ 330) :
    ∀ h ∈ Finset.range 20000, Even h → mergerTime h ≤ 330 := by
  intro h hh heven
  exact hfin h heven (Finset.mem_range.mp hh)

theorem even_lt_20000_cases {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    ∃ k : ℕ, h = 2 * k ∧ k < 10000 := by
  obtain ⟨k, hk⟩ := heven
  exact ⟨k, by omega, by omega⟩

theorem merger_combined {mergerTime : ℕ → ℕ} {Below : ℕ → ℕ → Prop}
    (hfin : ∀ h : ℕ, Even h → h < 20000 → mergerTime h ≤ 330)
    (hbelow : ∀ h : ℕ, Below h (mergerTime h))
    (hmono : ∀ h t₁ t₂ : ℕ, Below h t₁ → t₁ ≤ t₂ → Below h t₂)
    {h : ℕ} (heven : Even h) (hlt : h < 20000) :
    mergerTime h ≤ 330 ∧ Below h 330 ∧ ∃ k : ℕ, h = 2 * k ∧ k < 10000 :=
  ⟨hfin h heven hlt,
   merger_below_within_330 hfin hbelow hmono heven hlt,
   even_lt_20000_cases heven hlt⟩

end CollatzConjecture.MergerMax330
