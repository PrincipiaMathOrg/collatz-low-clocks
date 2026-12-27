import Mathlib

/-!
Finite high-digit misalignment countermodel (exact finite core).

Model: `Ω = X × Y` with uniform counting measure. The low digits are the
`X` coordinate; the high digits are the `Y` coordinate. The exceptional set
depends only on the high coordinate: `excSet S = X ×ˢ S` for `S : Finset Y`.
Let `p_d` be uniform measure conditioned on the complement of `excSet S`,
and let `p_s = (4/5) • uniform + (1/5) • (uniform conditioned on excSet S)`
(δ = 1/5).

Then:
* the low-coordinate marginal is uniform on `X` under the uniform law, under
  `p_d`, and under the exceptional-set-conditioned law, hence under `p_s`;
* the (unnormalised) density of `p_d` vanishes exactly on `excSet S`;
* `p_s (excSet S) = (4/5) * |S| / |Y| + 1/5 ≥ 1/5`.

So equality of all low-scale marginals does not imply a lower-tail bound:
the mixture puts mass at least `1/5` exactly where the conditioned density
is zero. This is the finite analogue of the Haar digit model; instantiating
it in the actual cascade (the (LT) estimate) is NOT proved here and remains
an explicit open link.
-/

namespace CollatzConjecture.HighDigitMisalignmentCountermodel

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (S : Finset Y)

/-- The exceptional set: depends only on the high coordinate. -/
def excSet : Finset (X × Y) := univ ×ˢ S

/-- Unnormalised density of the conditioned law `p_d`: zero exactly on the
exceptional set. -/
def condDensity (p : X × Y) : ℚ := if p.2 ∈ S then 0 else 1

theorem condDensity_eq_zero_on_excSet {p : X × Y} (hp : p ∈ excSet S) :
    condDensity S p = 0 := by
  have h2 : p.2 ∈ S := (mem_product.mp hp).2
  simp [condDensity, h2]

theorem condDensity_eq_one_off_excSet {p : X × Y} (hp : p ∉ excSet S) :
    condDensity S p = 1 := by
  have h2 : p.2 ∉ S := fun h => hp (mem_product.mpr ⟨mem_univ p.1, h⟩)
  simp [condDensity, h2]

/-- Low-coordinate fibres in the whole space all have the same size. -/
theorem low_fibre_card (x : X) :
    (univ.filter (fun p : X × Y => p.1 = x)).card = Fintype.card Y := by
  have h : univ.filter (fun p : X × Y => p.1 = x) = {x} ×ˢ univ := by
    ext p
    constructor
    · intro hp
      have h1 : p.1 = x := (mem_filter.mp hp).2
      exact mem_product.mpr ⟨by simp [h1], mem_univ p.2⟩
    · intro hp
      have h1 : p.1 ∈ ({x} : Finset X) := (mem_product.mp hp).1
      exact mem_filter.mpr ⟨mem_univ p, by simpa using h1⟩
  rw [h, card_product, card_singleton, one_mul, card_univ]

/-- Low-coordinate fibres inside the exceptional set all have size `|S|`. -/
theorem low_fibre_card_excSet (x : X) :
    ((excSet S).filter (fun p : X × Y => p.1 = x)).card = S.card := by
  have h : (excSet S).filter (fun p : X × Y => p.1 = x) = {x} ×ˢ S := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpS, h1⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨by simp [h1], (mem_product.mp hpS).2⟩
    · intro hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ p.1, h2⟩, by simpa using h1⟩
  rw [h, card_product, card_singleton, one_mul]

/-- Low-coordinate fibres inside the complement all have size `|Sᶜ|`. -/
theorem low_fibre_card_excSet_compl (x : X) :
    ((excSet S)ᶜ.filter (fun p : X × Y => p.1 = x)).card = Sᶜ.card := by
  have h : (excSet S)ᶜ.filter (fun p : X × Y => p.1 = x) = {x} ×ˢ Sᶜ := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpS, h1⟩ := mem_filter.mp hp
      have h2 : p.2 ∈ Sᶜ := by
        simp only [mem_compl]
        exact fun hmem => (mem_compl.mp hpS) (mem_product.mpr ⟨mem_univ p.1, hmem⟩)
      exact mem_product.mpr ⟨by simp [h1], h2⟩
    · intro hp
      obtain ⟨h1, h2⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨?_, by simpa using h1⟩
      simp only [mem_compl, excSet]
      exact fun hmem => (mem_compl.mp h2) (mem_product.mp hmem).2
  rw [h, card_product, card_singleton, one_mul]

theorem excSet_card : (excSet (X := X) S).card = Fintype.card X * S.card := by
  show ((univ : Finset X) ×ˢ S).card = Fintype.card X * S.card
  rw [card_product, card_univ]

/-- Uniform low marginal: every low digit has probability `1 / |X|`. -/
theorem uniform_low_marginal [Nonempty X] [Nonempty Y] (x : X) :
    (Fintype.card Y : ℚ) / (Fintype.card X * Fintype.card Y)
      = 1 / Fintype.card X := by
  have hX : (Fintype.card X : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hY : (Fintype.card Y : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  field_simp

/-- Conditioned low marginal (`p_d`): still uniform, provided the
complement is nonempty. Conditioning on a high-digit event does not move
low-digit marginals. -/
theorem cond_low_marginal [Nonempty X] (hS : Sᶜ.Nonempty) (x : X) :
    (Sᶜ.card : ℚ) / (Fintype.card X * Sᶜ.card) = 1 / Fintype.card X := by
  have hX : (Fintype.card X : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hSc : (Sᶜ.card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hS).ne'
  field_simp

/-- Exceptional-set-conditioned low marginal: also uniform, provided `S`
is nonempty. -/
theorem exc_low_marginal [Nonempty X] (hS : S.Nonempty) (x : X) :
    (S.card : ℚ) / (Fintype.card X * S.card) = 1 / Fintype.card X := by
  have hX : (Fintype.card X : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  have hSc : (S.card : ℚ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr hS).ne'
  field_simp

/-- Mixture low marginal (`p_s`, δ = 1/5): the same uniform marginal. -/
theorem mixture_low_marginal [Nonempty X] (x : X) :
    (4 / 5 : ℚ) * (1 / Fintype.card X) + (1 / 5 : ℚ) * (1 / Fintype.card X)
      = 1 / Fintype.card X := by
  ring

/-- Exact mass of the exceptional set under the mixture `p_s`. -/
theorem mixture_excSet_mass [Nonempty Y] :
    (4 / 5 : ℚ) * (S.card / Fintype.card Y) + 1 / 5
      = (4 * S.card + Fintype.card Y) / (5 * Fintype.card Y) := by
  have hY : (Fintype.card Y : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_pos.ne'
  field_simp

/-- The miss bound: `p_s` puts mass at least `1/5` on the exceptional set,
where the conditioned density vanishes, even though all low marginals agree. -/
theorem mixture_excSet_mass_ge [Nonempty Y] :
    (1 : ℚ) / 5 ≤ (4 / 5 : ℚ) * (S.card / Fintype.card Y) + 1 / 5 := by
  have hY : (0 : ℚ) < Fintype.card Y := by
    exact_mod_cast Fintype.card_pos
  have hnn : (0 : ℚ) ≤ S.card / Fintype.card Y := by positivity
  linarith

/-- Countermodel conclusion, finite form: with `S` nonempty and not all of
`Y`, low marginals under uniform / conditioned / mixture laws all agree
(uniform on `X`), the conditioned density is zero on the exceptional set,
yet the mixture mass there is at least `1/5`. Hence low-scale marginal
equality alone cannot imply a lower-tail bound below `1/5`. -/
theorem countermodel [Nonempty X] [Nonempty Y]
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (x : X) :
    (Fintype.card Y : ℚ) / (Fintype.card X * Fintype.card Y)
        = 1 / Fintype.card X
      ∧ (Sᶜ.card : ℚ) / (Fintype.card X * Sᶜ.card) = 1 / Fintype.card X
      ∧ (S.card : ℚ) / (Fintype.card X * S.card) = 1 / Fintype.card X
      ∧ (1 : ℚ) / 5 ≤ (4 / 5 : ℚ) * (S.card / Fintype.card Y) + 1 / 5
      ∧ ∀ p ∈ excSet (X := X) S, condDensity S p = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact uniform_low_marginal (X := X) (Y := Y) x
  · exact cond_low_marginal S hSc x
  · exact exc_low_marginal S hS x
  · exact mixture_excSet_mass_ge S
  · intro p hp
    exact condDensity_eq_zero_on_excSet S hp

end CollatzConjecture.HighDigitMisalignmentCountermodel
