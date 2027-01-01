import Mathlib

/-!
# The δ-free preimage-counting identity for basin counts (world 3x+1, shortcut map)

Note te3.md §2. Shortcut map `T(2x) = x`, `T(2x+1) = 3x+2`. Let `B ⊆ ℕ` be closed under `T`
and under `T`-preimages on positive integers, i.e. `x ∈ B ↔ 2x ∈ B` and `2x+1 ∈ B ↔ 3x+2 ∈ B`.
Write `N_B(Z) = #(B ∩ [1,Z])` and `Y = ⌊(2Z-1)/3⌋`.

The odd-preimage map `m ↦ (2m-1)/3` is a bijection from `{m ∈ B ∩ [1,Z] : m ≡ 2 (mod 3)}`
onto the odd elements of `B ∩ [1,Y]`, and `x ↦ 2x` is a bijection from `B ∩ [1, ⌊Y/2⌋]` onto the
even elements of `B ∩ [1,Y]`. Hence the exact identity

  `#{m ∈ B ∩ [1,Z] : m ≡ 2 (mod 3)} = N_B(⌊(2Z-1)/3⌋) - N_B(⌊(2Z-1)/6⌋)`,

and the mod-3 discrepancy `E₃(Z) = #{m ∈ B ∩ [1,Z] : m ≡ 2 (3)} - N_B(Z)/3` equals
`N_B(⌊(2Z-1)/3⌋) - N_B(⌊(2Z-1)/6⌋) - N_B(Z)/3` (δ-free). In te3.md's 3x−1 convention
the class is `1 (mod 3)` and `2Z-1` becomes `2Z+1`; the proof is the same.
-/

namespace CollatzConjecture.Ceiling.BasinPreimageCount

open Finset

/-- `N_B(Z) = #(B ∩ [1,Z])`. -/
def basinCount (B : Set ℕ) [DecidablePred (· ∈ B)] (Z : ℕ) : ℕ :=
  ((Icc 1 Z).filter (· ∈ B)).card

/-- `#{m ∈ B ∩ [1,Z] : m ≡ 2 (mod 3)}`. -/
def basinCount2 (B : Set ℕ) [DecidablePred (· ∈ B)] (Z : ℕ) : ℕ :=
  ((Icc 1 Z).filter (fun m => m ∈ B ∧ m % 3 = 2)).card

variable {B : Set ℕ} [DecidablePred (· ∈ B)]

/-- Even part: `x ↦ 2x` is a bijection `B ∩ [1, ⌊Y/2⌋] → {n ∈ B ∩ [1,Y] : n even}`. -/
theorem card_even (hev : ∀ x, 2 * x ∈ B ↔ x ∈ B) (Y : ℕ) :
    (((Icc 1 Y).filter (· ∈ B)).filter (fun n => n % 2 = 0)).card = basinCount B (Y / 2) := by
  symm
  unfold basinCount
  refine Finset.card_bij' (fun x _ => 2 * x) (fun n _ => n / 2) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_Icc] at hx ⊢
    refine ⟨⟨⟨by omega, by omega⟩, (hev x).mpr hx.2⟩, by omega⟩
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    have h2 : n = 2 * (n / 2) := by omega
    have hB : 2 * (n / 2) ∈ B := h2 ▸ hn.1.2
    exact ⟨⟨by omega, by omega⟩, (hev _).mp hB⟩
  · intro x _; omega
  · intro n hn
    simp only [mem_filter] at hn
    omega

/-- Odd part: `n ↦ T n = (3n+1)/2` is a bijection `{n ∈ B ∩ [1,Y] : n odd} →
{m ∈ B ∩ [1,Z] : m ≡ 2 (mod 3)}` for `Y = ⌊(2Z-1)/3⌋`; its inverse is the odd-preimage map
`m ↦ (2m-1)/3`. -/
theorem card_odd (hodd : ∀ x, 2 * x + 1 ∈ B ↔ 3 * x + 2 ∈ B) (Z : ℕ) :
    (((Icc 1 ((2 * Z - 1) / 3)).filter (· ∈ B)).filter (fun n => ¬ n % 2 = 0)).card =
      basinCount2 B Z := by
  unfold basinCount2
  refine Finset.card_bij' (fun n _ => 3 * (n / 2) + 2) (fun m _ => 2 * (m / 3) + 1)
    ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    have h2 : 2 * (n / 2) + 1 = n := by omega
    refine ⟨⟨by omega, by omega⟩, (hodd _).mp (h2.symm ▸ hn.1.2), by omega⟩
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    have h3 : 3 * (m / 3) + 2 = m := by omega
    refine ⟨⟨⟨by omega, by omega⟩, (hodd _).mpr (h3.symm ▸ hm.2.1)⟩, by omega⟩
  · intro n hn
    simp only [mem_filter] at hn
    omega
  · intro m hm
    simp only [mem_filter] at hm
    omega

/-- **Preimage-counting identity (ℕ form).** For `B` closed under `T` and `T⁻¹`
(`T(2x)=x`, `T(2x+1)=3x+2`) and `Y = ⌊(2Z-1)/3⌋`:
`N_B(Y) = N_B(⌊Y/2⌋) + #{m ∈ B ∩ [1,Z] : m ≡ 2 (mod 3)}`. -/
theorem basinCount_preimage (hev : ∀ x, 2 * x ∈ B ↔ x ∈ B)
    (hodd : ∀ x, 2 * x + 1 ∈ B ↔ 3 * x + 2 ∈ B) (Z : ℕ) :
    basinCount B ((2 * Z - 1) / 3) = basinCount B ((2 * Z - 1) / 3 / 2) + basinCount2 B Z := by
  rw [← card_even hev, ← card_odd hodd]
  unfold basinCount
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- `⌊⌊(2Z-1)/3⌋/2⌋ = ⌊(2Z-1)/6⌋`. -/
theorem div_three_div_two (Z : ℕ) : (2 * Z - 1) / 3 / 2 = (2 * Z - 1) / 6 := by
  rw [Nat.div_div_eq_div_mul]

/-- **Preimage-counting identity (te3 form).**
`#{m ∈ B ∩ [1,Z] : m ≡ 2 (3)} = N_B(⌊(2Z-1)/3⌋) - N_B(⌊(2Z-1)/6⌋)` (exact, in `ℤ`). -/
theorem basinCount2_eq (hev : ∀ x, 2 * x ∈ B ↔ x ∈ B)
    (hodd : ∀ x, 2 * x + 1 ∈ B ↔ 3 * x + 2 ∈ B) (Z : ℕ) :
    (basinCount2 B Z : ℤ) =
      basinCount B ((2 * Z - 1) / 3) - basinCount B ((2 * Z - 1) / 6) := by
  rw [basinCount_preimage hev hodd Z, div_three_div_two]
  push_cast; ring

/-- The mod-3 discrepancy `E₃(Z) = #{m ∈ B ∩ [1,Z] : m ≡ 2 (3)} - N_B(Z)/3`. -/
noncomputable def E3 (B : Set ℕ) [DecidablePred (· ∈ B)] (Z : ℕ) : ℚ :=
  basinCount2 B Z - (basinCount B Z : ℚ) / 3

/-- **δ-free identity.** `E₃(Z) = N_B(⌊(2Z-1)/3⌋) - N_B(⌊(2Z-1)/6⌋) - N_B(Z)/3`. -/
theorem E3_eq (hev : ∀ x, 2 * x ∈ B ↔ x ∈ B)
    (hodd : ∀ x, 2 * x + 1 ∈ B ↔ 3 * x + 2 ∈ B) (Z : ℕ) :
    E3 B Z = (basinCount B ((2 * Z - 1) / 3) : ℚ) - basinCount B ((2 * Z - 1) / 6)
      - (basinCount B Z : ℚ) / 3 := by
  have h := basinCount2_eq hev hodd Z
  have h' : (basinCount2 B Z : ℚ) =
      basinCount B ((2 * Z - 1) / 3) - basinCount B ((2 * Z - 1) / 6) := by
    exact_mod_cast h
  rw [E3, h']

/-- The shortcut map `T(2x) = x`, `T(2x+1) = 3x+2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * (n / 2) + 2

omit [DecidablePred (· ∈ B)] in
/-- Any `T`-invariant set (`n ∈ B ↔ T n ∈ B`, e.g. a union of components) satisfies both
closure hypotheses. -/
theorem closure_of_invariant (hB : ∀ n, n ∈ B ↔ T n ∈ B) :
    (∀ x, 2 * x ∈ B ↔ x ∈ B) ∧ (∀ x, 2 * x + 1 ∈ B ↔ 3 * x + 2 ∈ B) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := hB (2 * x)
    have e : T (2 * x) = x := by unfold T; split_ifs <;> omega
    rwa [e] at this
  · have := hB (2 * x + 1)
    have e : T (2 * x + 1) = 3 * x + 2 := by unfold T; split_ifs <;> omega
    rwa [e] at this

/-- **δ-free identity for T-invariant sets.** -/
theorem E3_eq_of_invariant (hB : ∀ n, n ∈ B ↔ T n ∈ B) (Z : ℕ) :
    E3 B Z = (basinCount B ((2 * Z - 1) / 3) : ℚ) - basinCount B ((2 * Z - 1) / 6)
      - (basinCount B Z : ℚ) / 3 :=
  E3_eq (closure_of_invariant hB).1 (closure_of_invariant hB).2 Z

end CollatzConjecture.Ceiling.BasinPreimageCount
