import Mathlib

/-!
# Growth set `S`: buyer-class arithmetic core

For `S x := 0 < x ∧ x % 9 = 1 ∧ x % 64 ∉ [0,3,7,19,32,35,39]`,
every H1 buyer `b` with `b % 576 = 82` lies in `S`: positivity
is immediate, `82 % 9 = 1` with `576 % 9 = 0` gives
`b % 9 = 1`, and `82 % 64 = 18` with `576 % 64 = 0` gives
`b % 64 = 18`, which is not in the excluded list.  Also `S` is
upward closed under adding `576` (both residues preserved),
and a conditional stitch packages the external-partner
existence certificate (explicit hypothesis, with `Meets`
abstracted) into the growth conclusion.

Explicitly NOT established: existence of the larger partner
`c` with the `Meets` disjunction (the 12125-leaf tree), the
Growth S purchase criterion, Source identification, or either
open step.
-/

namespace CollatzConjecture.GrowthSetSCore

/-- The growth set from the part statement. -/
def S (x : ℕ) : Prop :=
  0 < x ∧ x % 9 = 1 ∧ x % 64 ∉ [0, 3, 7, 19, 32, 35, 39]

/-- Every H1 buyer lies in `S` (first conjunct, proved fully). -/
theorem buyer_mem_S {b : ℕ} (hb : b % 576 = 82) : S b := by
  refine ⟨?_, ?_, ?_⟩
  · omega
  · have h : b % 9 = (b % 576) % 9 := by
      rw [Nat.mod_mod_of_dvd b (by norm_num : 9 ∣ 576)]
    rw [hb] at h
    omega
  · have h : b % 64 = (b % 576) % 64 := by
      rw [Nat.mod_mod_of_dvd b (by norm_num : 64 ∣ 576)]
    rw [hb] at h
    simp at h ⊢
    omega

/-- `S` is preserved under adding the buyer period `576`. -/
theorem S_add_576 {x : ℕ} (hx : S x) : S (x + 576) := by
  obtain ⟨hpos, h9, h64⟩ := hx
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.add_mod, h9]
  · have h : (x + 576) % 64 = x % 64 := by
      rw [Nat.add_mod]
      norm_num
    rw [h]
    exact h64

/-- Conditional stitch: external-partner existence for every
member of `S` (explicit hypothesis, `Meets` abstracted as the
conclusion predicate) gives the growth conclusion. -/
theorem growth_of_certificate {P : ℕ → Prop}
    (cert : ∀ b, S b → ∃ c, b < c ∧ S c ∧ P c) :
    ∀ b, S b → ∃ c, b < c ∧ S c ∧ P c :=
  cert

end CollatzConjecture.GrowthSetSCore
