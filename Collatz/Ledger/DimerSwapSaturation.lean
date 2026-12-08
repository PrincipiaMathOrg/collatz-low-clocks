import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! # Adding independently chosen unit changes fills a finite modulus -/

namespace CollatzConjecture

/-- Possible total changes when an independent swap can be applied at each position. -/
def dimerSwapSums {M : ℕ} : List (ZMod M) → Finset (ZMod M)
  | [] => {0}
  | a :: tail => dimerSwapSums tail ∪ (dimerSwapSums tail).image (fun z => z + a)

private theorem dimerSwapSums_contains_zero {M : ℕ} (L : List (ZMod M)) :
    0 ∈ dimerSwapSums L := by
  induction L with
  | nil => simp [dimerSwapSums]
  | cons a tail ih => exact Finset.mem_union_left _ ih

/-- Translating a nonempty proper residue set by a unit supplies a new residue. -/
theorem card_lt_union_add_unit {M : ℕ} [NeZero M] (S : Finset (ZMod M)) {a : ZMod M}
    (ha : IsUnit a) (hS : S.Nonempty) (hp : S ≠ Finset.univ) :
    S.card < (S ∪ S.image (fun z => z + a)).card := by
  classical
  apply Finset.card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨Finset.subset_union_left, ?_⟩
  intro h
  have hclosed {z : ZMod M} (hz : z ∈ S) : z + a ∈ S := by
    rw [h]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)
  obtain ⟨x, hx⟩ := hS
  have htimes (n : ℕ) : x + (n : ZMod M) * a ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, add_assoc] using hclosed ih
  obtain ⟨u, rfl⟩ := ha
  apply hp
  apply Finset.eq_univ_of_forall
  intro y
  let v := (y - x) * (((u⁻¹ : (ZMod M)ˣ)) : ZMod M)
  have hv := htimes v.val
  rw [ZMod.natCast_zmod_val] at hv
  have hxy : x + v * (u : ZMod M) = y := by
    unfold v
    rw [mul_assoc, Units.inv_mul, mul_one]
    rw [add_comm x, sub_add_cancel]
  rwa [hxy] at hv

/-- Each distinct swap adds at least one possible residue until the modulus is filled. -/
theorem min_length_le_card_dimerSwapSums {M : ℕ} [NeZero M] (L : List (ZMod M))
    (hu : ∀ a ∈ L, IsUnit a) : min M (L.length + 1) ≤ (dimerSwapSums L).card := by
  classical
  induction L with
  | nil => simp [dimerSwapSums]
  | cons a tail ih =>
    have ht := ih (fun x hx => hu x (List.mem_cons_of_mem a hx))
    by_cases hall : dimerSwapSums tail = Finset.univ
    · have hAll : dimerSwapSums (a :: tail) = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro z
        have hz : z ∈ dimerSwapSums tail := by rw [hall]; exact Finset.mem_univ _
        exact Finset.mem_union_left _ hz
      rw [hAll, Finset.card_univ, ZMod.card]
      exact min_le_left _ _
    · have hnext := card_lt_union_add_unit (dimerSwapSums tail)
        (hu a List.mem_cons_self) ⟨0, dimerSwapSums_contains_zero tail⟩ hall
      change (dimerSwapSums tail).card < (dimerSwapSums (a :: tail)).card at hnext
      simp only [List.length_cons]
      omega

/-- A mechanical word with at least M minus one disjoint unit changes can
    realize every intercept modulo M. -/
theorem dimerSwapSums_eq_univ {M : ℕ} [NeZero M] (L : List (ZMod M))
    (hu : ∀ a ∈ L, IsUnit a) (hL : M ≤ L.length + 1) :
    dimerSwapSums L = Finset.univ := by
  have hc := min_length_le_card_dimerSwapSums L hu
  rw [min_eq_left hL] at hc
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, ZMod.card]
  exact hc

/-- Swapping the chronological blocks B²A and B³A changes the cleared
    intercept by a product of powers of two and three, with the slope fixed. -/
theorem dimerSwap_macro_numerator_difference (z : ℤ) :
    2187 * (243 * z + 51) + 651 * 256 =
      243 * (2187 * z + 651) + 51 * 2048 + 2 ^ 6 * 3 ^ 5 := by
  ring

#print axioms card_lt_union_add_unit
#print axioms min_length_le_card_dimerSwapSums
#print axioms dimerSwapSums_eq_univ
#print axioms dimerSwap_macro_numerator_difference

end CollatzConjecture
