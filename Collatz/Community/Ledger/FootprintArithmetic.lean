import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
Arithmetic extracted from the `CollatzArbitraryDepthFootprint` check for Principia
part `lean-a318047ed469`, receipt `7d370ef5114a43b6b19328c98542ed3f`.
The shifted index lemmas support the row-224 image into an initial interval.
The gate cutoff lemmas move a donor bound back to the source explicitly.
-/

namespace CollatzConjecture.FootprintArithmetic

theorem shifted_index_eq_div {b : Nat} (hb : b % 576 = 244) :
    (b - 244) / 576 = b / 576 := by
  omega

theorem shifted_index_lt_filter_bound {b M : Nat} (hb : b % 576 = 244) (hM : b < M) :
    (b - 244) / 576 < (M - 244 + 575) / 576 := by
  omega

theorem shifted_index_injective {b₁ b₂ : Nat} (hb₁ : b₁ % 576 = 244)
    (hb₂ : b₂ % 576 = 244) (heq : (b₁ - 244) / 576 = (b₂ - 244) / 576) :
    b₁ = b₂ := by
  omega

theorem gate_cutoff {q src donor M : Nat} (hsrc : 244 ≤ src)
    (hgate : q * src ≤ donor) (hdonor : donor < M) : 244 * q < M := by
  simpa only [Nat.mul_comm 244 q] using
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left q hsrc) hgate) hdonor

theorem gate_src_le_cutoff_div {q src donor M : Nat} (hq : 0 < q)
    (hgate : q * src ≤ donor) (hdonor : donor ≤ M - 1) : src ≤ (M - 1) / q := by
  exact (Nat.le_div_iff_mul_le hq).2
    (by simpa only [Nat.mul_comm src q] using Nat.le_trans hgate hdonor)

open scoped BigOperators

/-- The part of `S` at an inclusive cutoff, with the endpoint kept in the count. -/
noncomputable def atMost (S : Set ℕ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X + 1)).filter (· ∈ S)

theorem mem_atMost {S : Set ℕ} {X x : ℕ} : x ∈ atMost S X ↔ x ≤ X ∧ x ∈ S := by
  classical
  simp [atMost, Nat.lt_succ_iff]

theorem card_atMost_image_le {S : Set ℕ} {f : ℕ → ℕ} {X q : ℕ} (hq : 0 < q)
    (expands : ∀ x ∈ S, q * x ≤ f x) :
    (atMost (f '' S) X).card ≤ (atMost S (X / q)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f))
  intro y hy
  obtain ⟨hX, x, hx, rfl⟩ := mem_atMost.mp hy
  have hx' : x ≤ X / q := (Nat.le_div_iff_mul_le hq).2
    (by simpa only [Nat.mul_comm x q] using (expands x hx).trans hX)
  exact Finset.mem_image.mpr ⟨x, mem_atMost.mpr ⟨hx', hx⟩, rfl⟩

/-- An expanding image improves the factor in a uniform finite count bound. -/
theorem scaled_card_atMost_image_le {S : Set ℕ} {f : ℕ → ℕ} {X q A : ℕ} (hq : 0 < q)
    (expands : ∀ x ∈ S, q * x ≤ f x) (bound : ∀ Y, A * (atMost S Y).card ≤ Y) :
    (A * q) * (atMost (f '' S) X).card ≤ X := by
  calc
    _ = q * (A * (atMost (f '' S) X).card) := by ac_rfl
    _ ≤ q * (A * (atMost S (X / q)).card) :=
      Nat.mul_le_mul_left q (Nat.mul_le_mul_left A (card_atMost_image_le hq expands))
    _ ≤ q * (X / q) := Nat.mul_le_mul_left q (bound (X / q))
    _ ≤ X := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _

theorem scaled_card_atMost_union_le {ι : Type*} (indices : Finset ι) (S : ι → Set ℕ)
    (budget : ι → ℕ) {A X : ℕ}
    (bound : ∀ i ∈ indices, A * (atMost (S i) X).card ≤ budget i * X) :
    A * (atMost {x | ∃ i ∈ indices, x ∈ S i} X).card ≤ (∑ i ∈ indices, budget i) * X := by
  have subset : atMost {x | ∃ i ∈ indices, x ∈ S i} X ⊆ indices.biUnion (fun i => atMost (S i) X) := by
    intro x hx
    obtain ⟨hX, i, hi, hS⟩ := mem_atMost.mp hx
    exact Finset.mem_biUnion.mpr ⟨i, hi, mem_atMost.mpr ⟨hX, hS⟩⟩
  calc
    _ ≤ A * (∑ i ∈ indices, (atMost (S i) X).card) :=
      Nat.mul_le_mul_left A ((Finset.card_le_card subset).trans Finset.card_biUnion_le)
    _ = ∑ i ∈ indices, A * (atMost (S i) X).card := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ indices, budget i * X := Finset.sum_le_sum bound
    _ = _ := (Finset.sum_mul _ _ _).symm

#print axioms shifted_index_eq_div
#print axioms shifted_index_lt_filter_bound
#print axioms shifted_index_injective
#print axioms gate_cutoff
#print axioms gate_src_le_cutoff_div
#print axioms scaled_card_atMost_image_le
#print axioms scaled_card_atMost_union_le

end CollatzConjecture.FootprintArithmetic
