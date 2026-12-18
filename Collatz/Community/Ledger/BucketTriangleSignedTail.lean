import Mathlib

/-!
Bucket triangle signed tail decomposition (abstract).

Source: n-e5a831f735, n-582bcbeda2 (paper/numeric only): tri35 geometric in
range, full triangle tail flat, signed anti-alignment summable-looking.
This file formalizes only the abstract channel algebra: 35 triangle channels
plus 9 tail channels, the signed "Other35" identity (total minus the 35
triangle channels equals the tail sum), summability of the total from
summability of all channels, and the converse under nonnegativity of every
channel (without nonnegativity cancellation across channels makes the
converse false). No census constants are asserted; channel data are
hypotheses. It proves no summability of any concrete Collatz tail.
-/

namespace BucketTriangleSignedTail

/-- Total signed sequence from 35 triangle channels and 9 tail channels. -/
def total (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i, a i n) + ∑ j, b j n

/-- Signed Other35 remainder: total minus the 35 triangle channels. -/
def other35 (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ) (n : ℕ) : ℝ :=
  total a b n - ∑ i, a i n

/-- Signed Other35 identity: the remainder is exactly the tail sum. -/
theorem other35_eq_tail (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ) (n : ℕ) :
    other35 a b n = ∑ j, b j n := by
  simp [other35, total]

/-- Decomposition: total = triangle sum + Other35. -/
theorem total_eq_tri_add_other35 (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (n : ℕ) :
    total a b n = (∑ i, a i n) + other35 a b n := by
  simp [other35]

/-- If every channel is summable, the total is summable. -/
theorem summable_finset_channels {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun n => ∑ i ∈ s, f i n) := by
  induction s using Finset.induction with
  | empty => simpa using summable_zero
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

theorem tsum_finset_channels {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    ∑' n, (∑ i ∈ s, f i n) = ∑ i ∈ s, ∑' n, f i n := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
      have hsum : Summable (fun n => ∑ k ∈ s, f k n) :=
        summable_finset_channels s f
          (fun k hk => hf k (Finset.mem_insert_of_mem hk))
      simp only [Finset.sum_insert hi]
      rw [
        (hf i (Finset.mem_insert_self i s)).tsum_add hsum,
        ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))]

theorem summable_total (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (ha : ∀ i, Summable (a i)) (hb : ∀ j, Summable (b j)) :
    Summable (total a b) := by
  unfold total
  exact (summable_finset_channels Finset.univ a (fun i _ => ha i)).add
    (summable_finset_channels Finset.univ b (fun j _ => hb j))

/-- Tsum of the total splits over the 35 + 9 channels. -/
theorem tsum_total (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (ha : ∀ i, Summable (a i)) (hb : ∀ j, Summable (b j)) :
    ∑' n, total a b n = (∑ i, ∑' n, a i n) + ∑ j, ∑' n, b j n := by
  unfold total
  rw [(summable_finset_channels Finset.univ a (fun i _ => ha i)).tsum_add
    (summable_finset_channels Finset.univ b (fun j _ => hb j)),
    tsum_finset_channels Finset.univ a (fun i _ => ha i),
    tsum_finset_channels Finset.univ b (fun j _ => hb j)]

/-- Other35 is summable iff the tail channels jointly are, given the
triangle channels are summable: signed cancellation is confined to the tail. -/
theorem summable_other35_iff (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ) :
    Summable (other35 a b) ↔ Summable (fun n => ∑ j, b j n) := by
  have : other35 a b = fun n => ∑ j, b j n :=
    funext (other35_eq_tail a b)
  rw [this]

/-- Total summable iff tail summable, when triangle channels are summable. -/
theorem summable_total_iff_tail (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (ha : ∀ i, Summable (a i)) :
    Summable (total a b) ↔ Summable (fun n => ∑ j, b j n) := by
  constructor
  · intro h
    have htri : Summable (fun n => ∑ i, a i n) :=
      summable_finset_channels Finset.univ a (fun i _ => ha i)
    have := h.sub htri
    simpa [total, add_sub_cancel_left] using this
  · intro h
    have htri : Summable (fun n => ∑ i, a i n) :=
      summable_finset_channels Finset.univ a (fun i _ => ha i)
    exact htri.add h

/-- Converse under nonnegativity: if every channel is nonnegative and the
total is summable, each triangle channel is summable. -/
theorem summable_tri_of_nonneg (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (ha0 : ∀ i n, 0 ≤ a i n) (hb0 : ∀ j n, 0 ≤ b j n)
    (h : Summable (total a b)) (i : Fin 35) :
    Summable (a i) := by
  apply Summable.of_nonneg_of_le (fun n => ha0 i n) _ h
  intro n
  unfold total
  have h1 : a i n ≤ ∑ k, a k n :=
    Finset.single_le_sum (fun k _ => ha0 k n) (Finset.mem_univ i)
  have h2 : 0 ≤ ∑ j, b j n :=
    Finset.sum_nonneg (fun j _ => hb0 j n)
  linarith

/-- Converse under nonnegativity for tail channels. -/
theorem summable_tail_of_nonneg (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (ha0 : ∀ i n, 0 ≤ a i n) (hb0 : ∀ j n, 0 ≤ b j n)
    (h : Summable (total a b)) (j : Fin 9) :
    Summable (b j) := by
  apply Summable.of_nonneg_of_le (fun n => hb0 j n) _ h
  intro n
  unfold total
  have h1 : b j n ≤ ∑ k, b k n :=
    Finset.single_le_sum (fun k _ => hb0 k n) (Finset.mem_univ j)
  have h2 : 0 ≤ ∑ i, a i n :=
    Finset.sum_nonneg (fun i _ => ha0 i n)
  linarith

/-- Summable iff channels, under nonnegativity of every channel. -/
theorem summable_total_iff_channels_of_nonneg
    (a : Fin 35 → ℕ → ℝ) (b : Fin 9 → ℕ → ℝ)
    (ha0 : ∀ i n, 0 ≤ a i n) (hb0 : ∀ j n, 0 ≤ b j n) :
    Summable (total a b) ↔
      (∀ i, Summable (a i)) ∧ ∀ j, Summable (b j) := by
  constructor
  · intro h
    exact ⟨fun i => summable_tri_of_nonneg a b ha0 hb0 h i,
      fun j => summable_tail_of_nonneg a b ha0 hb0 h j⟩
  · rintro ⟨ha, hb⟩
    exact summable_total a b ha hb

#print axioms summable_total_iff_channels_of_nonneg
#print axioms other35_eq_tail
#print axioms tsum_total

end BucketTriangleSignedTail
