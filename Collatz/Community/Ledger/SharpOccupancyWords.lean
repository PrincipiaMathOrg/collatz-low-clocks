import Mathlib

namespace CollatzConjecture.SharpOccupancyWords

variable {α : Type*}

def weight (f : α → ℝ) (w : List α) : ℝ := (w.map f).sum

@[simp] theorem weight_append (f : α → ℝ) (a b : List α) :
    weight f (a ++ b) = weight f a + weight f b := by
  simp [weight]

def Good (f : α → ℝ) (w : List α) : Prop :=
  ∀ a b, w = a ++ b → 0 ≤ weight f a

/-- Cut a word at a minimum-weight prefix, then read the suffix first. -/
theorem good_split (f : α → ℝ) (w : List α) (hw : 0 ≤ weight f w) :
    ∃ a b, w = a ++ b ∧ Good f (b ++ a) := by
  classical
  let s := Finset.range (w.length + 1)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun j => weight f (w.take j)) hs
  let a := w.take i
  let b := w.drop i
  have hab : w = a ++ b := (List.take_append_drop i w).symm
  have low (x y : List α) (h : w = x ++ y) : weight f a ≤ weight f x := by
    have hx : x.length ∈ s := Finset.mem_range.mpr (by simp [h])
    have hh := hmin x.length hx
    change weight f a ≤ weight f (w.take x.length) at hh
    simpa only [h, List.take_left] using hh
  refine ⟨a, b, hab, ?_⟩
  intro x y heq
  rcases List.append_eq_append_iff.mp heq with ⟨t, hxt, hat⟩ | ⟨t, hbt, _⟩
  · have hpre := low t (y ++ b) (by rw [hab, hat, List.append_assoc])
    rw [hab, weight_append] at hw
    rw [hxt, weight_append]
    linarith
  · have hpre := low (a ++ x) t (by rw [hab, hbt, List.append_assoc])
    rw [weight_append] at hpre
    linarith

/-- On a rotation-closed family of positive-length words with nonnegative
total weight, at least one word in every m is good, counting distinct words. -/
theorem card_le_length_mul_good (f : α → ℝ) (W : Finset (List α)) (m : ℕ)
    (hm : 0 < m) (hlen : ∀ w ∈ W, List.length w = m)
    (htotal : ∀ w ∈ W, 0 ≤ weight f w)
    (hrot : ∀ w ∈ W, ∀ j, List.rotate w j ∈ W) :
    W.card ≤ m * (@Finset.filter _ (Good f) (Classical.decPred _) W).card := by
  classical
  let G := W.filter (Good f)
  let pairs := G ×ˢ Finset.range m
  let readPair := fun p : List α × ℕ => p.1.rotate p.2
  have cover : W ⊆ pairs.image readPair := by
    intro w hw
    obtain ⟨a, b, hab, hg⟩ := good_split f w (htotal w hw)
    have hlen' : (b ++ a).length = m := by
      simpa [hab, Nat.add_comm] using hlen w hw
    have hmem := hrot w hw a.length
    rw [hab, List.rotate_append_length_eq] at hmem
    refine Finset.mem_image.mpr ⟨(b ++ a, b.length % m), ?_, ?_⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hmem, hg⟩,
        Finset.mem_range.mpr (Nat.mod_lt _ hm)⟩
    · change (b ++ a).rotate (b.length % m) = w
      rw [← hlen', List.rotate_mod, List.rotate_append_length_eq, ← hab]
  calc
    W.card ≤ (pairs.image readPair).card := Finset.card_le_card cover
    _ ≤ pairs.card := Finset.card_image_le
    _ = _ := by simp [pairs, G, Nat.mul_comm]

end CollatzConjecture.SharpOccupancyWords
#print axioms CollatzConjecture.SharpOccupancyWords.card_le_length_mul_good
