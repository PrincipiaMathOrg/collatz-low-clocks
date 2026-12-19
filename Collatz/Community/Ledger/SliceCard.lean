import Mathlib
import Collatz.Community.Ledger.SliceMass

/-!
# Ones-slice cardinality is the binomial coefficient

Bulk ratio assembly, denominator side: the length-`H` Bool words with
exactly `k` ones number `Nat.choose H k` (Pascal recursion on the head
bit, matching the landed `allWords` recursion), and there are `2 ^ H`
length-`H` words in total.  Hence the landed exact slice mass
(`sum_mu_ones_slice`) is the binomial atom
`choose H k * p ^ k * (1 - p) ^ (H - k)`, that atom is at most `1`,
and the landed pigeonhole slice (`exists_slice_card_mul_pow_ge`) has
atom at least `1 / (H + 1)`.  Which slice the concrete assembly needs,
and any lower bound for its atom at the assembly's parameter, remains
paper-only.
-/

namespace TiltWeight

/-- The ones-slice of length-`H` words has cardinality `choose H k`. -/
theorem card_slice (H k : ℕ) :
    ((allWords H).filter (fun w => ones w = k)).card =
      Nat.choose H k := by
  induction H generalizing k with
  | zero =>
      cases k with
      | zero => decide
      | succ j => simp [allWords, ones]
  | succ n ih =>
      have hdisj : Disjoint ((allWords n).image (List.cons false))
          ((allWords n).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hw'
        simp at hv
      have hdisjf : Disjoint
          (((allWords n).image (List.cons false)).filter
            (fun w => ones w = k))
          (((allWords n).image (List.cons true)).filter
            (fun w => ones w = k)) :=
        hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hinj : ∀ a : Bool, ∀ T : Finset (List Bool),
          Set.InjOn (List.cons a) T := by
        intro a T x _ y _ hxy
        exact List.cons.inj hxy |>.2
      have hfalse :
          ((allWords n).image (List.cons false)).filter
              (fun w => ones w = k) =
            ((allWords n).filter (fun w => ones w = k)).image
              (List.cons false) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hk⟩
          exact ⟨u, ⟨hu, by simpa [ones] using hk⟩, rfl⟩
        · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
          exact ⟨⟨u, hu, rfl⟩, by simpa [ones] using hk⟩
      cases k with
      | zero =>
          have htrue :
              ((allWords n).image (List.cons true)).filter
                  (fun w => ones w = 0) = ∅ := by
            ext w
            constructor
            · intro hw
              obtain ⟨hw', hk⟩ := Finset.mem_filter.mp hw
              obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw'
              simp [ones] at hk
            · intro hw
              simp at hw
          rw [allWords, Finset.filter_union, hfalse, htrue,
            Finset.union_empty, Finset.card_image_of_injOn (hinj false _),
            ih]
          simp
      | succ j =>
          have htrue :
              ((allWords n).image (List.cons true)).filter
                  (fun w => ones w = j + 1) =
                ((allWords n).filter (fun w => ones w = j)).image
                  (List.cons true) := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨u, hu, rfl⟩, hk⟩
              refine ⟨u, ⟨hu, ?_⟩, rfl⟩
              have hk' : ones u + 1 = j + 1 := by simpa [ones] using hk
              omega
            · rintro ⟨u, ⟨hu, hk⟩, rfl⟩
              refine ⟨⟨u, hu, rfl⟩, ?_⟩
              simp [ones, hk]
          rw [allWords, Finset.filter_union,
            Finset.card_union_of_disjoint hdisjf, hfalse, htrue,
            Finset.card_image_of_injOn (hinj false _),
            Finset.card_image_of_injOn (hinj true _), ih, ih, add_comm]
          exact (Nat.choose_succ_succ n j).symm

/-- There are `2 ^ H` Bool words of length `H`. -/
theorem card_allWords (H : ℕ) : (allWords H).card = 2 ^ H := by
  induction H with
  | zero => simp [allWords]
  | succ n ih =>
      have hdisj : Disjoint ((allWords n).image (List.cons false))
          ((allWords n).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro w hw hw'
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hw'
        simp at hv
      have hinj : ∀ a : Bool,
          Set.InjOn (List.cons a) (allWords n) := by
        intro a x _ y _ hxy
        exact List.cons.inj hxy |>.2
      rw [allWords, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn (hinj false),
        Finset.card_image_of_injOn (hinj true), ih, pow_succ]
      ring

/-- Exact ones-slice mass in binomial-atom form. -/
theorem sum_mu_slice_choose (p : ℝ) (H k : ℕ) :
    (∑ w ∈ (allWords H).filter (fun w => ones w = k), mu p w) =
      Nat.choose H k * (p ^ k * (1 - p) ^ (H - k)) := by
  rw [sum_mu_ones_slice p _ ?_, card_slice]
  intro w hw
  obtain ⟨hwH, hwk⟩ := Finset.mem_filter.mp hw
  exact ⟨mem_allWords.mp hwH, hwk⟩

/-- The binomial atom is at most `1`. -/
theorem choose_mul_pow_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (H k : ℕ) :
    (Nat.choose H k : ℝ) * (p ^ k * (1 - p) ^ (H - k)) ≤ 1 := by
  have h := card_mul_pow_le_one hp0 hp1
    ((allWords H).filter (fun w => ones w = k)) (fun w hw => by
      obtain ⟨hwH, hwk⟩ := Finset.mem_filter.mp hw
      exact ⟨mem_allWords.mp hwH, hwk⟩)
  rwa [card_slice] at h

/-- Pigeonhole slice in binomial-atom form. -/
theorem exists_slice_choose_mul_pow_ge (p : ℝ) (H : ℕ) :
    ∃ k ≤ H, 1 / (H + 1 : ℝ) ≤
      Nat.choose H k * (p ^ k * (1 - p) ^ (H - k)) := by
  obtain ⟨k, hk, hge⟩ := exists_slice_card_mul_pow_ge p H
  exact ⟨k, hk, by rwa [card_slice] at hge⟩

end TiltWeight
