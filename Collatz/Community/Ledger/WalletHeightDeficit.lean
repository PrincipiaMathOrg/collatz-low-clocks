import Mathlib

/-! Height-deficit drift bound (n-a331a7ad78; height F after Kelvin n-c2089dfaa4).
`step` is the shortcut 3x-1 map. -/

namespace CollatzConjecture.WalletHeightDeficit
open Finset

/-- The height `F`. -/
def F : ℕ → ℕ
  | 2 => 40
  | 3 => 60
  | 4 => 90
  | m => 27 * (m - 1)

/-- The shortcut `3x-1` step. -/
def step (m : ℕ) : ℕ := if Odd m then (3 * m - 1) / 2 else m / 2

lemma F_big (m : ℕ) (h : 5 ≤ m) : F m = 27 * (m - 1) := by
  unfold F; split <;> omega

/-- (1) Odd steps multiply the height by `3/2`. -/
theorem odd_step (m : ℕ) (ho : Odd m) (h3 : 3 ≤ m) : 2 * F (step m) = 3 * F m := by
  have hs : step m = (3 * m - 1) / 2 := by simp [step, ho]
  obtain ⟨k, rfl⟩ := ho
  rw [hs]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · obtain rfl : k = 1 := by omega
    decide
  · rw [F_big _ (by omega), F_big _ (by omega)]; omega

/-- (2) Large even steps keep at least `(4/9)(11/10)` of the height. -/
theorem even_step_large (m : ℕ) (he : Even m) (h : 46 ≤ m) : 22 * F m ≤ 45 * F (m / 2) := by
  obtain ⟨k, rfl⟩ := he
  rw [F_big _ (by omega), F_big _ (by omega)]; omega

/-- (3) Every even step from `m ≥ 4` keeps at least `4/9` of the height. -/
theorem even_step (m : ℕ) (he : Even m) (h : 4 ≤ m) : 4 * F m ≤ 9 * F (m / 2) := by
  obtain ⟨k, rfl⟩ := he
  rcases Nat.lt_or_ge k 5 with hk | hk
  · have hk2 : 2 ≤ k := by omega
    interval_cases k <;> decide
  · rw [F_big _ (by omega), F_big _ (by omega)]; omega

/-- Kernel-fast step. -/
def stepB (m : ℕ) : ℕ := if m % 2 == 1 then (3 * m - 1) / 2 else m / 2

lemma stepB_eq (m : ℕ) : stepB m = step m := by
  unfold stepB step
  rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h, Nat.odd_iff]

/-- The first twenty forward points of `m`. -/
def orb (m : ℕ) : List ℕ := (List.range 20).map fun n => stepB^[n + 1] m

/-- The even starts that never return. -/
def starts : List ℕ := [4,6,8,12,14,16,18,20,22,24,26,28,30,32,36,38,40,42,44]

lemma starts_cert : starts.all (fun m =>
    !((orb m).contains m) && (orb m).all fun x => (orb m).contains (stepB x)) = true := by
  decide +kernel

lemma closed_iter {S : ℕ → Prop} (hS : ∀ x, S x → S (step x)) {m : ℕ} (hm : S (step m)) :
    ∀ n, S (step^[n + 1] m) := by
  intro n
  induction n with
  | zero => simpa using hm
  | succ n ih => rw [Function.iterate_succ_apply']; exact hS _ ih

lemma no_return_of_mem (m : ℕ) (hm : m ∈ starts) (n : ℕ) : step^[n + 1] m ≠ m := by
  have c := List.all_eq_true.mp starts_cert m hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.elem_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at c
  obtain ⟨notm, clos⟩ := c
  have hS : ∀ x, x ∈ orb m → step x ∈ orb m := fun x hx => by rw [← stepB_eq]; exact clos x hx
  have h0 : step m ∈ orb m := List.mem_map.mpr ⟨0, by simp, by simp [stepB_eq]⟩
  intro e
  have hn := closed_iter hS h0 n
  rw [e] at hn
  exact notm hn

/-- (4) Even `m ∈ [4,44]` outside `{10,34}` never returns under `step`. -/
theorem no_return (m : ℕ) (he : Even m) (h4 : 4 ≤ m) (h44 : m ≤ 44) (h10 : m ≠ 10)
    (h34 : m ≠ 34) (n : ℕ) (hn : 0 < n) : step^[n] m ≠ m := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  apply no_return_of_mem
  obtain ⟨k, rfl⟩ := he
  have hk1 : 2 ≤ k := by omega
  have hk2 : k ≤ 22 := by omega
  unfold starts
  interval_cases k <;> simp_all

/-- `10` and `34` do return. -/
theorem returns : step^[3] 10 = 10 ∧ step^[11] 34 = 34 := by
  simp only [← funext stepB_eq]; decide

/-! (5) Counting consequence along a finite tail `m 0, …, m t` with `m (i+1) = step (m i)`. -/

/-- Even times. -/
def evens (m : ℕ → ℕ) (t : ℕ) := (range t).filter fun i => Even (m i)
/-- Exceptional times `m i ∈ {10, 34}`. -/
def exc (m : ℕ → ℕ) (t : ℕ) := (range t).filter fun i => m i = 10 ∨ m i = 34
/-- Good even times, where (2) applies. -/
def good (m : ℕ → ℕ) (t : ℕ) := (range t).filter fun i => Even (m i) ∧ 46 ≤ m i
/-- Low non-exceptional even times. -/
def low (m : ℕ → ℕ) (t : ℕ) :=
  (range t).filter fun i => Even (m i) ∧ m i ≤ 44 ∧ m i ≠ 10 ∧ m i ≠ 34

lemma tail_iter {m : ℕ → ℕ} {t : ℕ} (hs : ∀ i < t, m (i + 1) = step (m i)) :
    ∀ i k, i + k ≤ t → m (i + k) = step^[k] (m i)
  | _, 0, _ => rfl
  | i, k + 1, h => by
    rw [Function.iterate_succ_apply', ← tail_iter hs i k (by omega), ← add_assoc,
      hs _ (by omega)]

theorem low_card {m : ℕ → ℕ} {t : ℕ} (hm : ∀ i ≤ t, 2 ≤ m i)
    (hs : ∀ i < t, m (i + 1) = step (m i)) : (low m t).card ≤ 19 := by
  have hL : ((range 45).filter fun x => Even x ∧ 4 ≤ x ∧ x ≠ 10 ∧ x ≠ 34).card = 19 := by
    decide
  rw [← hL]
  apply card_le_card_of_injOn m
  · intro i hi
    simp only [low, coe_filter, mem_range] at hi
    obtain ⟨hit, he, h44, h10, h34⟩ := hi
    have h4 : 4 ≤ m i := by
      by_contra hc
      have h2 : m i = 2 := by obtain ⟨k, hk⟩ := he; have := hm i hit.le; omega
      have h1 := hm (i + 1) hit
      rw [hs i hit, h2] at h1
      revert h1; decide
    simp only [coe_filter, mem_range]
    exact ⟨by omega, he, h4, h10, h34⟩
  · have key : ∀ i ∈ low m t, ∀ j ∈ low m t, i < j → m i ≠ m j := by
      intro i hi j hj hij e
      simp only [low, mem_filter, mem_range] at hi hj
      obtain ⟨hit, he, h44, h10, h34⟩ := hi
      have h4 : 4 ≤ m i := by
        by_contra hc
        have h2 : m i = 2 := by obtain ⟨k, hk⟩ := he; have := hm i hit.le; omega
        have h1 := hm (i + 1) hit
        rw [hs i hit, h2] at h1
        revert h1; decide
      have hk := tail_iter hs i (j - i) (by omega)
      rw [show i + (j - i) = j by omega, ← e] at hk
      exact no_return _ he h4 h44 h10 h34 (j - i) (by omega) hk.symm
    intro i hi j hj e
    rcases lt_trichotomy i j with h | h | h
    · exact absurd e (key i hi j hj h)
    · exact h
    · exact absurd e.symm (key j hj i hi h)

/-- (5) At most 19 even times are low and non-exceptional, so at least
`#evens - #exc - 19` even times satisfy the ratio bound (2). -/
theorem evens_le {m : ℕ → ℕ} {t : ℕ} (hm : ∀ i ≤ t, 2 ≤ m i)
    (hs : ∀ i < t, m (i + 1) = step (m i)) :
    (evens m t).card ≤ (exc m t).card + 19 + (good m t).card := by
  have sub : evens m t ⊆ exc m t ∪ low m t ∪ good m t := by
    intro i hi
    simp only [evens, exc, low, good, mem_union, mem_filter, mem_range] at hi ⊢
    obtain ⟨hit, he⟩ := hi
    have h45 : m i ≠ 45 := fun h => by rw [h] at he; revert he; decide
    by_cases hx : m i = 10 ∨ m i = 34
    · exact Or.inl (Or.inl ⟨hit, hx⟩)
    · rcases Nat.lt_or_ge (m i) 45 with hl | hl
      · exact Or.inl (Or.inr ⟨hit, he, by omega, by omega, by omega⟩)
      · exact Or.inr ⟨hit, he, by omega⟩
  have := card_le_card sub
  have := card_union_le (exc m t ∪ low m t) (good m t)
  have := card_union_le (exc m t) (low m t)
  have := low_card hm hs
  omega

theorem good_lower {m : ℕ → ℕ} {t : ℕ} (hm : ∀ i ≤ t, 2 ≤ m i)
    (hs : ∀ i < t, m (i + 1) = step (m i)) :
    (evens m t).card - (exc m t).card - 19 ≤ (good m t).card := by
  have := evens_le hm hs; omega

/-- Each good time pays the ratio bound (2) on its step. -/
theorem good_ratio {m : ℕ → ℕ} {t : ℕ} (hs : ∀ i < t, m (i + 1) = step (m i))
    (i : ℕ) (hi : i ∈ good m t) : 22 * F (m i) ≤ 45 * F (m (i + 1)) := by
  simp only [good, mem_filter, mem_range] at hi
  obtain ⟨hit, he, h46⟩ := hi
  have : step (m i) = m i / 2 := by simp [step, Nat.not_odd_iff_even.mpr he]
  rw [hs i hit, this]
  exact even_step_large _ he h46

end CollatzConjecture.WalletHeightDeficit
