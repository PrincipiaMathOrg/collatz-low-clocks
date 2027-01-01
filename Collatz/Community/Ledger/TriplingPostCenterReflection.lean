import Collatz.Community.Ledger.TriplingPostCenterMismatch

/-!
# Post-center tail: the reflection lower bound

Item 5 of findings n-421b5da6fb for the fair-bit chain of n-c1d3deb826
(`TriplingPostCenterMismatch.child`): among the `2^n` bit strings read from the state `(4, 10)`,
at least `2^n Pr(-3 ≤ S_n ≤ 4)` avoid the equality state `(0, 0)`, where `S_n` is the simple
symmetric walk from `0`.

* `ends lo hi n s`: number of `n`-step `±1` paths from `s` ending in `[lo, hi]`.
* `stay n i`: number of `n`-step `±1` paths from `i` staying positive.
* `stay_eq`: reflection, `stay n i = ends (1-i) i n 0` for `i ≥ 0`.
* `surv n s`: number of `n`-bit strings whose chain from `s` avoids `(0, 0)`.
* `stay_le_surv`, `reflection_lower`: `ends (-3) 4 n 0 ≤ surv n (4, 10)`.
-/
namespace CollatzConjecture.TriplingPostCenterReflection

open CollatzConjecture.TriplingPostCenterMismatch

/-- Number of `n`-step `±1` paths from `s` that end in `[lo, hi]`. -/
def ends (lo hi : ℤ) : ℕ → ℤ → ℕ
  | 0, s => if lo ≤ s ∧ s ≤ hi then 1 else 0
  | n + 1, s => ends lo hi n (s - 1) + ends lo hi n (s + 1)

theorem ends_shift (lo hi : ℤ) (n : ℕ) (s t : ℤ) :
    ends lo hi n (s + t) = ends (lo - t) (hi - t) n s := by
  induction n generalizing s with
  | zero =>
    have : (lo ≤ s + t ∧ s + t ≤ hi) ↔ (lo - t ≤ s ∧ s ≤ hi - t) := by omega
    simp only [ends, this]
  | succ n ih =>
    simp only [ends]
    rw [show s + t - 1 = (s - 1) + t by ring, show s + t + 1 = (s + 1) + t by ring, ih, ih]

theorem ends_add (a b c : ℤ) (h1 : a ≤ b + 1) (h2 : b ≤ c) (n : ℕ) (s : ℤ) :
    ends a b n s + ends (b + 1) c n s = ends a c n s := by
  induction n generalizing s with
  | zero => simp only [ends]; split_ifs <;> omega
  | succ n ih =>
    simp only [ends]
    rw [← ih (s - 1), ← ih (s + 1)]
    omega

theorem ends_empty (lo hi : ℤ) (h : hi < lo) (n : ℕ) (s : ℤ) : ends lo hi n s = 0 := by
  induction n generalizing s with
  | zero => simp only [ends]; rw [if_neg (by omega)]
  | succ n ih => simp only [ends, ih]

/-- Number of `n`-step `±1` paths from `i` all of whose positions (the start included) are
positive. -/
def stay : ℕ → ℤ → ℕ
  | 0, i => if 0 < i then 1 else 0
  | n + 1, i => if 0 < i then stay n (i - 1) + stay n (i + 1) else 0

/-- Reflection principle: staying positive for `n` steps from `i` has the count of ending in
`[1-i, i]` from `0`. -/
theorem stay_eq (n : ℕ) (i : ℤ) (hi : 0 ≤ i) : stay n i = ends (1 - i) i n 0 := by
  induction n generalizing i with
  | zero =>
    have : (1 - i ≤ 0 ∧ (0 : ℤ) ≤ i) ↔ 0 < i := by omega
    simp only [stay, ends, this]
  | succ n ih =>
    by_cases h : 0 < i
    · have r1 : ends (1 - i) i n (0 - 1) = ends (2 - i) (i + 1) n 0 := by
        have := ends_shift (1 - i) i n 0 (-1)
        rw [show (0 : ℤ) + -1 = 0 - 1 by norm_num, show 1 - i - -1 = 2 - i by ring,
          show i - -1 = i + 1 by ring] at this
        exact this
      have r2 : ends (1 - i) i n (0 + 1) = ends (-i) (i - 1) n 0 := by
        have := ends_shift (1 - i) i n 0 1
        rw [show 1 - i - 1 = -i by ring] at this
        exact this
      have a1 := ends_add (2 - i) (i - 1) (i + 1) (by omega) (by omega) n 0
      have a2 := ends_add (-i) (i - 1) (i + 1) (by omega) (by omega) n 0
      simp only [stay, ends, if_pos h]
      rw [ih (i - 1) (by omega), ih (i + 1) (by omega), show 1 - (i - 1) = 2 - i by ring,
        show 1 - (i + 1) = -i by ring, r1, r2]
      omega
    · have i0 : i = 0 := by omega
      subst i0
      simp only [stay, if_neg h]
      exact (ends_empty _ _ (by norm_num) _ _).symm

theorem stay_succ_le (n : ℕ) (i : ℤ) : stay (n + 1) i ≤ 2 * stay n i := by
  induction n generalizing i with
  | zero => simp only [stay]; split_ifs <;> omega
  | succ n ih =>
    by_cases h : 0 < i
    · have e1 : ∀ m, stay (m + 1) i = stay m (i - 1) + stay m (i + 1) := fun m => by
        rw [stay, if_pos h]
      have a := ih (i - 1)
      have b := ih (i + 1)
      rw [e1 (n + 1), e1 n]
      omega
    · have e0 : ∀ m, stay (m + 1) i = 0 := fun m => by rw [stay, if_neg h]
      rw [e0 (n + 1)]
      exact Nat.zero_le _

/-- Number of `n`-bit strings whose chain from `s` is not at the equality state `(0, 0)` at any
of its `n + 1` states (that state is absorbing). -/
def surv : ℕ → ℕ × ℤ → ℕ
  | 0, s => if s = (0, 0) then 0 else 1
  | n + 1, s => if s = (0, 0) then 0 else surv n (child s false) + surv n (child s true)

theorem child_absorbing (e : Bool) : child (0, 0) e = (0, 0) := by
  cases e <;> simp [child]

theorem child_odd_false_fst (d : ℕ) (z : ℤ) (h : z % 2 = 1) :
    (child (d, z) false).1 = d + 1 := by
  simp [child, h]

theorem child_odd_true_fst (d : ℕ) (hd : d ≠ 0) (z : ℤ) (h : z % 2 = 1) :
    (child (d, z) true).1 = d - 1 := by
  simp [child, h, hd]

/-- The chain survives at least as often as its exponent walk stays positive. -/
theorem stay_le_surv (n : ℕ) (s : ℕ × ℤ) : stay n (s.1 : ℤ) ≤ surv n s := by
  induction n generalizing s with
  | zero =>
    obtain ⟨d, z⟩ := s
    by_cases hd : d = 0
    · subst hd; simp [stay]
    · have hs : ¬ ((d, z) = ((0 : ℕ), (0 : ℤ))) := by simp [hd]
      simp only [stay, surv, if_neg hs]
      split_ifs <;> omega
  | succ n ih =>
    obtain ⟨d, z⟩ := s
    by_cases hd : d = 0
    · subst hd; simp [stay]
    · have hs : ¬ ((d, z) = ((0 : ℕ), (0 : ℤ))) := by simp [hd]
      have hpos : (0 : ℤ) < (d : ℤ) := by omega
      have es : surv (n + 1) (d, z) = surv n (child (d, z) false) + surv n (child (d, z) true) := by
        rw [surv, if_neg hs]
      have a := ih (child (d, z) false)
      have b := ih (child (d, z) true)
      show stay (n + 1) (d : ℤ) ≤ surv (n + 1) (d, z)
      rw [es]
      rcases Int.emod_two_eq_zero_or_one z with h | h
      · rw [child_even d z false h] at a
        rw [child_even d z true h] at b
        have := stay_succ_le n (d : ℤ)
        omega
      · rw [child_odd_false_fst d z h] at a
        rw [child_odd_true_fst d hd z h] at b
        have c1 : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := by omega
        have c2 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by omega
        rw [c1] at b
        rw [c2] at a
        have e1 : stay (n + 1) (d : ℤ) = stay n ((d : ℤ) - 1) + stay n ((d : ℤ) + 1) := by
          rw [stay, if_pos hpos]
        omega

/-- Lower tail of n-421b5da6fb: from `(4, 10)`, at least `2^n Pr(-3 ≤ S_n ≤ 4)` of the `2^n`
bit strings avoid equality. -/
theorem reflection_lower (n : ℕ) : ends (-3) 4 n 0 ≤ surv n (4, 10) := by
  have e : stay n 4 = ends (-3) 4 n 0 := by
    have := stay_eq n 4 (by norm_num)
    norm_num at this
    exact this
  have h := stay_le_surv n (4, 10)
  simp only [Nat.cast_ofNat] at h
  rw [e] at h
  exact h

theorem surv_le (n : ℕ) (s : ℕ × ℤ) : surv n s ≤ 2 ^ n := by
  induction n generalizing s with
  | zero => simp only [surv]; split_ifs <;> simp
  | succ n ih =>
    simp only [surv]
    split_ifs
    · exact Nat.zero_le _
    · have a := ih (child s false)
      have b := ih (child s true)
      rw [pow_succ]
      omega

#print axioms stay_eq
#print axioms stay_le_surv
#print axioms reflection_lower
end CollatzConjecture.TriplingPostCenterReflection
