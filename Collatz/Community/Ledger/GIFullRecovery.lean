import Mathlib

/-!
# `G_I` full-recovery criterion, exact integer (`tau = t/4`) version
(delegate lean-69e32f22ef43, source n-a758b9c99a)

This is the exact-integer version explicitly allowed by the delegate:
`e = (t/4) * log_3 2`, `delta = log_3 (2^s / 3^q)`, and a word
`w : Fin u -> Bool` is good iff at every prefix `l = 1..u`, with
`o_l` ones in the first `l` letters,

  `2^(4s+t) * 3^(4*o_l) > 2^(4l) * 3^(4q)`

(the delegate's integer form of `e + delta + o_l - l*log_3 2 > 0`).
`G s q t u` counts the good words.

Proved: (1) `G` is monotone nondecreasing in `t`; (2) for `u >= 1`,
`G s q t u = 2^u` iff `2^(4s+t) > 2^(4u) * 3^(4q)` (the all-even
word at `l = u` is the minimum); (3a) under K2 `2^(s-u) < 3^q`,
`G s q 0 u < 2^u`.

AUDIT FLAG on delegate item (3): `G(0) >= 1` does NOT follow from K2
alone.  Counterexample `s = 2, u = 1, q = 2`: K2 holds
(`2^(2-1) = 2 < 9 = 3^2`) but both words fail at `t = 0`, so
`G 2 2 0 1 = 0` (`counterexample_K2_alone` below, by `decide`).
The all-odd word is good once the missing hypothesis `3^q < 2^s`
(i.e. `delta > 0`, true on the slope pieces of n-a758b9c99a) is
added: `all_odd_good_of_delta_pos`, hence `G_pos_of_delta_pos`.
No statement is weakened silently; the correction is explicit.

No axioms beyond the standard ones, no outside results assumed.
`kappa`/`G_I` must stay explicit in any assembly; S cover / StepOnS /
pointwise Q(B) / callbacks / ChartAsk remain open regardless.
-/

namespace CollatzConjecture.GIFullRecovery

/-- Ones in the first `l` letters of `w`. -/
def ones {u : ℕ} (w : Fin u → Bool) (l : ℕ) : ℕ :=
  ∑ i ∈ Finset.range l, if h : i < u then (if w ⟨i, h⟩ then 1 else 0) else 0

/-- Good word at `e = (t/4) * log_3 2`, exact integer form. -/
def Good (s q t u : ℕ) (w : Fin u → Bool) : Prop :=
  ∀ l ∈ Finset.Icc 1 u,
    2 ^ (4 * l) * 3 ^ (4 * q) < 2 ^ (4 * s + t) * 3 ^ (4 * ones w l)

instance (s q t u : ℕ) : DecidablePred (Good s q t u) :=
  fun w => by unfold Good; infer_instance

/-- `G_I` at `tau = t/4`: number of good words of length `u`. -/
def G (s q t u : ℕ) : ℕ :=
  (Finset.univ.filter (Good s q t u)).card

theorem ones_all_false {u l : ℕ} :
    ones (fun _ : Fin u => false) l = 0 := by
  simp [ones]

theorem ones_all_true {u l : ℕ} (hl : l ≤ u) :
    ones (fun _ : Fin u => true) l = l := by
  unfold ones
  rw [Finset.sum_eq_card_nsmul (s := Finset.range l) (b := 1)]
  · simp
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [show i < u by omega]

/-- (1) Goodness, hence `G`, is monotone in `t`. -/
theorem good_mono_t {s q t₁ t₂ u : ℕ} (ht : t₁ ≤ t₂) {w : Fin u → Bool}
    (h : Good s q t₁ u w) : Good s q t₂ u w := by
  intro l hl
  refine lt_of_lt_of_le (h l hl) ?_
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (by norm_num)
  omega

theorem G_mono_t {s q t₁ t₂ u : ℕ} (ht : t₁ ≤ t₂) :
    G s q t₁ u ≤ G s q t₂ u := by
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact good_mono_t ht hw

theorem card_univ_words (u : ℕ) :
    (Finset.univ : Finset (Fin u → Bool)).card = 2 ^ u := by
  simp [Fintype.card_fun]

/-- (2), sufficiency: the criterion makes every word good.  The
all-even word at `l = u` is the minimum, so no prefix can fail. -/
theorem good_all_of_criterion {s q t u : ℕ}
    (hc : 2 ^ (4 * u) * 3 ^ (4 * q) < 2 ^ (4 * s + t))
    (w : Fin u → Bool) : Good s q t u w := by
  intro l hl
  rw [Finset.mem_Icc] at hl
  calc 2 ^ (4 * l) * 3 ^ (4 * q)
      ≤ 2 ^ (4 * u) * 3 ^ (4 * q) := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by norm_num)
        omega
    _ < 2 ^ (4 * s + t) := hc
    _ ≤ 2 ^ (4 * s + t) * 3 ^ (4 * ones w l) :=
        Nat.le_mul_of_pos_right _ (by positivity)

/-- (2), necessity: if the criterion fails, the all-even word fails
at `l = u`. -/
theorem not_good_all_false_of_not_criterion {s q t u : ℕ} (hu : 1 ≤ u)
    (hc : ¬ 2 ^ (4 * u) * 3 ^ (4 * q) < 2 ^ (4 * s + t)) :
    ¬ Good s q t u (fun _ : Fin u => false) := by
  intro h
  have h' := h u (by simp [hu])
  rw [ones_all_false] at h'
  simp at h'
  exact hc h'

/-- (2) Full-recovery criterion. -/
theorem G_eq_full_iff {s q t u : ℕ} (hu : 1 ≤ u) :
    G s q t u = 2 ^ u ↔ 2 ^ (4 * u) * 3 ^ (4 * q) < 2 ^ (4 * s + t) := by
  constructor
  · intro hG
    by_contra hc
    have hlt : G s q t u < 2 ^ u := by
      unfold G
      rw [← card_univ_words u]
      apply Finset.card_lt_card
      constructor
      · exact Finset.filter_subset _ _
      · intro hsub
        have hmem := hsub (Finset.mem_univ (fun _ : Fin u => false))
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact not_good_all_false_of_not_criterion hu hc hmem
    omega
  · intro hc
    unfold G
    rw [Finset.filter_true_of_mem]
    · exact card_univ_words u
    · intro w _
      exact good_all_of_criterion hc w

theorem G_le_full (s q t u : ℕ) : G s q t u ≤ 2 ^ u := by
  unfold G
  rw [← card_univ_words u]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- (3a) Under K2 alone, `G(0) < 2^u`: the all-even word is excluded. -/
theorem G_lt_full_of_K2 {s q u : ℕ} (hu : 1 ≤ u)
    (hK2 : 2 ^ (s - u) < 3 ^ q) : G s q 0 u < 2 ^ u := by
  have hbase : 2 ^ s < 2 ^ u * 3 ^ q := by
    by_cases hus : u ≤ s
    · calc 2 ^ s = 2 ^ u * 2 ^ (s - u) := by
            rw [← pow_add, Nat.add_sub_cancel' hus]
        _ < 2 ^ u * 3 ^ q :=
            (Nat.mul_lt_mul_left (show 0 < 2 ^ u by positivity)).mpr hK2
    · calc 2 ^ s < 2 ^ u :=
            Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ ≤ 2 ^ u * 3 ^ q :=
            Nat.le_mul_of_pos_right _ (by positivity)
  have hcrit : ¬ 2 ^ (4 * u) * 3 ^ (4 * q) < 2 ^ (4 * s + 0) := by
    intro hc
    have h4 : (2 ^ s) ^ 4 < (2 ^ u * 3 ^ q) ^ 4 :=
      Nat.pow_lt_pow_left hbase (by norm_num)
    have e1 : (2 ^ s) ^ 4 = 2 ^ (4 * s + 0) := by
      rw [← pow_mul]; ring_nf
    have e2 : (2 ^ u * 3 ^ q) ^ 4 = 2 ^ (4 * u) * 3 ^ (4 * q) := by
      rw [mul_pow, ← pow_mul, ← pow_mul]; ring_nf
    omega
  have hle := G_le_full s q 0 u
  have hne : G s q 0 u ≠ 2 ^ u := by
    intro hG
    exact hcrit ((G_eq_full_iff hu).mp hG)
  omega

/-- (3b, corrected) With the missing hypothesis `3^q < 2^s`
(`delta > 0`), the all-odd word is good at `t = 0`. -/
theorem all_odd_good_of_delta_pos {s q u : ℕ} (hδ : 3 ^ q < 2 ^ s) :
    Good s q 0 u (fun _ : Fin u => true) := by
  intro l hl
  rw [Finset.mem_Icc] at hl
  rw [ones_all_true hl.2]
  have h1 : 3 ^ (4 * q) < 2 ^ (4 * s) := by
    have h := Nat.pow_lt_pow_left hδ (by norm_num : 4 ≠ 0)
    rwa [← pow_mul, ← pow_mul, Nat.mul_comm q 4, Nat.mul_comm s 4] at h
  calc 2 ^ (4 * l) * 3 ^ (4 * q)
      ≤ 3 ^ (4 * l) * 3 ^ (4 * q) := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_left (by norm_num) _
    _ < 3 ^ (4 * l) * 2 ^ (4 * s) :=
        (Nat.mul_lt_mul_left (show 0 < 3 ^ (4 * l) by positivity)).mpr h1
    _ = 2 ^ (4 * s + 0) * 3 ^ (4 * l) := by ring

theorem G_pos_of_delta_pos {s q u : ℕ} (hδ : 3 ^ q < 2 ^ s) :
    1 ≤ G s q 0 u := by
  unfold G
  rw [Finset.one_le_card]
  exact ⟨fun _ : Fin u => true, by
    simp [all_odd_good_of_delta_pos hδ]⟩

/-- Delegate item (3) as stated is false: K2 holds at
`s = 2, u = 1, q = 2` but `G = 0`, so `G(0) >= 1` needs `delta > 0`
(or an equivalent slope hypothesis), as in
`G_pos_of_delta_pos`. -/
theorem counterexample_K2_alone :
    2 ^ (2 - 1) < 3 ^ 2 ∧ G 2 2 0 1 = 0 := by
  decide

#print axioms G_mono_t
#print axioms G_eq_full_iff
#print axioms G_lt_full_of_K2
#print axioms G_pos_of_delta_pos
#print axioms counterexample_K2_alone

end CollatzConjecture.GIFullRecovery
