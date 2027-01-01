import Mathlib
import Collatz.Community.Ledger.Mersenne9013LetterSemantics
import Collatz.Community.Ledger.Mersenne9013ByDepth
import Collatz.Community.Ledger.Mersenne9013ByDepth16

/-!
# Row 9013: the depth ≤ 16 word family of n-c0bca94b4a (n-ec0b39c272)

Using the kernel enumeration `byDepth k = []` (`1 ≤ k ≤ 16`, `k ≠ 10`) and
`byDepth 10 = [(10, 23, 8802998)]`:

* `deep_family_unique`: every screened fractional path with `1 ≤ k ≤ 16` is the realized
  shallow candidate `(23, 10, 8802998)`;
* `deep_family_empty`, `hsum_deep`, `counting_form_deep`: a finite word family whose end vertices
  are screened and deep (`k + 2 ≥ 14`) is empty, so `hsum` of
  `Mersenne9013Letters.counting_form_words` holds and only `F` and the terminal mass remain;
* `hsum_fails_with_shallow`, `conclusion_fails_with_shallow`: if the family contains the shallow
  word `wR` from `rootR`, `hsum` fails and the `0.265·3^m` conclusion fails, since that word is
  admitted at every parameter.

So the 0.265 obstruction rests entirely on excluding the shallow candidate by a non-gate
argument. Mathematics: @JulianJuan (n-ec0b39c272).
-/

namespace CollatzConjecture.Mersenne9013Family
open Mersenne9013Forest Mersenne9013Letters Mersenne9013Transfer Mersenne9013GateCount
  Mersenne9013GateUnion Mersenne9013ByDepth

/-- Every depth `1 ≤ k ≤ 16` other than `10` is empty. -/
theorem byDepth_deep_nil {k : ℕ} (h1 : 1 ≤ k) (h16 : k ≤ 16) (h10 : k ≠ 10) :
    byDepth k = [] := by
  interval_cases k
  · exact byDepth_1
  · exact byDepth_2
  · exact byDepth_3
  · exact byDepth_4
  · exact byDepth_5
  · exact byDepth_6
  · exact byDepth_7
  · exact byDepth_8
  · exact byDepth_9
  · exact absurd rfl h10
  · exact byDepth_11
  · exact byDepth_12
  · exact byDepth_13
  · exact byDepth_14
  · exact byDepth_15
  · exact byDepth_16

/-- At depth `k ≤ 16` the price `2^u ≤ 144·3^k` forces `u < 33`. -/
theorem u_lt_of_price {u k : ℕ} (h16 : k ≤ 16) (price : 2 ^ u ≤ 144 * 3 ^ k) : u < 33 := by
  by_contra h
  push_neg at h
  have a : 2 ^ 33 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) h
  have b : 3 ^ k ≤ 3 ^ 16 := Nat.pow_le_pow_right (by norm_num) h16
  have c : 2 ^ 33 ≤ 144 * 3 ^ 16 := le_trans a (le_trans price (Nat.mul_le_mul_left _ b))
  norm_num at c

/-- **Uniqueness.** Every screened fractional path of the signed forest with `1 ≤ k ≤ 16`
is the realized shallow candidate `(u, k, p) = (23, 10, 8802998)`. -/
theorem deep_family_unique {u k p : ℕ} (path : FractionalPath u k p) (h1 : 1 ≤ k)
    (h16 : k ≤ 16) (price : 2 ^ u ≤ 144 * 3 ^ k)
    (dyadic : p % 16 = binary k) (triadic : p % modulus k = ternary k u) :
    k = 10 ∧ u = 23 ∧ p = 8802998 := by
  obtain ⟨_, bound, ok⟩ := path_sound path
  have hu := u_lt_of_price h16 price
  have ku : k + 4 ≤ u := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact extra_bits path
  have mem := candidate_mem k u p (by omega) hu ku price bound dyadic triadic ok
  by_cases h10 : k = 10
  · subst h10
    rw [byDepth_10] at mem
    have e := List.mem_singleton.mp mem
    simp only [Prod.mk.injEq] at e
    refine ⟨rfl, ?_, ?_⟩ <;> omega
  · rw [byDepth_deep_nil h1 h16 h10] at mem
    simp at mem

/-- The screen of n-c0bca94b4a at an end vertex. -/
def Screened (v : Vtx) : Prop :=
  FractionalPath v.u v.k v.p ∧ 1 ≤ v.k ∧ v.k ≤ 16 ∧ 2 ^ v.u ≤ 144 * 3 ^ v.k ∧
    v.p % 16 = binary v.k ∧ v.p % modulus v.k = ternary v.k v.u

theorem screened_realized : Screened (run wR rootR) := by
  rw [realized_run]
  unfold Screened
  obtain ⟨a, b, c⟩ := surviving_screen
  exact ⟨realized, by decide, by decide, a, b, c⟩

/-- **The deep family is empty.** A finite family of (word, root) pairs whose end vertices are
all screened and deep (`k + 2 ≥ 14`, i.e. a gate finer than the cylinder) has no member. -/
theorem deep_family_empty {ι : Type*} (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (scr : ∀ i ∈ W, Screened (run (word i) (root i)))
    (deep : ∀ i ∈ W, 14 ≤ (run (word i) (root i)).k + 2) : W = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have s := scr i hi
  unfold Screened at s
  obtain ⟨path, h1, h16, price, dy, tr⟩ := s
  have e := (deep_family_unique path h1 h16 price dy tr).1
  have d := deep i hi
  omega

/-- **`hsum` holds on every screened deep family** (it is empty). -/
theorem hsum_deep {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (scr : ∀ i ∈ W, Screened (run (word i) (root i)))
    (deep : ∀ i ∈ W, 14 ≤ (run (word i) (root i)).k + 2) (F : ℚ) (hF0 : 0 ≤ F) :
    ((∑ i ∈ W, 3 ^ (14 + m - max 14 ((run (word i) (root i)).k + 2)) : ℕ) : ℚ) ≤
      216 * F * 3 ^ m := by
  rw [deep_family_empty W word root scr deep]
  simp only [Finset.sum_empty, Nat.cast_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hF0) (by positivity)

open Classical in
/-- **`counting_form_words` with `hsum` discharged** on a screened deep family: only `F`
and the terminal mass remain as hypotheses. -/
theorem counting_form_deep {ι : Type*} (m : ℕ) (W : Finset ι) (word : ι → List Letter)
    (root : ι → Vtx) (scr : ∀ i ∈ W, Screened (run (word i) (root i)))
    (deep : ∀ i ∈ W, 14 ≤ (run (word i) (root i)).k + 2)
    (Term : ℕ → Prop) (F : ℚ) (hF0 : 0 ≤ F) (hF : F ≤ 1224898 / 10 ^ 9)
    (hterm : (((cyl m).filter Term).card : ℚ) ≤ ((144 : ℚ) / 196609) ^ 2 * F * 3 ^ m) :
    ((((Finset.range (3 ^ m)).filter (fun t => (∃ i ∈ W, Admits (word i) (root i) (X t : ℚ)) ∨
        Term (X t % 3 ^ (14 + m)))).card : ℕ) : ℚ) < 265 / 1000 * 3 ^ m := by
  have hW := deep_family_empty W word root scr deep
  have hdeep : ∀ i ∈ W, (run (word i) (root i)).k + 2 ≤ 14 + m := by
    intro i hi; rw [hW] at hi; simp at hi
  exact counting_form_words m W word root hdeep Term F hF
    (hsum_deep m W word root scr deep F hF0) hterm

/-- The shallow word's gate charge is the whole cylinder: `3^(14+m-14) = 3^m`. -/
theorem shallow_charge (m : ℕ) : 3 ^ (14 + m - max 14 ((run wR rootR).k + 2)) = 3 ^ m := by
  rw [realized_run]
  show 3 ^ (14 + m - max 14 (10 + 2)) = 3 ^ m
  have hm : max 14 (10 + 2) = 14 := by decide
  rw [hm, Nat.add_sub_cancel_left]

/-- **`hsum` fails for any family containing the shallow word.** -/
theorem hsum_fails_with_shallow (m : ℕ) (F : ℚ) (hF : F ≤ 1224898 / 10 ^ 9) :
    ¬ (((∑ _i ∈ ({()} : Finset Unit), 3 ^ (14 + m - max 14 ((run wR rootR).k + 2)) : ℕ) : ℚ)
      ≤ 216 * F * 3 ^ m) := by
  rw [Finset.sum_singleton, shallow_charge]
  push_cast
  intro h
  have h3 : (0 : ℚ) < 3 ^ m := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hF h3.le]

open Classical in
/-- **The 0.265 conclusion itself fails** for any family containing the shallow word: it is
admitted at every parameter `t` (`realized_admits`), so all `3^m` parameters are counted. -/
theorem conclusion_fails_with_shallow {ι : Type*} (m : ℕ) (W : Finset ι)
    (word : ι → List Letter) (root : ι → Vtx) (i₀ : ι) (hi₀ : i₀ ∈ W)
    (hw : word i₀ = wR) (hr : root i₀ = rootR) (Term : ℕ → Prop) :
    ¬ (((((Finset.range (3 ^ m)).filter (fun t =>
        (∃ i ∈ W, Admits (word i) (root i) (X t : ℚ)) ∨
        Term (X t % 3 ^ (14 + m)))).card : ℕ) : ℚ) < 265 / 1000 * 3 ^ m) := by
  rw [Finset.filter_true_of_mem (fun t _ =>
    Or.inl ⟨i₀, hi₀, by rw [hw, hr]; exact (realized_admits t).2.2⟩), Finset.card_range]
  push_cast
  intro h
  have h3 : (0 : ℚ) < 3 ^ m := by positivity
  linarith

end CollatzConjecture.Mersenne9013Family
