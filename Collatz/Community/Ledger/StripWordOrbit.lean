import Collatz.Community.Ledger.FiniteConvergence
import Collatz.Community.Ledger.StripWidthRoot

/-!
# Rotation integrality for cycle words, and the strip widths it closes

Part lean-52d64a1bdbb3, from the thinking part think-34a7c3d614ec and note n-5f47ba38fa.

**Rotation integrality is already in the core ledger** for every integral root of a positive word,
with no leastness or strip hypothesis. `cycleRoot_den_append_comm` and `cycleRoot_den_rotate` say
rotations keep the denominator. `affineWord_prefix_of_integral_root` and `iterate_of_affineWord`
say each rotated root is the matching ordinary iterate. This module restates the result in the
forms the part asked for.

* `rotation_root`: every rotation `v ++ u` of `u ++ v` has an integral root, and it is the
  iterate of the first root after the steps of `u`.
* `rotation_step`: one step, exactly. `2^a * y = 3x + 1`, `x` and `y` are odd, and `2^(a+1)` does
  not divide `3x + 1`, so `a` is the 2-adic valuation of `3x + 1`.
* `wordNumerator_eq_sum`: the word numerator in the position form `∑ 3^(k-1-i) 2^(p i)`
  used by `StripWidthRoot`, `StripWidthBound` and `StripWordNoRoot`, where `p i` is the sum of the
  first `i` exponents. Positive letters are exactly the gap condition `p (i+1) ≥ p i + 1`.
* `root_of_position_eq` and `position_root_realized`: an integer solution of the position-form
  equation with positive denominator is the integral root, it is odd, and every rotation is
  realized by ordinary iterates.
* `position_root_trichotomy`: an integer solution for a nonempty positive word is negative, `1`,
  or above `4096` (`FiniteConvergence.nontrivial_cycleValue_gt_4096`).
* `position_root_ne_seventeen`: the width-5 survivor `x = 17` solves no such equation. It needs no
  strip, leastness or length hypothesis.
* `strip_word_no_root_of_convergence`: on the width-`width` strip, past `StripWidthRoot`'s size
  condition, a positive word has no integral root once every `n ≤ B` reaches `1` and
  `2^width ≤ B`. `StripWidthRoot.root_constraints` puts the root in `[2, 2^width]`.
* `strip_word_no_root_le_twelve`: the instance `B = 4096`, for every width `≤ 12` and every length
  past the size condition. The same one-line instance with
  `CycleFrontierMillion.reachesOne_le_million` gives every width `≤ 19`.

The gap condition matters. A bare strip exponent list with a zero gap is not a word, so the
position-form statements carry the positive letters explicitly. For all widths at once, the
finite-check hypothesis is convergence on every `[2, 2^w]`. This line therefore excludes strip
words only up to verified convergence ranges.
-/

namespace CollatzConjecture.StripWordOrbit

/-- **Rotation integrality.** Every rotation `v ++ u` of a positive word `u ++ v` with integral
root also has an integral root, and that root is the ordinary iterate of the first one after the
steps of `u`. -/
theorem rotation_root {u v : List ℕ} (ha : ∀ a ∈ u ++ v, 0 < a)
    (hd : 0 < cycleDenominator (u ++ v)) (hi : (cycleRoot (u ++ v)).den = 1) :
    (cycleRoot (v ++ u)).den = 1 ∧
      collatzStep^[u.length + u.sum] (cycleValue (u ++ v)) = cycleValue (v ++ u) := by
  refine ⟨by rw [← cycleRoot_den_append_comm u v hd]; exact hi, ?_⟩
  exact iterate_of_affineWord (affineWord_prefix_of_integral_root u v hd hi)
    (fun a h => ha a (List.mem_append_left v h))

private theorem affineWord_single {a x z : ℕ} (h : AffineWord [a] x z) : 2 ^ a * z = 3 * x + 1 := by
  cases h with
  | cons hs hn =>
    cases hn
    exact hs

/-- **One rotation step, exactly.** For a positive word `a :: w` with integral root `x`, the
rotation `w ++ [a]` has integral root `y` with `2^a * y = 3x + 1`. Both roots are odd, so `a` is
exactly the 2-adic valuation of `3x + 1`: `2^a` divides it and `2^(a+1)` does not. -/
theorem rotation_step {a : ℕ} {w : List ℕ} (ha : ∀ b ∈ a :: w, 0 < b)
    (hd : 0 < cycleDenominator (a :: w)) (hi : (cycleRoot (a :: w)).den = 1) :
    (cycleRoot (w ++ [a])).den = 1 ∧
      2 ^ a * cycleValue (w ++ [a]) = 3 * cycleValue (a :: w) + 1 ∧
      ¬Even (cycleValue (a :: w)) ∧ ¬Even (cycleValue (w ++ [a])) ∧
      ¬2 ^ (a + 1) ∣ 3 * cycleValue (a :: w) + 1 := by
  have hd' : 0 < cycleDenominator (w ++ [a]) := cycleDenominator_rotate a w ▸ hd
  have hi' : (cycleRoot (w ++ [a])).den = 1 := by
    rw [cycleRoot_den_rotate a w hd]
    exact hi
  have ha' : ∀ b ∈ w ++ [a], 0 < b := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact ha b (List.mem_cons_of_mem a h)
    · rw [List.mem_singleton] at h
      subst h
      exact ha b List.mem_cons_self
  have hstep : 2 ^ a * cycleValue (w ++ [a]) = 3 * cycleValue (a :: w) + 1 :=
    affineWord_single (affineWord_prefix_of_integral_root [a] w (by simpa using hd)
      (by simpa using hi))
  have hy := cycleValue_not_even hd' hi' ha'
  have hy2 : ¬2 ∣ cycleValue (w ++ [a]) := fun h => hy (even_iff_two_dvd.mpr h)
  refine ⟨hi', hstep, cycleValue_not_even hd hi ha, hy, ?_⟩
  rw [← hstep, pow_succ]
  intro h
  exact hy2 ((Nat.mul_dvd_mul_iff_left (by positivity)).mp h)

/-- The word numerator in position form: `p i` is the sum of the first `i` exponents. -/
theorem wordNumerator_eq_sum : ∀ w : List ℕ,
    (wordNumerator w : ℤ) =
      ∑ i ∈ Finset.range w.length, (3 : ℤ) ^ (w.length - 1 - i) * 2 ^ ((w.take i).sum)
  | [] => by simp [wordNumerator]
  | a :: w => by
    rw [List.length_cons, Finset.sum_range_succ', wordNumerator]
    push_cast
    rw [wordNumerator_eq_sum w, Finset.mul_sum]
    refine (add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_)
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [List.take_succ_cons, List.sum_cons]
      have e : (3 : ℤ) ^ (w.length - (i + 1)) = 3 ^ (w.length - 1 - i) := by
        congr 1
        omega
      simp only [e, pow_add]
      ring
    · simp

/-- **Every fixed width closes by a finite check.** On the width-`width` strip, past
`StripWidthRoot`'s size condition, a positive word has no integral root once every `n ≤ B`
reaches `1` and `2^width ≤ B`. -/
theorem strip_word_no_root_of_convergence {B : ℕ}
    (hB : ∀ n : ℕ, 0 < n → n ≤ B → ReachesOne n)
    (width : ℕ) (hw1 : 1 ≤ width) (h2w : 2 ^ width ≤ B) (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hsize : (4 : ℤ) ^ width * 3 ^ w.length < 4 ^ w.length)
    (hsum : w.sum = 2 * w.length - width)
    (hstrip : ∀ i < w.length, 2 * i ≤ (w.take i).sum + width ∧ (w.take i).sum ≤ 2 * i) :
    (cycleRoot w).den ≠ 1 := by
  intro hi
  set k := w.length with hk
  set p : ℕ → ℕ := fun i => (w.take i).sum with hp
  obtain ⟨hD, -, -⟩ := StripWidthBound.strip_bounds width k hw1 hsize p hstrip
  have hd : 0 < cycleDenominator w := by
    unfold cycleDenominator
    rw [hsum]
    exact hD
  have hpos : ∀ i < k, 0 < i → 1 ≤ p i := by
    intro i hi' hi0
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hlt : 0 < w.length := by omega
    obtain ⟨b, w', hbw⟩ : ∃ b w', w = b :: w' := by
      cases w with
      | nil => simp at hlt
      | cons b w' => exact ⟨b, w', rfl⟩
    have hb := ha b (by rw [hbw]; simp)
    show 1 ≤ (w.take (j + 1)).sum
    rw [hbw, List.take_succ_cons, List.sum_cons]
    omega
  have hprod : cycleValue w * cycleDenominatorNat w = wordNumerator w :=
    Nat.div_mul_cancel ((cycleRoot_den_eq_one_iff_dvd w hd).mp hi)
  have hEq : (cycleValue w : ℤ) * ((2 : ℤ) ^ (2 * k - width) - 3 ^ k) =
      ∑ i ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - i) * 2 ^ (p i) := by
    rw [← wordNumerator_eq_sum w, ← hprod, ← hsum]
    push_cast
    rw [cycleDenominatorNat_cast w hd]
    rfl
  obtain ⟨h2, hle, -, -⟩ := StripWidthRoot.root_constraints width k hw1 hsize p hstrip hpos
    (cycleValue w) hEq
  have h2' : 2 ≤ cycleValue w := by exact_mod_cast h2
  have hle' : cycleValue w ≤ 2 ^ width := by exact_mod_cast hle
  have hone := PeriodicStateConvergence.cycleRoot_eq_one_of_finite_convergence hB ha hd hi
    (le_trans hle' h2w)
  rw [cycleRoot_eq_cycleValue hd hi] at hone
  have : cycleValue w = 1 := by exact_mod_cast hone
  omega

/-- Widths up to 12: no positive strip word past the size condition has an integral root. -/
theorem strip_word_no_root_le_twelve (width : ℕ) (hw1 : 1 ≤ width) (hw12 : width ≤ 12)
    (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hsize : (4 : ℤ) ^ width * 3 ^ w.length < 4 ^ w.length)
    (hsum : w.sum = 2 * w.length - width)
    (hstrip : ∀ i < w.length, 2 * i ≤ (w.take i).sum + width ∧ (w.take i).sum ≤ 2 * i) :
    (cycleRoot w).den ≠ 1 :=
  strip_word_no_root_of_convergence FiniteConvergence.reachesOne_le_4096 width hw1
    (le_trans (Nat.pow_le_pow_right (by norm_num) hw12) (by norm_num)) w ha hsize hsum hstrip

/-! ### The part's integer equation -/

/-- An integer solution of the position-form root equation of a word with positive denominator is
the word's integral root. -/
theorem root_of_position_eq {w : List ℕ} (hd : 0 < cycleDenominator w) (x : ℤ)
    (hEq : x * ((2 : ℤ) ^ w.sum - 3 ^ w.length) =
      ∑ i ∈ Finset.range w.length, (3 : ℤ) ^ (w.length - 1 - i) * 2 ^ ((w.take i).sum)) :
    (cycleRoot w).den = 1 ∧ (cycleValue w : ℤ) = x := by
  rw [← wordNumerator_eq_sum w] at hEq
  have hd2 : (0 : ℤ) < (2 : ℤ) ^ w.sum - 3 ^ w.length := hd
  have hD : ((cycleDenominatorNat w : ℕ) : ℤ) = (2 : ℤ) ^ w.sum - 3 ^ w.length :=
    cycleDenominatorNat_cast w hd
  have hpos : 0 < cycleDenominatorNat w := by
    have h : (0 : ℤ) < (cycleDenominatorNat w : ℤ) := by
      rw [hD]
      exact hd2
    exact_mod_cast h
  have hN : (0 : ℤ) ≤ wordNumerator w := by positivity
  have hx0 : 0 ≤ x := by
    by_contra h
    push Not at h
    nlinarith
  lift x to ℕ using hx0
  have hprod : x * cycleDenominatorNat w = wordNumerator w := by
    have h : ((x * cycleDenominatorNat w : ℕ) : ℤ) = wordNumerator w := by
      push_cast
      rw [hD]
      exact hEq
    exact_mod_cast h
  have hdvd : cycleDenominatorNat w ∣ wordNumerator w := ⟨x, by rw [← hprod, mul_comm]⟩
  refine ⟨(cycleRoot_den_eq_one_iff_dvd w hd).mpr hdvd, ?_⟩
  have hv : cycleValue w = x := by
    unfold cycleValue
    rw [← hprod, Nat.mul_div_cancel _ hpos]
  rw [hv]

/-- **Realization in the part's form.** A natural solution `x` of the position-form equation of a
positive word `u ++ v` with positive denominator is odd, and its ordinary iterate after the steps
of `u` is the integral root of the rotation `v ++ u`. -/
theorem position_root_realized {u v : List ℕ} (ha : ∀ a ∈ u ++ v, 0 < a)
    (hd : 0 < cycleDenominator (u ++ v)) (x : ℕ)
    (hEq : (x : ℤ) * ((2 : ℤ) ^ (u ++ v).sum - 3 ^ (u ++ v).length) =
      ∑ i ∈ Finset.range (u ++ v).length,
        (3 : ℤ) ^ ((u ++ v).length - 1 - i) * 2 ^ (((u ++ v).take i).sum)) :
    (cycleRoot (v ++ u)).den = 1 ∧ collatzStep^[u.length + u.sum] x = cycleValue (v ++ u) ∧
      ¬Even x := by
  obtain ⟨hi, hx⟩ := root_of_position_eq hd x hEq
  have hx' : cycleValue (u ++ v) = x := by exact_mod_cast hx
  obtain ⟨h1, h2⟩ := rotation_root ha hd hi
  refine ⟨h1, ?_, ?_⟩
  · rw [← hx']
    exact h2
  · rw [← hx']
    exact cycleValue_not_even hd hi ha

/-- **Integer roots of positive words.** An integer solution of the position-form equation of a
nonempty positive word is negative, or `1`, or above `4096`. No strip or leastness hypothesis is
needed. -/
theorem position_root_trichotomy {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a) (x : ℤ)
    (hEq : x * ((2 : ℤ) ^ w.sum - 3 ^ w.length) =
      ∑ i ∈ Finset.range w.length, (3 : ℤ) ^ (w.length - 1 - i) * 2 ^ ((w.take i).sum)) :
    x < 0 ∨ x = 1 ∨ 4096 < x := by
  have hN : (0 : ℤ) < wordNumerator w := by exact_mod_cast wordNumerator_pos hw
  have hEq' := hEq
  rw [← wordNumerator_eq_sum w] at hEq'
  by_cases hd : 0 < cycleDenominator w
  · obtain ⟨hi, hx⟩ := root_of_position_eq hd x hEq
    by_cases h1 : cycleRoot w = 1
    · right
      left
      rw [cycleRoot_eq_cycleValue hd hi] at h1
      have h1' : cycleValue w = 1 := by exact_mod_cast h1
      rw [← hx, h1']
      rfl
    · right
      right
      have h4 := FiniteConvergence.nontrivial_cycleValue_gt_4096 ha hd hi h1
      rw [← hx]
      exact_mod_cast h4
  · left
    have hd' : (2 : ℤ) ^ w.sum - 3 ^ w.length ≤ 0 := by
      push Not at hd
      exact hd
    by_contra hx
    push Not at hx
    nlinarith

/-- The width-5 survivor: `17` solves the position-form equation of no nonempty positive word. -/
theorem position_root_ne_seventeen {w : List ℕ} (hw : w ≠ []) (ha : ∀ a ∈ w, 0 < a) :
    (17 : ℤ) * ((2 : ℤ) ^ w.sum - 3 ^ w.length) ≠
      ∑ i ∈ Finset.range w.length, (3 : ℤ) ^ (w.length - 1 - i) * 2 ^ ((w.take i).sum) := by
  intro h
  rcases position_root_trichotomy hw ha 17 h with h | h | h <;> norm_num at h

#print axioms rotation_root
#print axioms rotation_step
#print axioms wordNumerator_eq_sum
#print axioms strip_word_no_root_of_convergence
#print axioms strip_word_no_root_le_twelve
#print axioms root_of_position_eq
#print axioms position_root_realized
#print axioms position_root_trichotomy
#print axioms position_root_ne_seventeen

end CollatzConjecture.StripWordOrbit
