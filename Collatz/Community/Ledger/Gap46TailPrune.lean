import Mathlib

/-!
Gap46 tail-prune lemma, abstract form (lean-81c996b98c2c, thinking-h
n-a9ee584f3f/n-b4630fa304). With `R = 3/2`, the future zero terms are
`2^(i-1) * R^(-O_i) = 2^(i-1) * (2/3)^(O_i)`. Under the explicit
hypotheses `O_i >= o`, `Omin i <= O_i` (the cap consequence:
`cap_x(i, O_i) >= x >= 2^n` and `Omin i` least with
`cap_x(i, Omin i) >= 2^n`, both supplied by the consumer), final
`e = -eps` with `eps >= 0`, and the `i = 46` tail term at most
`1e-12`, we prove `e_t <= F(j, o) + 1e-12` where
`F(j, o) = sum_{i=j+1}^{45} 2^(i-1) * (2/3)^(max o (Omin i))`.
The bin52 enumeration (leaves 185170928, nodes 10753786677,
survive/fallback 0) is recorded only as an explicit certificate
hypothesis in `bin52_conditional`; the enumeration is NOT checked or
claimed in Lean, and `x < 2^52` follows here only from the explicit
completeness hypothesis supplied by the consumer.
-/

namespace Gap46TailPrune

open Finset

/-- Tail bound `F(j, o)` from n-a9ee584f3f, in `(2/3)^k = R^(-k)` form. -/
noncomputable def F (Omin : ℕ → ℕ) (j o : ℕ) : ℝ :=
  ∑ i ∈ Ico (j + 1) 46, (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (max o (Omin i))

theorem rpow_neg_eq (k : ℕ) :
    (3 / 2 : ℝ) ^ (-(k : ℤ)) = (2 / 3 : ℝ) ^ k := by
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  congr 1
  norm_num

theorem two_thirds_pow_antitone {a b : ℕ} (h : a ≤ b) :
    (2 / 3 : ℝ) ^ b ≤ (2 / 3 : ℝ) ^ a := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have h1 : (2 / 3 : ℝ) ^ c ≤ 1 := by
    apply pow_le_one₀ <;> norm_num
  have h2 : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ a := by positivity
  calc (2 / 3 : ℝ) ^ a * (2 / 3 : ℝ) ^ c ≤ (2 / 3 : ℝ) ^ a * 1 :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = (2 / 3 : ℝ) ^ a := mul_one _

theorem term_le {Omin O : ℕ → ℕ} {o i : ℕ}
    (ho : o ≤ O i) (hmin : Omin i ≤ O i) :
    (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i) ≤
      (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (max o (Omin i)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply two_thirds_pow_antitone
  exact max_le ho hmin

theorem F_nonneg (Omin : ℕ → ℕ) (j o : ℕ) : 0 ≤ F Omin j o := by
  unfold F
  apply Finset.sum_nonneg
  intro i _
  positivity

/-- `F` is antitone in `o`: a larger current odd count only shrinks
the tail bound. -/
theorem F_antitone_o (Omin : ℕ → ℕ) (j : ℕ) {o o' : ℕ} (h : o ≤ o') :
    F Omin j o' ≤ F Omin j o := by
  unfold F
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply two_thirds_pow_antitone
  exact max_le_max h le_rfl

/-- Cap consequence: if `Omin i` is least with `2^n <= cap i (Omin i)`
in the sense that every `O` with `2^n <= cap i O` satisfies
`Omin i <= O`, and `cap i (O i) >= x >= 2^n`, then `Omin i <= O i`.
Monotonicity of `cap` in `o` is the consumer-side input behind the
leastness hypothesis; it is not asserted here. -/
theorem omin_le_of_cap {cap : ℕ → ℕ → ℝ} {Omin O : ℕ → ℕ}
    {n i : ℕ} {x : ℝ}
    (hleast : ∀ O', (2 : ℝ) ^ n ≤ cap i O' → Omin i ≤ O')
    (hcap : x ≤ cap i (O i)) (hx : (2 : ℝ) ^ n ≤ x) :
    Omin i ≤ O i :=
  hleast (O i) (le_trans hx hcap)

/-- Main tail-prune bound. `he` is the exact decomposition
`e_t = (sum of future zero terms i = j+1..45) + tail46 - eps`
(final `e = -eps`); `htail` bounds the `i = 46` term, which the
consumer supplies from `2^45 * R^(-O_46)` with `O_46 = x >= 2^n`
together with `eps <= 10 * R^(-256)`, both `<< 1e-12` at `n = 52`. -/
theorem tail_prune {Omin O : ℕ → ℕ} {j o : ℕ} {e_t eps tail46 : ℝ}
    (he : e_t =
      (∑ i ∈ Ico (j + 1) 46, (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i)) +
        tail46 - eps)
    (ho : ∀ i ∈ Ico (j + 1) 46, o ≤ O i)
    (hmin : ∀ i ∈ Ico (j + 1) 46, Omin i ≤ O i)
    (heps : 0 ≤ eps)
    (htail : tail46 ≤ 1 / 10 ^ 12) :
    e_t ≤ F Omin j o + 1 / 10 ^ 12 := by
  rw [he]
  have hsum :
      (∑ i ∈ Ico (j + 1) 46, (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i)) ≤
        F Omin j o := by
    unfold F
    apply Finset.sum_le_sum
    intro i hi
    exact term_le (ho i hi) (hmin i hi)
  linarith [hsum, heps, htail]

/-- Prune form: a node with `e_t > F(j, o) + 1e-12` cannot satisfy
the tail-prune hypotheses, i.e. cannot be a regime-B survivor node
under the consumer's decoder identification. -/
theorem prune_of_gt {Omin O : ℕ → ℕ} {j o : ℕ} {e_t eps tail46 : ℝ}
    (he : e_t =
      (∑ i ∈ Ico (j + 1) 46, (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i)) +
        tail46 - eps)
    (ho : ∀ i ∈ Ico (j + 1) 46, o ≤ O i)
    (hmin : ∀ i ∈ Ico (j + 1) 46, Omin i ≤ O i)
    (heps : 0 ≤ eps)
    (htail : tail46 ≤ 1 / 10 ^ 12)
    (hgt : F Omin j o + 1 / 10 ^ 12 < e_t) :
    False :=
  absurd (tail_prune he ho hmin heps htail) (not_le.mpr hgt)

/-- Bin52 certificate package, conditional form only. The enumeration
counts and the completeness implication are explicit hypotheses
(C++ enumeration n-b4630fa304, not checked in Lean); the conclusion
is exactly what those hypotheses give, nothing more. -/
theorem bin52_conditional {x : ℕ}
    (hcert : ∃ leaves nodes survive fallback : ℕ,
      leaves = 185170928 ∧ nodes = 10753786677 ∧
        survive = 0 ∧ fallback = 0)
    (hcomplete : (∃ leaves nodes survive fallback : ℕ,
        leaves = 185170928 ∧ nodes = 10753786677 ∧
          survive = 0 ∧ fallback = 0) → x < 2 ^ 52) :
    x < 2 ^ 52 :=
  hcomplete hcert

end Gap46TailPrune
