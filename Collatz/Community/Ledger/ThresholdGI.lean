import Mathlib

/-!
# General-`I` threshold lemma for `G_I` (max over arms)

Integer form, without logarithms, of the threshold behind `(R5)`
`Psi_{G_I}` (findings note `n-f082da4ce2`).  For a finite arm family
with data `(s_i, q_i, u_i)` (`u_i > 0` arms), `c, j : ℕ`:

* `threshold_of_gt`: if `j > 2^c * T` where `T` dominates every
  `2^{u_i - s_i} * 3^{q_i}` and `s_i ≤ u_i`, then
  `2^{c + u_i} * 3^{q_i} < j * 2^{s_i}` for every arm `i` (the integer
  form of `j > 2^c * max_i (2^{u_i - s_i} 3^{q_i})`, avoiding subtraction
  in the hypothesis).
* `prefix_bound`: under that per-arm hypothesis, at every arm `i`,
  every prefix length `l ≤ u_i`, and every ones-count `o` (in
  particular `o_l`, the ones in the length-`l` prefix of a suffix word
  `ω ∈ {0,1}^{d*}`, `d* = max u_i`):
  `2^{c + l} * 3^{q_i} < j * 3^o * 2^{s_i}`, the integer form of
  `j * 3^{o_l} > 2^{c + l - s_i} * 3^{q_i}`.
* `prefix_bound_word`: the same for `o = (ω.take l).countP (· = true)`.
* `not_full_card_le`: the corollary
  `#{j ≤ J : ¬full j} ≤ 2^c * max_i (2^{u_i - s_i} 3^{q_i})`, with
  `full j` stated as the explicit per-arm threshold hypothesis above
  (the sec.8/10 notions enter only through these hypotheses).

Companion parts: `lean-d45da8bd9401`, `lean-40e010f3623d`.
-/

namespace CollatzConjecture.ThresholdGI

/-- Core prefix inequality: from the per-arm threshold hypothesis
`2^{c + u_i} * 3^{q_i} < j * 2^{s_i}`, at every prefix length
`l ≤ u_i` and every `o` (only `3^o ≥ 1` is used),
`2^{c + l} * 3^{q_i} < j * 3^o * 2^{s_i}`. -/
theorem prefix_bound {ι : Type*} (s q u : ι → ℕ) (c j : ℕ)
    (hj : ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i)) :
    ∀ (i : ι) (l o : ℕ), l ≤ u i →
      2 ^ (c + l) * 3 ^ (q i) < j * 3 ^ o * 2 ^ (s i) := by
  intro i l o hl
  have h1 : (1 : ℕ) ≤ 3 ^ o := Nat.one_le_pow o 3 (by norm_num)
  have h2 : 2 ^ (c + l) * 3 ^ (q i) ≤ 2 ^ (c + u i) * 3 ^ (q i) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) le_rfl
  have h3 : j * 2 ^ (s i) ≤ j * 3 ^ o * 2 ^ (s i) := by
    calc j * 2 ^ (s i) = (j * 2 ^ (s i)) * 1 := by ring
      _ ≤ (j * 2 ^ (s i)) * 3 ^ o := by gcongr
      _ = j * 3 ^ o * 2 ^ (s i) := by ring
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le (hj i) h3)

/-- Word form: for a suffix word `ω`, at arm `i` and prefix length
`l ≤ u i` (with `l ≤ ω.length`), with `o` the number of ones in
`ω.take l`, `2^{c + l} * 3^{q_i} < j * 3^o * 2^{s_i}`. -/
theorem prefix_bound_word {ι : Type*} (s q u : ι → ℕ) (c j : ℕ)
    (hj : ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i))
    (ω : List Bool) (i : ι) (l : ℕ) (hl : l ≤ u i) :
    2 ^ (c + l) * 3 ^ (q i)
      < j * 3 ^ ((ω.take l).countP (· = true)) * 2 ^ (s i) :=
  prefix_bound s q u c j hj i l _ hl

/-- From `j > 2^c * T` with `T` dominating every
`2^{u_i - s_i} * 3^{q_i}` (and `s_i ≤ u_i`), derive the per-arm
hypothesis `2^{c + u_i} * 3^{q_i} < j * 2^{s_i}`. -/
theorem threshold_of_gt {ι : Type*} (s q u : ι → ℕ) (c j T : ℕ)
    (hsu : ∀ i, s i ≤ u i)
    (hT : ∀ i, 2 ^ (u i - s i) * 3 ^ (q i) ≤ T)
    (hj : 2 ^ c * T < j) :
    ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i) := by
  intro i
  have h1 : (2 ^ (u i - s i) * 3 ^ (q i)) * 2 ^ (s i) ≤ T * 2 ^ (s i) :=
    Nat.mul_le_mul (hT i) le_rfl
  have h2 : 2 ^ (u i - s i) * 2 ^ (s i) = 2 ^ (u i) := by
    rw [← pow_add, Nat.sub_add_cancel (hsu i)]
  have heq : 2 ^ (c + u i) * 3 ^ (q i)
      = 2 ^ c * ((2 ^ (u i - s i) * 3 ^ (q i)) * 2 ^ (s i)) := by
    rw [pow_add, ← h2]; ring
  calc 2 ^ (c + u i) * 3 ^ (q i)
      = 2 ^ c * ((2 ^ (u i - s i) * 3 ^ (q i)) * 2 ^ (s i)) := heq
    _ ≤ 2 ^ c * (T * 2 ^ (s i)) := Nat.mul_le_mul le_rfl h1
    _ = (2 ^ c * T) * 2 ^ (s i) := by ring
    _ < j * 2 ^ (s i) := by gcongr

/-- Combined threshold statement: `j` above `2^c * T` gives the prefix
inequality at every arm and prefix length. -/
theorem prefix_bound_of_gt {ι : Type*} (s q u : ι → ℕ) (c j T : ℕ)
    (hsu : ∀ i, s i ≤ u i)
    (hT : ∀ i, 2 ^ (u i - s i) * 3 ^ (q i) ≤ T)
    (hj : 2 ^ c * T < j) :
    ∀ (i : ι) (l o : ℕ), l ≤ u i →
      2 ^ (c + l) * 3 ^ (q i) < j * 3 ^ o * 2 ^ (s i) :=
  prefix_bound s q u c j (threshold_of_gt s q u c j T hsu hT hj)

/-- The max over arms: `max_i (2^{u_i - s_i} * 3^{q_i})` as a finite
supremum over the arm index type. -/
def armMax {ι : Type*} [Fintype ι] (s q u : ι → ℕ) : ℕ :=
  Finset.univ.sup fun i => 2 ^ (u i - s i) * 3 ^ (q i)

theorem armBound_le_armMax {ι : Type*} [Fintype ι] (s q u : ι → ℕ) (i : ι) :
    2 ^ (u i - s i) * 3 ^ (q i) ≤ armMax s q u := by
  unfold armMax
  exact Finset.le_sup (f := fun i => 2 ^ (u i - s i) * 3 ^ (q i))
    (Finset.mem_univ i)

/-- Counting corollary: with `full j` the explicit per-arm threshold
predicate, `#{j ≤ J : ¬full j} ≤ 2^c * T` for any bound `T` dominating
every `2^{u_i - s_i} * 3^{q_i}`. -/
theorem not_full_card_le {ι : Type*} [Fintype ι] (s q u : ι → ℕ) (c J T : ℕ)
    (hsu : ∀ i, s i ≤ u i)
    (hT : ∀ i, 2 ^ (u i - s i) * 3 ^ (q i) ≤ T) :
    ((Finset.Icc 1 J).filter
      (fun j => ¬ ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i))).card
      ≤ 2 ^ c * T := by
  have hsub : (Finset.Icc 1 J).filter
        (fun j => ¬ ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i))
      ⊆ Finset.Icc 1 (2 ^ c * T) := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Icc] at hj
    rw [Finset.mem_Icc]
    refine ⟨hj.1.1, ?_⟩
    by_contra hgt
    have hgt' : 2 ^ c * T < j := by omega
    exact hj.2 (threshold_of_gt s q u c j T hsu hT hgt')
  calc ((Finset.Icc 1 J).filter
        (fun j => ¬ ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i))).card
      ≤ (Finset.Icc 1 (2 ^ c * T)).card := Finset.card_le_card hsub
    _ = 2 ^ c * T := by rw [Nat.card_Icc]; omega

/-- The counting corollary at the max over arms:
`#{j ≤ J : ¬full j} ≤ 2^c * max_i (2^{u_i - s_i} * 3^{q_i})`. -/
theorem not_full_card_le_armMax {ι : Type*} [Fintype ι] (s q u : ι → ℕ)
    (c J : ℕ) (hsu : ∀ i, s i ≤ u i) :
    ((Finset.Icc 1 J).filter
      (fun j => ¬ ∀ i, 2 ^ (c + u i) * 3 ^ (q i) < j * 2 ^ (s i))).card
      ≤ 2 ^ c * armMax s q u :=
  not_full_card_le s q u c J (armMax s q u) hsu (armBound_le_armMax s q u)

end CollatzConjecture.ThresholdGI
