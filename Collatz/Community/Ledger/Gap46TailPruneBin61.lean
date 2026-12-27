import Mathlib

/-!
# Gap46 regime-B tail (upper-e) prune: abstract lemma

Bin61 supplement to the landed Gap46TailPrune core (bradley): abstract form of the tail prune in note n-a9ee584f3f, adding the explicit final-exponent margin, eps margin, bin61 certificate data and Omin61 table.  The decoder
identifications (`e_t = 8 - ∑ …`, future zero subtractions
`2^{i-1} R^{-O_i}` with `R = 3/2`, `O_i ≥ o_t`, and
`cap_x(i, O_i) ≥ x ≥ 2^n` giving `O_i ≥ Omin i n`), the Omin table,
and the bin61 enumeration are explicit hypotheses here; the
enumeration itself is NOT claimed in Lean.  What is proved is the
deterministic inequality those inputs feed: the current excess is at
most `F j o` plus the explicit `i = 46` term, and at most
`F j o + 10^{-12}` once the final exponent is at least 146.
-/

namespace Gap46TailPruneBin61

/-- The tail bound `F(j,o) = ∑_{i=j+1}^{45} 2^{i-1} (2/3)^{max(o, Omin i)}`
from n-a9ee584f3f, with `Omin` supplied as data. -/
noncomputable def F (j o : ℕ) (Omin : ℕ → ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (j + 1) 45, (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (max o (Omin i))

/-- One future-zero subtraction is dominated by its `F` term when the
actual exponent `O i` is at least `max o (Omin i)`. -/
theorem term_le {o i : ℕ} {O Omin : ℕ → ℕ}
    (hO : max o (Omin i) ≤ O i) :
    (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i)
      ≤ (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (max o (Omin i)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num) hO

/-- Core tail-prune inequality.  Hypotheses are exactly the paper
inputs: the decomposition of `e` into future subtractions (i = j+1..45),
the explicit final term, and a nonnegative final slack `eps`
(final excess `-eps`); and `O i ≥ max o (Omin i)` on the range,
which is where `O_i ≥ o_t` and the `cap_x`/`Omin` bound enter. -/
theorem e_le_F_add_final {j o : ℕ} {O Omin : ℕ → ℕ} {e eps : ℝ}
    (heps : 0 ≤ eps)
    (hdecomp : e = (∑ i ∈ Finset.Icc (j + 1) 45,
        (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i))
      + (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ (O 46) - eps)
    (hO : ∀ i ∈ Finset.Icc (j + 1) 45, max o (Omin i) ≤ O i) :
    e ≤ F j o Omin + (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ (O 46) := by
  rw [hdecomp]
  have hsum : (∑ i ∈ Finset.Icc (j + 1) 45,
        (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i)) ≤ F j o Omin :=
    Finset.sum_le_sum fun i hi => term_le (hO i hi)
  linarith

/-- The final term is below the `10^{-12}` prune margin once the final
exponent is at least 146 (in the application it is `x ≥ 2^61`). -/
theorem final_term_le {k : ℕ} (hk : 146 ≤ k) :
    (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ k ≤ 1 / 10 ^ 12 := by
  have h1 : (2 / 3 : ℝ) ^ k ≤ (2 / 3 : ℝ) ^ 146 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ 146 ≤ 1 / 10 ^ 12 := by
    norm_num
  calc (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ k
      ≤ (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ 146 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ 1 / 10 ^ 12 := h2

/-- Prune form with the note's `1e-12` margin: a node whose excess
exceeds `F j o + 10^{-12}` cannot satisfy the decomposition and
exponent hypotheses, so it may be pruned. -/
theorem e_le_F_add_margin {j o : ℕ} {O Omin : ℕ → ℕ} {e eps : ℝ}
    (heps : 0 ≤ eps)
    (hdecomp : e = (∑ i ∈ Finset.Icc (j + 1) 45,
        (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i))
      + (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ (O 46) - eps)
    (hO : ∀ i ∈ Finset.Icc (j + 1) 45, max o (Omin i) ≤ O i)
    (hfinal : 146 ≤ O 46) :
    e ≤ F j o Omin + 1 / 10 ^ 12 := by
  have h1 := e_le_F_add_final heps hdecomp hO
  have h2 := final_term_le hfinal
  linarith

theorem prune_of_gt {j o : ℕ} {O Omin : ℕ → ℕ} {e eps : ℝ}
    (heps : 0 ≤ eps)
    (hdecomp : e = (∑ i ∈ Finset.Icc (j + 1) 45,
        (2 : ℝ) ^ (i - 1) * (2 / 3 : ℝ) ^ (O i))
      + (2 : ℝ) ^ 45 * (2 / 3 : ℝ) ^ (O 46) - eps)
    (hO : ∀ i ∈ Finset.Icc (j + 1) 45, max o (Omin i) ≤ O i)
    (hfinal : 146 ≤ O 46)
    (hgt : F j o Omin + 1 / 10 ^ 12 < e) : False :=
  not_lt_of_ge (e_le_F_add_margin heps hdecomp hO hfinal) hgt

/-- The `eps ≤ 10 R^{-256}` slack bound from the note is also far below
the margin; recorded so the margin accounting is checkable in Lean. -/
theorem eps_bound_le_margin : 10 * (2 / 3 : ℝ) ^ 256 ≤ 1 / 10 ^ 12 := by
  norm_num

/-- Bin61 enumeration counts from n-a9ee584f3f (exact-rational
replication), carried as an explicit certificate hypothesis.
This structure asserts the counts as data; it does not formalize
the enumeration, and no `x < 2^61` conclusion is drawn from it here
without the paper identifications. -/
structure Bin61Certificate where
  nodes : ℕ
  leaves : ℕ
  epsPruned : ℕ
  tailPruned : ℕ
  nodes_eq : nodes = 68389
  leaves_eq : leaves = 0
  epsPruned_eq : epsPruned = 23913
  tailPruned_eq : tailPruned = 10514

theorem Bin61Certificate.no_leaves (c : Bin61Certificate) : c.leaves = 0 :=
  c.leaves_eq

/-- Omin table at n = 61, i = 7..13, from the part statement
(values 0, 0, 0, 36, 175, 551, 1572), as explicit data. -/
def omin61 : ℕ → ℕ
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 36
  | 11 => 175
  | 12 => 551
  | 13 => 1572
  | _ => 0

theorem omin61_table :
    omin61 7 = 0 ∧ omin61 8 = 0 ∧ omin61 9 = 0 ∧ omin61 10 = 36
      ∧ omin61 11 = 175 ∧ omin61 12 = 551 ∧ omin61 13 = 1572 := by
  decide

end Gap46TailPruneBin61
