import Mathlib

/-!
# Block-mean replacement: progression values versus local means, charged to adjacent changes

The finite inequality behind the "block-mean replacement" used in anton's certificate
n-19748c9459 and isolated in mali's review n-5793ad377d §3. For a binary label `g`,
slope `a ≥ 1` and offset `b ≥ 0`, replacing `g(an+b)` by the mean of `g(an+j)`
over `0 ≤ j < a` costs, summed over `X ≤ n < 2X`, at most `(a+b)/a + 1` times the
number of adjacent changes `g i ≠ g (i+1)` with `aX ≤ i < 2aX + a + b`.

Stated with integers (multiplied through by `a`):

`∑_{X ≤ n < 2X} |a·χ(an+b) − ∑_{j<a} χ(an+j)| ≤ a · ((a+b)/a + 1) · changes(aX, 2aX+a+b)`.

Here `(a+b)/a + 1 = b/a + 2` (natural division), matching the constant `2 + |b|/a`
in n-5793ad377d. Nothing about Collatz is assumed: `g` is arbitrary. With `g = reachesOneBool`
the right side is the adjacent-disagreement count that W (7) bounds by `O(X/√log X)`.
-/

namespace CollatzConjecture.BlockMeanReplacement

open Finset

/-- The `0/1` indicator of a binary label, as an integer. -/
def chi (g : ℕ → Bool) (n : ℕ) : ℤ := if g n then 1 else 0

/-- `1` if the label changes between `i` and `i+1`, else `0`. -/
def chg (g : ℕ → Bool) (i : ℕ) : ℕ := if g i ≠ g (i + 1) then 1 else 0

/-- Number of adjacent changes `g i ≠ g (i+1)` with `L ≤ i < R`. -/
def changes (g : ℕ → Bool) (L R : ℕ) : ℕ := ∑ i ∈ Ico L R, chg g i

lemma chg_le (g : ℕ → Bool) (y : ℕ) : |chi g (y + 1) - chi g y| ≤ (chg g y : ℤ) := by
  unfold chi chg
  cases hy : g y <;> cases hy1 : g (y + 1) <;> simp

lemma changes_mono (g : ℕ → Bool) {L L' R R' : ℕ} (h1 : L' ≤ L) (h2 : R ≤ R') :
    changes g L R ≤ changes g L' R' :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico h1 h2)

/-- Two label values differ by at most the number of changes between them. -/
lemma chi_sub_le (g : ℕ → Bool) {x y : ℕ} (h : x ≤ y) :
    |chi g y - chi g x| ≤ (changes g x y : ℤ) := by
  induction y, h using Nat.le_induction with
  | base => simp [changes]
  | succ y hxy ih =>
    have hs : (changes g x (y + 1) : ℤ) = changes g x y + chg g y := by
      unfold changes
      rw [Finset.sum_Ico_succ_top hxy]
      push_cast
      ring
    rw [hs]
    have h1 := abs_sub_le (chi g (y + 1)) (chi g y) (chi g x)
    have h2 := chg_le g y
    linarith

/-- Two points of a window `[L, R)` differ by at most the changes in the window. -/
lemma point_diff (g : ℕ → Bool) {u v L R : ℕ} (hu : L ≤ u) (hv : L ≤ v) (hu' : u < R)
    (hv' : v < R) : |chi g v - chi g u| ≤ (changes g L R : ℤ) := by
  rcases le_total u v with huv | hvu
  · have h1 := chi_sub_le g huv
    have h2 : changes g u v ≤ changes g L R := changes_mono g hu hv'.le
    have h2' : (changes g u v : ℤ) ≤ changes g L R := by exact_mod_cast h2
    linarith
  · have h1 := chi_sub_le g hvu
    have h2 : changes g v u ≤ changes g L R := changes_mono g hv hu'.le
    have h2' : (changes g v u : ℤ) ≤ changes g L R := by exact_mod_cast h2
    rw [abs_sub_comm]
    linarith

/-- One block: `|a·χ(an+b) − ∑_{j<a} χ(an+j)| ≤ a · changes(an, an+a+b)`. -/
lemma block_le (g : ℕ → Bool) {a : ℕ} (ha : 0 < a) (b n : ℕ) :
    |(a : ℤ) * chi g (a * n + b) - ∑ j ∈ range a, chi g (a * n + j)| ≤
      (a : ℤ) * (changes g (a * n) (a * n + (a + b)) : ℤ) := by
  have hrw : (a : ℤ) * chi g (a * n + b) - ∑ j ∈ range a, chi g (a * n + j) =
      ∑ j ∈ range a, (chi g (a * n + b) - chi g (a * n + j)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hrw]
  calc |∑ j ∈ range a, (chi g (a * n + b) - chi g (a * n + j))|
      ≤ ∑ j ∈ range a, |chi g (a * n + b) - chi g (a * n + j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range a, (changes g (a * n) (a * n + (a + b)) : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        exact point_diff g (by omega) (by omega) (by omega) (by omega)
    _ = (a : ℤ) * (changes g (a * n) (a * n + (a + b)) : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- At most `(a+b)/a + 1` blocks `[an, an+a+b)` contain a given point `i`. -/
lemma card_blocks_le {a : ℕ} (ha : 0 < a) (b i : ℕ) (S : Finset ℕ) :
    (S.filter (fun n => a * n ≤ i ∧ i < a * n + (a + b))).card ≤ (a + b) / a + 1 := by
  generalize hT : S.filter (fun n => a * n ≤ i ∧ i < a * n + (a + b)) = T
  rcases T.eq_empty_or_nonempty with h | h
  · rw [h]; simp
  · obtain ⟨m, hmT, hmin⟩ : ∃ m ∈ T, ∀ n ∈ T, m ≤ n :=
      ⟨T.min' h, T.min'_mem h, fun n hn => T.min'_le n hn⟩
    have hsub : T ⊆ Icc m (m + (a + b) / a) := by
      intro n hn
      have hmn := hmin n hn
      rw [← hT, Finset.mem_filter] at hn hmT
      rw [Finset.mem_Icc]
      refine ⟨hmn, ?_⟩
      by_contra hcon
      push_neg at hcon
      have h3 : a + b < a * ((a + b) / a + 1) := Nat.lt_mul_div_succ (a + b) ha
      have h4 : a * (m + ((a + b) / a + 1)) ≤ a * n := Nat.mul_le_mul_left a (by omega)
      rw [Nat.mul_add] at h4
      omega
    calc T.card ≤ (Icc m (m + (a + b) / a)).card := Finset.card_le_card hsub
      _ = (a + b) / a + 1 := by
        rw [Nat.card_Icc]
        generalize (a + b) / a = q
        omega

/-- Summing the blocks: each adjacent change is charged at most `(a+b)/a + 1` times. -/
lemma sum_changes_le (g : ℕ → Bool) {a : ℕ} (ha : 0 < a) (b X : ℕ) :
    ∑ n ∈ Ico X (2 * X), changes g (a * n) (a * n + (a + b)) ≤
      ((a + b) / a + 1) * changes g (a * X) (a * (2 * X) + (a + b)) := by
  have hstep : ∀ n ∈ Ico X (2 * X), changes g (a * n) (a * n + (a + b)) =
      ∑ i ∈ Ico (a * X) (a * (2 * X) + (a + b)),
        if a * n ≤ i ∧ i < a * n + (a + b) then chg g i else 0 := by
    intro n hn
    rw [Finset.mem_Ico] at hn
    have h1 : a * X ≤ a * n := Nat.mul_le_mul_left a hn.1
    have h2 : a * n ≤ a * (2 * X) := Nat.mul_le_mul_left a hn.2.le
    unfold changes
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · intro h; omega
    · intro h; omega
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  unfold changes
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_blocks_le ha b i _)

/-- **Block-mean replacement.** For any binary label `g`, slope `a ≥ 1`, offset `b` and `X`:
`∑_{X ≤ n < 2X} |a·χ(an+b) − ∑_{j<a} χ(an+j)| ≤ a·((a+b)/a + 1)·changes(aX, 2aX + a + b)`. -/
theorem block_mean_replacement (g : ℕ → Bool) {a : ℕ} (ha : 0 < a) (b X : ℕ) :
    ∑ n ∈ Ico X (2 * X), |(a : ℤ) * chi g (a * n + b) - ∑ j ∈ range a, chi g (a * n + j)| ≤
      (a : ℤ) * ((((a + b) / a + 1) * changes g (a * X) (a * (2 * X) + (a + b)) : ℕ) : ℤ) := by
  calc ∑ n ∈ Ico X (2 * X), |(a : ℤ) * chi g (a * n + b) - ∑ j ∈ range a, chi g (a * n + j)|
      ≤ ∑ n ∈ Ico X (2 * X), (a : ℤ) * (changes g (a * n) (a * n + (a + b)) : ℤ) :=
        Finset.sum_le_sum (fun n _ => block_le g ha b n)
    _ = (a : ℤ) * ((∑ n ∈ Ico X (2 * X), changes g (a * n) (a * n + (a + b)) : ℕ) : ℤ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ ≤ (a : ℤ) * ((((a + b) / a + 1) * changes g (a * X) (a * (2 * X) + (a + b)) : ℕ) : ℤ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast sum_changes_le g ha b X

/-- The constant: `(a+b)/a + 1 = b/a + 2`. -/
lemma const_eq {a : ℕ} (ha : 0 < a) (b : ℕ) : (a + b) / a + 1 = b / a + 2 := by
  have h := Nat.add_div_right b ha
  rw [add_comm a b]
  omega

#print axioms block_mean_replacement

end CollatzConjecture.BlockMeanReplacement
