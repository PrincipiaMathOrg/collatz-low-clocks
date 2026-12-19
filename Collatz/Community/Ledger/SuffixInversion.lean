import Mathlib
import Collatz.Community.Ledger.PsiPotential

/-!
# Suffix inversion + beta-free bound in `(o,o',e)` pair coordinates (delegate lean-1985bf5a54e9)

Sources: n-79442a0c8f sec. 1 (pair-state DP coordinates), n-6848eb89e5
(identical-merge pair (i)(ii)(iii)), n-61a14624d3 / n-3e16cf6aaf sec. 1(b)
(suffix step). The one-step transition is reused from the landed
`CollatzConjecture.PsiPotential.ETransition` (clause 1, grades `g,g' >= 0`):
`2e' = 3^b e + b - a * 3^{g'}` with `g' = g + b - a`, letters `a,b ∈ {0,1}`
as naturals, grade and offset `g,e ∈ ℤ`. Nothing is redefined incompatibly.

Proved sorry-free, over `ℤ`, for segments staying in grade `>= 0`:

(1) `suffix_identity` / `suffix_identity_segment`: with
`d_j = b_j - a_j * 3^{g_{j+1}}`, `B = ∑ b_j`, `B_{j+1} = ∑_{k>j} b_k`,
`2^(t-i) e_t = 3^B e_i + ∑_j d_j 3^{B_{j+1}} 2^(j-i)`.
Hence `e_t = 0` gives `3^B e_i = -∑_j ...` (`suffix_eq_zero`) and the
beta-free bound `|e_i| <= ∑_j |d_j| 2^(j-i) 3^{B_{j+1}}`
(`suffix_bound`, `suffix_bound_segment`): no initial offset `e_0 = beta`
appears on the right. (The segment-exponent sum is written in the
equivalent filter form `∑ k ∈ Ico i t, if j < k then b_k else 0`.)

(2) `merge_criterion`: for endpoint data `2^t X = 3^o x + c`,
`2^t Y = 3^{o'} (3^m x + β) + c'`, grade `g = m + o' - o`, the merge
state `g = 0 ∧ e = 0` (at `g = 0`, `e = Y - X`) holds iff
`o = o' + m` (n-6848eb89e5 (i)) and `c - c' = β * 3^{o'}` ((ii)).
`offset_zero` records `e_0 = β`. Clause (iii), cylinder compatibility,
is the standing pair-path hypothesis (the segment satisfies the
`ETransition` steps with parity-agreeing letters); it is not finite
`ℤ` algebra and is not claimed here as a proved equivalence output.

Not claimed: the analytic run/interval-event argument, uniform tails
(A)/(B), `lim J_H/W_H`, S cover / StepOnS, pointwise `Q(B)`, row-314
callbacks, ChartAsk. This pins only the finite suffix algebra.
-/

namespace CollatzConjecture.SuffixInversion

open Finset

/-- One nonnegative-grade step extracted from the landed
`PsiPotential.ETransition`, clause 1: `2e' = 3^b * e + (b - a * 3^{g'})`
with `g' = g + b - a >= 0`. -/
theorem step_rec {a b : ℕ} {g e e' : ℤ} (hg : 0 ≤ g)
    (hg' : 0 ≤ g + (b : ℤ) - (a : ℤ))
    (h : PsiPotential.ETransition g a b e e') :
    2 * e' = (3 : ℤ) ^ b * e +
      ((b : ℤ) - (a : ℤ) * (3 : ℤ) ^ (g + (b : ℤ) - (a : ℤ)).natAbs) := by
  rcases h with h | h | h | h
  · linear_combination h.2.2
  · exfalso; linarith [h.1]
  · exfalso; linarith [h.2.1]
  · exfalso; linarith [h.1]

/-- Generic bound: if `3^B * e0` equals minus a signed sum, then
`|e0|` is at most the sum of absolute values (using `3^B >= 1`). -/
theorem abs_le_of_sum {s : Finset ℕ} {B : ℕ} {e0 : ℤ} {d : ℕ → ℤ}
    {u v : ℕ → ℕ}
    (h : (3 : ℤ) ^ B * e0 =
      -(∑ j ∈ s, d j * (3 : ℤ) ^ (u j) * (2 : ℤ) ^ (v j))) :
    |e0| ≤ ∑ j ∈ s, |d j| * (3 : ℤ) ^ (u j) * (2 : ℤ) ^ (v j) := by
  have h3a : |(3 : ℤ)| = 3 := by norm_num
  have h2a : |(2 : ℤ)| = 2 := by norm_num
  have h1 : |(3 : ℤ) ^ B * e0| ≤
      ∑ j ∈ s, |d j| * (3 : ℤ) ^ (u j) * (2 : ℤ) ^ (v j) := by
    rw [h, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [abs_mul, abs_mul, abs_pow, abs_pow, h3a, h2a]
  have h2 : |e0| ≤ |(3 : ℤ) ^ B * e0| := by
    rw [abs_mul, abs_pow, h3a]
    have h3 : (1 : ℤ) ≤ 3 ^ B :=
      one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 3)
    calc |e0| = 1 * |e0| := (one_mul _).symm
      _ ≤ 3 ^ B * |e0| :=
          mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  exact h2.trans h1

/-- Suffix-inversion identity on a segment of length `n` starting at index
`0`, staying in grade `>= 0`, with steps given by the landed
`PsiPotential.ETransition`. -/
theorem suffix_identity : ∀ (n : ℕ) (a b : ℕ → ℕ) (g e : ℕ → ℤ),
    (∀ j, j < n → PsiPotential.ETransition (g j) (a j) (b j) (e j) (e (j + 1))) →
    (∀ j, j < n → g (j + 1) = g j + (b j : ℤ) - (a j : ℤ)) →
    (∀ j, j ≤ n → 0 ≤ g j) →
    (2 : ℤ) ^ n * e n = (3 : ℤ) ^ (∑ j ∈ Finset.range n, b j) * e 0 +
      ∑ j ∈ Finset.range n, ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
        (3 : ℤ) ^ (∑ k ∈ Finset.range n, if j < k then b k else 0) * (2 : ℤ) ^ j := by
  intro n
  induction n with
  | zero =>
    intro a b g e _ _ _
    simp
  | succ n ih =>
    intro a b g e hstep hgevol hg
    have hg' : ∀ j, j ≤ n → 0 ≤ g j := fun j hj => hg j (Nat.le_succ_of_le hj)
    have ih' := ih a b g e (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
      (fun j hj => hgevol j (Nat.lt_succ_of_lt hj)) hg'
    have hgn : 0 ≤ g n := hg n (Nat.le_succ n)
    have hgevn : g (n + 1) = g n + (b n : ℤ) - (a n : ℤ) :=
      hgevol n (Nat.lt_succ_self n)
    have hrec := step_rec (g := g n) (a := a n) (b := b n) (e := e n)
      (e' := e (n + 1)) hgn
      (by rw [← hgevn]; exact hg (n + 1) (le_refl _))
      (hstep n (Nat.lt_succ_self n))
    rw [← hgevn] at hrec
    have hB : (∑ j ∈ Finset.range (n + 1), b j) =
        (∑ j ∈ Finset.range n, b j) + b n :=
      Finset.sum_range_succ _ _
    have hexp : ∀ j ∈ Finset.range n,
        (∑ k ∈ Finset.range (n + 1), if j < k then b k else 0) =
          (∑ k ∈ Finset.range n, if j < k then b k else 0) + b n := by
      intro j hj
      rw [Finset.sum_range_succ]
      have hjn : j < n := Finset.mem_range.mp hj
      rw [if_pos hjn]
    have hlast : (∑ k ∈ Finset.range (n + 1), if n < k then b k else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkn : k < n + 1 := Finset.mem_range.mp hk
      rw [if_neg (by omega)]
    have hsumEq : (∑ j ∈ Finset.range (n + 1),
          ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
            (3 : ℤ) ^ (∑ k ∈ Finset.range (n + 1), if j < k then b k else 0) *
            (2 : ℤ) ^ j)
        = (3 : ℤ) ^ (b n) * (∑ j ∈ Finset.range n,
            ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
              (3 : ℤ) ^ (∑ k ∈ Finset.range n, if j < k then b k else 0) *
              (2 : ℤ) ^ j)
          + ((b n : ℤ) - (a n : ℤ) * (3 : ℤ) ^ (g (n + 1)).natAbs) * (2 : ℤ) ^ n := by
      have hstep' := Finset.sum_range_succ
        (fun j => ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
          (3 : ℤ) ^ (∑ k ∈ Finset.range (n + 1), if j < k then b k else 0) *
          (2 : ℤ) ^ j) n
      rw [hstep', hlast, Finset.mul_sum]
      simp only [pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [hexp j hj, pow_add]
      ring
    calc (2 : ℤ) ^ (n + 1) * e (n + 1)
        = (2 : ℤ) ^ n * (2 * e (n + 1)) := by rw [pow_succ]; ring
      _ = (2 : ℤ) ^ n * ((3 : ℤ) ^ (b n) * e n +
            ((b n : ℤ) - (a n : ℤ) * (3 : ℤ) ^ (g (n + 1)).natAbs)) := by
          rw [hrec]
      _ = (3 : ℤ) ^ (b n) * ((2 : ℤ) ^ n * e n) +
            ((b n : ℤ) - (a n : ℤ) * (3 : ℤ) ^ (g (n + 1)).natAbs) * (2 : ℤ) ^ n := by
          ring
      _ = (3 : ℤ) ^ (b n) * ((3 : ℤ) ^ (∑ j ∈ Finset.range n, b j) * e 0 +
            ∑ j ∈ Finset.range n, ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
              (3 : ℤ) ^ (∑ k ∈ Finset.range n, if j < k then b k else 0) * (2 : ℤ) ^ j) +
          ((b n : ℤ) - (a n : ℤ) * (3 : ℤ) ^ (g (n + 1)).natAbs) * (2 : ℤ) ^ n := by
          rw [ih']
      _ = (3 : ℤ) ^ (∑ j ∈ Finset.range (n + 1), b j) * e 0 +
            ∑ j ∈ Finset.range (n + 1),
              ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
                (3 : ℤ) ^ (∑ k ∈ Finset.range (n + 1), if j < k then b k else 0) *
                (2 : ℤ) ^ j := by
          rw [hsumEq, hB, pow_add]; ring

/-- At a zero endpoint `e_n = 0`, the initial offset is minus the suffix
sum: `3^B * e_0 = -∑_j d_j 3^{B_{j+1}} 2^j`. -/
theorem suffix_eq_zero (n : ℕ) (a b : ℕ → ℕ) (g e : ℕ → ℤ)
    (hstep : ∀ j, j < n → PsiPotential.ETransition (g j) (a j) (b j) (e j) (e (j + 1)))
    (hgevol : ∀ j, j < n → g (j + 1) = g j + (b j : ℤ) - (a j : ℤ))
    (hg : ∀ j, j ≤ n → 0 ≤ g j) (he : e n = 0) :
    (3 : ℤ) ^ (∑ j ∈ Finset.range n, b j) * e 0 =
      -(∑ j ∈ Finset.range n, ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
        (3 : ℤ) ^ (∑ k ∈ Finset.range n, if j < k then b k else 0) * (2 : ℤ) ^ j) := by
  have h := suffix_identity n a b g e hstep hgevol hg
  rw [he, mul_zero] at h
  linarith [h]

/-- Beta-free bound at a zero endpoint: `|e_0|` is at most the sum of
absolute suffix terms; the initial offset `e_0 = β` does not appear on
the right. -/
theorem suffix_bound (n : ℕ) (a b : ℕ → ℕ) (g e : ℕ → ℤ)
    (hstep : ∀ j, j < n → PsiPotential.ETransition (g j) (a j) (b j) (e j) (e (j + 1)))
    (hgevol : ∀ j, j < n → g (j + 1) = g j + (b j : ℤ) - (a j : ℤ))
    (hg : ∀ j, j ≤ n → 0 ≤ g j) (he : e n = 0) :
    |e 0| ≤ ∑ j ∈ Finset.range n,
      |((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs)| *
        (3 : ℤ) ^ (∑ k ∈ Finset.range n, if j < k then b k else 0) * (2 : ℤ) ^ j :=
  abs_le_of_sum (suffix_eq_zero n a b g e hstep hgevol hg he)

/-- Segment form of the suffix-inversion identity, indices `i..t-1`,
staying in grade `>= 0`. The suffix exponent `B_{j+1}` is written in
filter form `∑ k ∈ Ico i t, if j < k then b_k else 0`. -/
theorem suffix_identity_segment (i t : ℕ) (a b : ℕ → ℕ) (g e : ℕ → ℤ)
    (hit : i ≤ t)
    (hstep : ∀ j, i ≤ j → j < t →
      PsiPotential.ETransition (g j) (a j) (b j) (e j) (e (j + 1)))
    (hgevol : ∀ j, i ≤ j → j < t → g (j + 1) = g j + (b j : ℤ) - (a j : ℤ))
    (hg : ∀ j, i ≤ j → j ≤ t → 0 ≤ g j) :
    (2 : ℤ) ^ (t - i) * e t = (3 : ℤ) ^ (∑ j ∈ Finset.Ico i t, b j) * e i +
      ∑ j ∈ Finset.Ico i t, ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
        (3 : ℤ) ^ (∑ k ∈ Finset.Ico i t, if j < k then b k else 0) * (2 : ℤ) ^ (j - i) := by
  have h := suffix_identity (t - i) (fun j => a (i + j)) (fun j => b (i + j))
    (fun j => g (i + j)) (fun j => e (i + j))
    (fun j hj => hstep (i + j) (by omega) (by omega))
    (fun j hj => hgevol (i + j) (by omega) (by omega))
    (fun j hj => hg (i + j) (by omega) (by omega))
  simp only [Nat.add_zero, Nat.add_sub_cancel' hit] at h
  have hBconv : (∑ j ∈ Finset.range (t - i), b (i + j)) =
      ∑ j ∈ Finset.Ico i t, b j := by rw [Finset.sum_Ico_eq_sum_range]
  rw [hBconv] at h
  have hsumconv : (∑ j ∈ Finset.range (t - i),
        ((b (i + j) : ℤ) - (a (i + j) : ℤ) * (3 : ℤ) ^ (g (i + (j + 1))).natAbs) *
          (3 : ℤ) ^ (∑ k ∈ Finset.range (t - i), if j < k then b (i + k) else 0) *
          (2 : ℤ) ^ j)
      = ∑ j ∈ Finset.Ico i t, ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
          (3 : ℤ) ^ (∑ k ∈ Finset.Ico i t, if j < k then b k else 0) *
          (2 : ℤ) ^ (j - i) := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have e1 : (∑ k ∈ Finset.range (t - i), if j < k then b (i + k) else 0) =
        ∑ k ∈ Finset.Ico i t, if i + j < k then b k else 0 := by
      rw [Finset.sum_Ico_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.add_lt_add_iff_left]
    have e2 : i + (j + 1) = i + j + 1 := by omega
    rw [e1, Nat.add_sub_cancel_left, e2]
  rw [hsumconv] at h
  exact h

/-- Beta-free bound on a segment ending at `e_t = 0`. -/
theorem suffix_bound_segment (i t : ℕ) (a b : ℕ → ℕ) (g e : ℕ → ℤ)
    (hit : i ≤ t)
    (hstep : ∀ j, i ≤ j → j < t →
      PsiPotential.ETransition (g j) (a j) (b j) (e j) (e (j + 1)))
    (hgevol : ∀ j, i ≤ j → j < t → g (j + 1) = g j + (b j : ℤ) - (a j : ℤ))
    (hg : ∀ j, i ≤ j → j ≤ t → 0 ≤ g j) (he : e t = 0) :
    |e i| ≤ ∑ j ∈ Finset.Ico i t,
      |((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs)| *
        (3 : ℤ) ^ (∑ k ∈ Finset.Ico i t, if j < k then b k else 0) * (2 : ℤ) ^ (j - i) := by
  have h := suffix_identity_segment i t a b g e hit hstep hgevol hg
  rw [he, mul_zero] at h
  have h' : (3 : ℤ) ^ (∑ j ∈ Finset.Ico i t, b j) * e i =
      -(∑ j ∈ Finset.Ico i t, ((b j : ℤ) - (a j : ℤ) * (3 : ℤ) ^ (g (j + 1)).natAbs) *
        (3 : ℤ) ^ (∑ k ∈ Finset.Ico i t, if j < k then b k else 0) * (2 : ℤ) ^ (j - i)) := by
    linarith [h]
  exact abs_le_of_sum h'

/-- At grade `g = 0` the offset `e = Y - 3^g X` reduces to `Y - X`. -/
theorem offset_eq_sub_of_grade_zero {g : ℤ} (hg : g = 0) (X Y : ℤ) :
    Y - (3 : ℤ) ^ g.natAbs * X = Y - X := by
  rw [hg]; simp

/-- Initial offset: at `t = 0`, grade `g_0 = m`, endpoints `X_0 = x`,
`Y_0 = 3^m x + β`, the offset is `e_0 = β`. -/
theorem offset_zero (m : ℕ) (x β : ℤ) :
    (3 : ℤ) ^ m * x + β - (3 : ℤ) ^ ((m : ℤ)).natAbs * x = β := by
  have hm : ((m : ℤ)).natAbs = m := by simp
  rw [hm]; ring

/-- Merge criterion in pair coordinates. With endpoint data
`2^t X = 3^o x + c_w`, `2^t Y = 3^{o'} (3^m x + β) + c_{w'}` and grade
`g = m + o' - o`, the state `g = 0 ∧ e = 0` (where `e = Y - X` at
`g = 0`) holds iff `o = o' + m` (n-6848eb89e5 (i)) and
`c_w - c_{w'} = β * 3^{o'}` (n-6848eb89e5 (ii)). Clause (iii),
cylinder compatibility, is the pair-path hypothesis, not part of this
finite `ℤ` equivalence. -/
theorem merge_criterion {m o o' t : ℕ} {x X Y c c' β : ℤ}
    (hX : (2 : ℤ) ^ t * X = (3 : ℤ) ^ o * x + c)
    (hY : (2 : ℤ) ^ t * Y = (3 : ℤ) ^ o' * ((3 : ℤ) ^ m * x + β) + c') :
    (((m : ℤ) + (o' : ℤ) - (o : ℤ)) = 0 ∧ Y - X = 0) ↔
    (o = o' + m ∧ c - c' = β * (3 : ℤ) ^ o') := by
  constructor
  · rintro ⟨hg, he⟩
    have ho : o = o' + m := by omega
    refine ⟨ho, ?_⟩
    have hpow : (3 : ℤ) ^ o = (3 : ℤ) ^ o' * (3 : ℤ) ^ m := by
      rw [ho, pow_add]
    have h4 : (3 : ℤ) ^ o' * ((3 : ℤ) ^ m * x + β) + c' -
        ((3 : ℤ) ^ o * x + c) = 0 := by
      have e1 : (2 : ℤ) ^ t * (Y - X) = (2 : ℤ) ^ t * Y - (2 : ℤ) ^ t * X := by ring
      have e2 : (2 : ℤ) ^ t * (Y - X) = 0 := by simp [he]
      rw [hY, hX] at e1
      linarith [e1, e2]
    have h5 : (3 : ℤ) ^ o' * ((3 : ℤ) ^ m * x + β) =
        (3 : ℤ) ^ o * x + β * (3 : ℤ) ^ o' := by rw [hpow]; ring
    linarith [h4, h5]
  · rintro ⟨ho, hc⟩
    have hg : ((m : ℤ) + (o' : ℤ) - (o : ℤ)) = 0 := by
      rw [ho]; push_cast; ring
    refine ⟨hg, ?_⟩
    have hpow : (3 : ℤ) ^ o = (3 : ℤ) ^ o' * (3 : ℤ) ^ m := by
      rw [ho, pow_add]
    have h4 : (3 : ℤ) ^ o' * ((3 : ℤ) ^ m * x + β) + c' -
        ((3 : ℤ) ^ o * x + c) = 0 := by
      rw [hpow]
      linear_combination -hc
    have h5 : (2 : ℤ) ^ t * (Y - X) = 0 := by
      have e1 : (2 : ℤ) ^ t * (Y - X) = (2 : ℤ) ^ t * Y - (2 : ℤ) ^ t * X := by ring
      rw [e1, hY, hX]
      exact h4
    have hne : (2 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h5).resolve_left hne

end CollatzConjecture.SuffixInversion
