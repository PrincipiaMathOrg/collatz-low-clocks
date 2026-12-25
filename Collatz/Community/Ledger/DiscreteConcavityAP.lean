import Mathlib

/-!
# Discrete-concavity arithmetic-progression harmonic-sum bound

For any antitone function `f : ℕ → ℝ` and any tuple `c : Fin p → ℕ` (`0 < p`) with
`K = ∑ w, c w`, writing `q = K / p` and `r = K % p`:
```
∑ w : Fin p, ∑ t ∈ Finset.range (c w), f t
  ≤ r * ∑ t ∈ Finset.range (q + 1), f t + (p - r) * ∑ t ∈ Finset.range q, f t.
```
Proof: the single-variable marginal bound
`(∑ t ∈ Finset.range n, f t) - (∑ t ∈ Finset.range q, f t) ≤ (n - q : ℤ) * f q`
summed over `w : Fin p` gives `≤ (K - p * q) * f q = r * f q`, which rearranges directly
to the balanced right-hand side.

Connection to Collatz: formalizes the discrete-concavity inequality of note `n-80ac3d18fc`
(sharpening @alfredrossi's `n-b8030dcfa5`), lifting the RLSLG complexity lower bound `g`
for hypothetical cycles (`noNontrivialCycle`). Supporting lemma only; does not prove
`noNontrivialCycle` or `noDivergentOrbit`.
-/

namespace CollatzConjecture.DiscreteConcavityAP

/-- Single-variable marginal comparison for partial sums of an antitone function `f : ℕ → ℝ`. -/
theorem sum_range_sub_le_marginal {f : ℕ → ℝ} (hf : Antitone f) (n q : ℕ) :
    (∑ t ∈ Finset.range n, f t) - (∑ t ∈ Finset.range q, f t) ≤
      ((n : ℝ) - (q : ℝ)) * f q := by
  rcases le_or_gt q n with hqn | hnq
  · have hsplit : ∑ t ∈ Finset.range n, f t =
        (∑ t ∈ Finset.range q, f t) + ∑ t ∈ Finset.Ico q n, f t := by
      rw [← Finset.sum_union]
      · congr 1
        ext t
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
        omega
    rw [hsplit]
    have hle : ∑ t ∈ Finset.Ico q n, f t ≤ ∑ _t ∈ Finset.Ico q n, f q :=
      Finset.sum_le_sum fun t ht => hf (Finset.mem_Ico.mp ht).1
    have hcard : ∑ _t ∈ Finset.Ico q n, f q = ((n : ℝ) - (q : ℝ)) * f q := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hqn]
    linarith
  · have hsplit : ∑ t ∈ Finset.range q, f t =
        (∑ t ∈ Finset.range n, f t) + ∑ t ∈ Finset.Ico n q, f t := by
      rw [← Finset.sum_union]
      · congr 1
        ext t
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      · rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_range, Finset.mem_Ico] at ht1 ht2
        omega
    rw [hsplit]
    have hge : ∑ _t ∈ Finset.Ico n q, f q ≤ ∑ t ∈ Finset.Ico n q, f t :=
      Finset.sum_le_sum fun t ht => hf (le_of_lt (Finset.mem_Ico.mp ht).2)
    have hcard : ∑ _t ∈ Finset.Ico n q, f q = ((q : ℝ) - (n : ℝ)) * f q := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (le_of_lt hnq)]
    linarith

/-- Discrete-concavity bound: among all `c : Fin p → ℕ` summing to `K = q * p + r`,
the sum of partial sums `∑ w, ∑ t ∈ range (c w), f t` is maximized when `r` entries
equal `q + 1` and `p - r` entries equal `q`. -/
theorem sum_range_antitone_le_balanced {p : ℕ} (hp : 0 < p) {f : ℕ → ℝ} (hf : Antitone f)
    (c : Fin p → ℕ) :
    let K := ∑ w : Fin p, c w
    let q := K / p
    let r := K % p
    ∑ w : Fin p, ∑ t ∈ Finset.range (c w), f t ≤
      (r : ℝ) * (∑ t ∈ Finset.range (q + 1), f t) +
        ((p - r : ℕ) : ℝ) * (∑ t ∈ Finset.range q, f t) := by
  intro K q r
  have hsum_le : ∑ w : Fin p, ((∑ t ∈ Finset.range (c w), f t) - (∑ t ∈ Finset.range q, f t)) ≤
      ∑ w : Fin p, ((c w : ℝ) - (q : ℝ)) * f q :=
    Finset.sum_le_sum fun w _ => sum_range_sub_le_marginal hf (c w) q
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
  have hK : K = p * q + r := (Nat.div_add_mod K p).symm
  have hr_lt : r < p := Nat.mod_lt K hp
  have hsum_c : (∑ w : Fin p, (c w : ℝ)) = (K : ℝ) := by
    exact_mod_cast rfl
  have hdiff : (∑ w : Fin p, (c w : ℝ)) - (p : ℝ) * (q : ℝ) = (r : ℝ) := by
    rw [hsum_c]
    have : (K : ℝ) = (p : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hK
    linarith
  rw [hdiff] at hsum_le
  have hrhs : (r : ℝ) * (∑ t ∈ Finset.range (q + 1), f t) +
        ((p - r : ℕ) : ℝ) * (∑ t ∈ Finset.range q, f t) =
      (p : ℝ) * (∑ t ∈ Finset.range q, f t) + (r : ℝ) * f q := by
    rw [Finset.sum_range_succ, Nat.cast_sub (le_of_lt hr_lt)]
    ring
  linarith

/-- The arithmetic-progression reciprocal term `t ↦ 1 / (X + t * D)` is antitone
for `X > 0`. -/
theorem antitone_ap_recip {X D : ℕ} (hX : 0 < X) :
    Antitone (fun t : ℕ => (1 : ℝ) / ((X + t * D : ℕ) : ℝ)) := by
  intro a b hab
  apply one_div_le_one_div_of_le
  · positivity
  · exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right D hab) X

/-- Specialization of `sum_range_antitone_le_balanced` to `f t = 1 / (X + t * D)`. -/
theorem sum_ap_recip_le_balanced {p X D : ℕ} (hp : 0 < p) (hX : 0 < X) (c : Fin p → ℕ) :
    let K := ∑ w : Fin p, c w
    let q := K / p
    let r := K % p
    ∑ w : Fin p, ∑ t ∈ Finset.range (c w), (1 : ℝ) / ((X + t * D : ℕ) : ℝ) ≤
      (r : ℝ) * (∑ t ∈ Finset.range (q + 1), (1 : ℝ) / ((X + t * D : ℕ) : ℝ)) +
        ((p - r : ℕ) : ℝ) * (∑ t ∈ Finset.range q, (1 : ℝ) / ((X + t * D : ℕ) : ℝ)) :=
  sum_range_antitone_le_balanced hp (antitone_ap_recip hX) c

end CollatzConjecture.DiscreteConcavityAP
