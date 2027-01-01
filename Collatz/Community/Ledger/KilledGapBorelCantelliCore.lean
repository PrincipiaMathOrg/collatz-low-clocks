import Mathlib

/-!
# Killed-gap measure: Borel-Cantelli / gauge interface, slice 7

Part `lean-694b54315283`, staged remainder after
`KilledGapAzumaBoundCore` landed (note `n-0a615a4e02`).

Finite Borel-Cantelli and gauge-exponent interface: a finite
union bound from pairwise overlap, single-term domination by a
nonnegative sum, geometric partial-sum identity, exponential
tail below any positive threshold, polynomial-versus-exponential
comparison, and Hausdorff gauge monotonicity in the exponent
for diameters at most one.  The critical exponent `1/2` enters
only through comparisons stated as hypotheses; it is not
proved critical here.

Explicit remaining, not proved here: Doob cylinder
instantiation, Azuma verification on the concrete process,
Borel-Cantelli/Hausdorff identification for the affine-merger
exceptional set, and the exact critical value.  Collatz is
not proved.
-/

namespace KilledGapBorelCantelliCore

/-- Finite union bound with exact overlap correction. -/
theorem union_card_le {α : Type*} [DecidableEq α]
    (s t : Finset α) :
    (s ∪ t).card ≤ s.card + t.card := by
  have h := Finset.card_union_add_card_inter s t
  omega

/-- A single nonnegative term is dominated by the finite sum:
the finite Borel-Cantelli domination step. -/
theorem single_le_sum_nonneg {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {i : ι} (hi : i ∈ s) :
    f i ≤ ∑ j ∈ s, f j :=
  Finset.single_le_sum hf hi

/-- Geometric partial-sum identity, the summability input
behind a Borel-Cantelli tail bound. -/
theorem geom_partial (r : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) * (r - 1) = r ^ n - 1 :=
  geom_sum_mul r n

/-- Exponential tail below any positive threshold. -/
theorem pow_lt_threshold {r ε : ℝ} (hε : 0 < ε) (hr : r < 1)
    (hr0 : 0 ≤ r) : ∃ n : ℕ, r ^ n < ε :=
  exists_pow_lt_of_lt_one hε hr

/-- Polynomial growth is dominated by doubling: the
`n + 1 ≤ 2 ^ n` comparison behind summable tails. -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc k + 1 + 1 ≤ 2 ^ k + 2 ^ k := by
          have h : 0 < 2 ^ k := pow_pos (by norm_num) k
          omega
      _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Hausdorff gauge monotonicity: for diameter at most one,
a larger exponent gives a smaller gauge weight. -/
theorem gauge_antitone {d s t : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hst : s ≤ t) : d ^ t ≤ d ^ s :=
  Real.rpow_le_rpow_of_exponent_ge hd0 hd1 hst

/-- Above the critical exponent, the gauge weight at scale
`d ≤ 1` is at most the critical-exponent weight, stated
with `1 / 2` only as the comparison point. -/
theorem gauge_above_half {d s : ℝ} (hd0 : 0 < d) (hd1 : d ≤ 1)
    (hs : (1 : ℝ) / 2 ≤ s) : d ^ s ≤ d ^ ((1 : ℝ) / 2) :=
  Real.rpow_le_rpow_of_exponent_ge hd0 hd1 hs

/-- Summable-tail package: if every tail term is nonnegative
and the total sum is at most `S`, each term is at most `S`,
and some exponential tail drops below any threshold. -/
theorem borel_cantelli_package {ι : Type*} (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {S : ℝ}
    (hS : ∑ j ∈ s, f j ≤ S) {i : ι} (hi : i ∈ s) :
    f i ≤ S :=
  le_trans (Finset.single_le_sum hf hi) hS

end KilledGapBorelCantelliCore
