import Mathlib

/- [lean-b] lean-5805bfcf0f75 stage4 abstract core.
   Word-sum upper bound (positions <= L) and pruning
   contrapositive packaging. Word/coin-path definitions are
   caller hypotheses; clock table/StepOnS NOT established. -/

namespace PruningTransferStage4

/-- Geometric sum: 2 * sum_{j<k} 3^(k-1-j) = 3^k - 1 over ℤ. -/
theorem geom_sum_three (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) = 3 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hterm : ∀ j ∈ Finset.range n,
        (3 : ℤ) ^ (n + 1 - 1 - j) = 3 * (3 : ℤ) ^ (n - 1 - j) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h1 : (3 : ℤ) ^ (n + 1 - 1 - n) = 1 := by simp
    rw [h1]
    have h2 : (3 : ℤ) ^ (n + 1) = 3 * 3 ^ n := by rw [pow_succ]; ring
    rw [h2]; linarith [ih]

/-- Word upper bound: if each term is at most 3^(k-1-j) * 2^L
    (caller: positions pos_j <= L), then
    2 * sum <= 2^L * (3^k - 1). -/
theorem word_upper_of_termwise (k L : ℕ) (term : ℕ → ℤ)
    (hterm : ∀ j ∈ Finset.range k,
      term j ≤ (3 : ℤ) ^ (k - 1 - j) * 2 ^ L) :
    2 * ∑ j ∈ Finset.range k, term j ≤ 2 ^ L * (3 ^ k - 1) := by
  have hsum : ∑ j ∈ Finset.range k, term j
      ≤ ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ L :=
    Finset.sum_le_sum hterm
  have hfact : ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j) * 2 ^ L
      = (∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j)) * 2 ^ L := by
    rw [Finset.sum_mul]
  have hgeom := geom_sum_three k
  have h2 : 2 * ∑ j ∈ Finset.range k, term j
      ≤ 2 * ((∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j)) * 2 ^ L) := by
    have := hfact ▸ hsum; linarith
  have h3 : 2 * ((∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j)) * 2 ^ L)
      = (3 ^ k - 1) * 2 ^ L := by
    have : 2 * ((∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j)) * 2 ^ L)
        = (2 * ∑ j ∈ Finset.range k, (3 : ℤ) ^ (k - 1 - j)) * 2 ^ L := by
      ring
    rw [this, hgeom]
  rw [h3] at h2; linarith [h2]

/-- Pruning contrapositive: a coin path of length r < h is
    impossible under the caller hypothesis h <= r. -/
theorem no_coin_path_of_r_lt_h (h r : ℕ) (Path : Prop)
    (hpath : Path → h ≤ r) (hrh : r < h) : ¬ Path := by
  intro hp; have := hpath hp; omega

/-- Pruning interval exclusion: b at or above the upper endpoint
    3^h * 2^(r-h) is excluded under the caller interval hypothesis. -/
theorem pruning_upper_excluded (h r : ℕ) (b : ℤ)
    (hb : b < 3 ^ h * 2 ^ (r - h)) (hge : 3 ^ h * 2 ^ (r - h) ≤ b) :
    False := by
  linarith

end PruningTransferStage4
