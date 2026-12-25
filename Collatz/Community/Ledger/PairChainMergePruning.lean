import Mathlib

/-!
Pair-chain merge pruning bound, abstract affine form
(part `lean-9df6f1b91e6f`).

Two parity words of length `r` with `p` and `q` odd letters act as
`x ↦ (3^p x + C_X)/2^r` and `y ↦ (3^q y + C_Y)/2^r` with
`0 ≤ C_X < 2^(r-p) 3^p` and `0 ≤ C_Y < 2^(r-q) 3^q`; the word-length
facts `p ≤ r`, `q ≤ r` are explicit hypotheses.  If the merge
equation `3^p (3^h y + b) + C_X = 3^q y + C_Y` holds at two distinct
integers `y`, then `q = p + h`, `h ≤ r`, and
`-2^r < b < 3^h 2^(r-h)`.  Identification of the abstract words with
actual Collatz parity words / merge clocks is an explicit unproved
link; neither open step is discharged.
-/

namespace PairChainMergePruning

theorem pair_chain_merge_pruning
    {p q r h : ℕ} {b Cx Cy : ℤ}
    (hp : p ≤ r) (hq : q ≤ r)
    (hCx0 : 0 ≤ Cx) (hCx : Cx < 2 ^ (r - p) * 3 ^ p)
    (hCy0 : 0 ≤ Cy) (hCy : Cy < 2 ^ (r - q) * 3 ^ q)
    {y1 y2 : ℤ} (hy : y1 ≠ y2)
    (h1 : 3 ^ p * (3 ^ h * y1 + b) + Cx = 3 ^ q * y1 + Cy)
    (h2 : 3 ^ p * (3 ^ h * y2 + b) + Cx = 3 ^ q * y2 + Cy) :
    q = p + h ∧ h ≤ r ∧ -(2 ^ r : ℤ) < b ∧ b < 3 ^ h * 2 ^ (r - h) := by
  have hpos : (0 : ℤ) < 3 ^ p := pow_pos (by norm_num) p
  -- Coefficient equality from the two distinct points.
  have hcoeff : (3 : ℤ) ^ (p + h) = 3 ^ q := by
    have hsub : (3 : ℤ) ^ (p + h) * (y1 - y2) = 3 ^ q * (y1 - y2) := by
      have e1 : (3 : ℤ) ^ p * 3 ^ h = 3 ^ (p + h) := by rw [← pow_add]
      linear_combination h1 - h2
    have hne : y1 - y2 ≠ 0 := sub_ne_zero.mpr hy
    exact mul_right_cancel₀ hne hsub
  have hqeq : q = p + h := by
    have hnat : 3 ^ (p + h) = 3 ^ q := by
      have := hcoeff
      exact_mod_cast this
    exact (Nat.pow_right_inj (by norm_num : 2 ≤ 3)).mp hnat.symm
  have hhr : h ≤ r := by omega
  -- Constant-term equality.
  have hconst : 3 ^ p * b + Cx = Cy := by
    have e1 : (3 : ℤ) ^ p * 3 ^ h = 3 ^ q := by
      rw [← pow_add, ← hqeq]
    linear_combination h1 - y1 * e1
  refine ⟨hqeq, hhr, ?_, ?_⟩
  · -- Lower bound: `3^p b > -2^(r-p) 3^p`, so `b > -2^(r-p) ≥ -2^r`.
    have hlt : 3 ^ p * (-(2 ^ (r - p) : ℤ)) < 3 ^ p * b := by
      have : -(2 ^ (r - p) : ℤ) * 3 ^ p < Cy - Cx := by
        have h1' : -(2 ^ (r - p) : ℤ) * 3 ^ p < -Cx := by
          rw [neg_mul, neg_lt_neg_iff]
          calc Cx < 2 ^ (r - p) * 3 ^ p := hCx
            _ = 2 ^ (r - p) * 3 ^ p := rfl
        linarith
      calc 3 ^ p * (-(2 ^ (r - p) : ℤ)) = -(2 ^ (r - p) : ℤ) * 3 ^ p := by ring
        _ < Cy - Cx := this
        _ = 3 ^ p * b := by linarith [hconst]
    have hb : -(2 ^ (r - p) : ℤ) < b :=
      lt_of_mul_lt_mul_left hlt (le_of_lt hpos)
    have hmono : (2 : ℤ) ^ (r - p) ≤ 2 ^ r :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le r p)
    linarith
  · -- Upper bound: `3^p b < 2^(r-q) 3^q = 3^p (2^(r-p-h) 3^h)`.
    have hlt : 3 ^ p * b < 3 ^ p * (2 ^ (r - p - h) * 3 ^ h) := by
      calc 3 ^ p * b = Cy - Cx := by linarith [hconst]
        _ < 2 ^ (r - q) * 3 ^ q := by linarith [hCy, hCx0]
        _ = 3 ^ p * (2 ^ (r - p - h) * 3 ^ h) := by
            rw [hqeq]
            have hrq : r - (p + h) = r - p - h := by omega
            rw [hrq, pow_add]
            ring
    have hb : b < 2 ^ (r - p - h) * 3 ^ h :=
      lt_of_mul_lt_mul_left hlt (le_of_lt hpos)
    have hmono : (2 : ℤ) ^ (r - p - h) ≤ 2 ^ (r - h) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3h : (0 : ℤ) < 3 ^ h := pow_pos (by norm_num) h
    calc b < 2 ^ (r - p - h) * 3 ^ h := hb
      _ ≤ 2 ^ (r - h) * 3 ^ h :=
          mul_le_mul_of_nonneg_right hmono (le_of_lt h3h)
      _ = 3 ^ h * 2 ^ (r - h) := by ring

end PairChainMergePruning
