import Mathlib

/- [lean-b] lean-661d77adf1f0 stage2 abstract core (DRAFT, do not
   submit until chain1805 finishes).
   Geometric core sum_{j<k} 3^(k-1-j) 2^j = 3^k - 2^k (recursive
   form), and last=1 lower bound algebra: C(w) = 2^(L-1) + 3 C(pre)
   with C(pre) ≥ 2(3^(k-1) - 2^(k-1)) gives
   C(w) ≥ 2^(L-1) + 2·3^k - 3·2^k; C(pre) > 0 gives Ca > 2^(L-1).
   Word/C(w) identification and pricing derivation (4) are caller
   hypotheses / later stages: Gamma NOT established. -/

namespace QlastPricingStage2

/-- Recursive geometric core: geom (k+1) = 3·geom k + 2^k. -/
def geom : ℕ → ℤ
  | 0 => 0
  | k + 1 => 3 * geom k + 2 ^ k

theorem geom_eq (k : ℕ) : geom k = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    show 3 * geom k + 2 ^ k = 3 ^ (k + 1) - 2 ^ (k + 1)
    rw [ih, pow_succ, pow_succ]
    ring

/-- Last=1 lower bound from prefix bound (Int form, k ≥ 1). -/
theorem lower_of_prefix (L k : ℕ) (Cw Cpre : ℤ) (hk : 1 ≤ k)
    (hCw : Cw = 2 ^ (L - 1) + 3 * Cpre)
    (hpre : 2 * (3 ^ (k - 1) - 2 ^ (k - 1)) ≤ Cpre) :
    2 ^ (L - 1) + 2 * 3 ^ k - 3 * 2 ^ k ≤ Cw := by
  have h3 : (3 : ℤ) ^ k = 3 * 3 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  have h2 : (2 : ℤ) ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ]
    ring
  rw [hCw, h3, h2]
  linarith

/-- Ca > 2^(L-1) from positive prefix contribution. -/
theorem Ca_gt (L : ℕ) (Ca Cpre : ℤ)
    (hCa : Ca = 2 ^ (L - 1) + 3 * Cpre) (hpre : 0 < Cpre) :
    2 ^ (L - 1) < Ca := by
  rw [hCa]
  linarith

end QlastPricingStage2
