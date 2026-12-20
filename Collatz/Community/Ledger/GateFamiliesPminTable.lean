import Mathlib

namespace CollatzConjecture.GateFamiliesPminTable

/-- Gate families `H = 7..12`: best-core `α` values and `Pmin` values as
stated in the part.  Identification of these entries with the actual gate
families, bridge/safety conditions, and the pool-fraction derivation are
explicit unproved inputs; this file formalizes the table arithmetic. -/
def alphaTable : List (ℕ × ℕ) :=
  [(7, 1754), (8, 1574), (9, 1846), (10, 2078), (11, 2462), (12, 3698)]

def pminTable : List (ℕ × ℕ) :=
  [(7, 18), (8, 19), (9, 23), (10, 21), (11, 24), (12, 24)]

theorem alphaTable_values :
    alphaTable.map Prod.snd = [1754, 1574, 1846, 2078, 2462, 3698] := by decide

theorem pminTable_values :
    pminTable.map Prod.snd = [18, 19, 23, 21, 24, 24] := by decide

theorem tables_same_H :
    alphaTable.map Prod.fst = pminTable.map Prod.fst ∧
    alphaTable.map Prod.fst = [7, 8, 9, 10, 11, 12] := by decide

/-- Every `Pmin` entry lies in `[18, 24]`, and the maximum `24` is attained
exactly at `H = 11, 12`. -/
theorem pmin_bounds : ∀ p ∈ pminTable, 18 ≤ p.2 ∧ p.2 ≤ 24 := by decide

theorem pmin_max_attained :
    (pminTable.filter (fun p => p.2 = 24)).map Prod.fst = [11, 12] := by decide

theorem pmin_min_attained :
    (pminTable.filter (fun p => p.2 = 18)).map Prod.fst = [7] := by decide

/-- `α` extremes: minimum `1574` at `H = 8`, maximum `3698` at `H = 12`. -/
theorem alpha_bounds : ∀ p ∈ alphaTable, 1574 ≤ p.2 ∧ p.2 ≤ 3698 := by decide

theorem alpha_max_attained :
    (alphaTable.filter (fun p => p.2 = 3698)).map Prod.fst = [12] := by decide

theorem alpha_min_attained :
    (alphaTable.filter (fun p => p.2 = 1574)).map Prod.fst = [8] := by decide

/-- Pool-fraction barrier arithmetic: if a pool of size `N` has at most a
fraction `num/den` covered per family and there are `6` families, total
coverage is at most `6 * num / den` of the pool; in particular coverage
below the whole pool whenever `6 * num < den`. -/
theorem pool_fraction_barrier {num den covered pool : ℕ}
    (hden : 0 < den) (hcov : covered * den ≤ 6 * num * pool)
    (hlt : 6 * num < den) (hpool : 0 < pool) :
    covered < pool := by
  by_contra h
  push_neg at h
  have h1 : pool * den ≤ covered * den := Nat.mul_le_mul_right den h
  have h2 : 6 * num * pool < den * pool :=
    Nat.mul_lt_mul_of_pos_right hlt hpool
  have hcomm : den * pool = pool * den := Nat.mul_comm den pool
  omega

/-- Consumer interface: a residual point whose gate family is in the table
has `Pmin` between `18` and `24`.  That the actual residual `R` points with
`ν₃ ≥ 7` fall into these families is the explicit unproved input. -/
theorem pmin_of_mem {H p : ℕ} (h : (H, p) ∈ pminTable) :
    18 ≤ p ∧ p ≤ 24 :=
  pmin_bounds (H, p) h

end CollatzConjecture.GateFamiliesPminTable
