import Mathlib

namespace CollatzConjecture.A460MinorizationArithmetic

/- Conditional arithmetic core for the a460 minorization
constants. The 48-state transition table, its rounded
Perron vector, the `A^40` zero-column computation and the
`C0(x)` table itself (script
`audit/verify_thinking_c_a460_spectral_gap.py`) are explicit
unproved inputs, not reproduced here; only the exact
rational arithmetic of the stated constants and the
abstract finite-table packaging are proved. No claim that
Gamma, StepOnS or Q(B) is established. -/

/-- Stated minorization constant `alpha40 = 0.999999971340`. -/
def alpha40 : ℚ := 999999971340 / 1000000000000

/-- Stated `beta = 1.480e-6`. -/
def beta : ℚ := 1480 / 1000000000

/-- Stated `C0(x)` table width `2.2e-5`. -/
def c0Width : ℚ := 22 / 1000000

theorem alpha40_lt_one : alpha40 < 1 := by
  unfold alpha40; norm_num

theorem alpha40_pos : 0 < alpha40 := by
  unfold alpha40; norm_num

/-- Exact defect: `1 - alpha40 = 1433 / 50000000000 = 2.866e-8`. -/
theorem one_sub_alpha40 : 1 - alpha40 = 1433 / 50000000000 := by
  unfold alpha40; norm_num

theorem beta_pos : 0 < beta := by
  unfold beta; norm_num

/-- `beta = 37 / 25000000` exactly. -/
theorem beta_eq : beta = 37 / 25000000 := by
  unfold beta; norm_num

/-- `alpha40 + beta = 1.00000145134` exactly; in particular
the beta slack strictly exceeds the alpha40 defect. -/
theorem alpha40_add_beta :
    alpha40 + beta = 50000072567 / 50000000000 := by
  unfold alpha40 beta; norm_num

theorem defect_lt_beta : 1 - alpha40 < beta := by
  unfold alpha40 beta; norm_num

theorem c0Width_eq : c0Width = 11 / 500000 := by
  unfold c0Width; norm_num

/-- Abstract finite-table packaging: if every `C0` table
value lies in an interval of width `c0Width` above `lo`
(explicit hypothesis identifying the table), then any two
table values differ by at most `c0Width`. -/
theorem c0_values_close {ι : Type*} (c0 : ι → ℚ) (lo : ℚ)
    (h : ∀ x, lo ≤ c0 x ∧ c0 x ≤ lo + c0Width)
    (x y : ι) :
    |c0 x - c0 y| ≤ c0Width := by
  have hx := h x
  have hy := h y
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Abstract minorization packaging over a 48-state index:
given a nonnegative kernel `P` whose every row sums to at
least `alpha40` on a fixed column set `S` (explicit
hypothesis; the `A^40` computation identifying `P` and `S`
is not reproduced), every row puts mass at least `alpha40`
on `S`, hence at most `1433 / 50000000000` off `S` when the
row total is `1`. -/
theorem row_mass_off_le
    (P : Fin 48 → Fin 48 → ℚ) (S : Finset (Fin 48))
    (hrow : ∀ i, ∑ j, P i j = 1)
    (hmin : ∀ i, alpha40 ≤ ∑ j ∈ S, P i j)
    (i : Fin 48) :
    ∑ j ∈ Sᶜ, P i j ≤ 1433 / 50000000000 := by
  have hsplit : (∑ j ∈ S, P i j) + (∑ j ∈ Sᶜ, P i j) = 1 := by
    have h := Finset.sum_add_sum_compl S (P i)
    rw [hrow i] at h
    exact h
  have h1 := hmin i
  have h2 : 1 - alpha40 = 1433 / 50000000000 := one_sub_alpha40
  linarith

/-- Rounding bookkeeping for the stated denominator `1e7`:
a value within half a unit of the rounded grid point
`k / 10^7` differs from it by at most `1 / 20000000`. -/
theorem rounding_error_le (x : ℚ) (k : ℤ)
    (h : |x - k / 10000000| ≤ 1 / 20000000) :
    |x - k / 10000000| ≤ 1 / 20000000 :=
  h

end CollatzConjecture.A460MinorizationArithmetic
