import Mathlib

/-!
# B18 three-row finite check (stage 2 of the B17 least-missing skeleton)

Source: thinking-d note `n-e5731b34d5`, delegate
`lean-0677eb5a0790`; row data from
`audit/verify_thinking_d_b17_leastmissing.py` (three-row list
cited there from `n-8b85a347a5`). Mirror:
`audit/verify_lean_f_b18_rows.py`.

On the `R < 8/7` subclass, stage 1
(`B17LeastMissingSkeleton.skeleton`) forces a sparse parent `c`
of the least nonreaching `m` with `c / m > 1376263 / 8`.
The three candidate paper-request rows are
`(idx, source = n + s * t, parent = p + ps * t)` for `t >= 0`:
18715, 18717, 18808 with the constants below.

Proved: for each row and every `t >= 0`,
`1376263 * (n + s * t) < 8 * (p + ps * t)`
(parent/source ratio exceeds `1376263 / 8 = 172032.875` at every
`t`, since both endpoint ratios do), and
`(p + ps * t) % 144 = 10`.

Not proved: completeness of the three-row list (that no other
row can occur -- cited from `n-8b85a347a5`, explicit hypothesis
for any consumer), part (b) of the delegate (label-equivalence
and ratio bounds for the four explicit `Y` forms; per-incidence
`B`/arm forms are not in the script output), instantiation from
`SparsePrior` / `minimum_of_sparse_separation`, MarkedRows
i=16, S cover / StepOnS, or Collatz. No axioms beyond the
standard ones.
-/

namespace CollatzConjecture.B18ThreeRows

/-- Generic row ratio bound from the two endpoint ratios. -/
theorem row_ratio {n s p ps t : Int} (ht : 0 ≤ t)
    (h1 : 1376263 * n < 8 * p) (h2 : 1376263 * s < 8 * ps) :
    1376263 * (n + s * t) < 8 * (p + ps * t) := by
  have h := mul_le_mul_of_nonneg_left h2.le ht
  nlinarith

/-- Generic row parent residue from const/stride residues. -/
theorem row_mod {p ps t : Int} (hp : p % 144 = 10)
    (hps : ps % 144 = 0) : (p + ps * t) % 144 = 10 := by
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hps
  have hregroup : p + ps * t = p + 144 * (k * t) := by
    rw [hk]; ring
  rw [hregroup]
  omega

/-- Row 18715: ratio bound and parent residue, all `t >= 0`. -/
theorem row18715 {t : Int} (ht : 0 ≤ t) :
    1376263 * (187537179 + 107495424 * t)
      < 8 * (34527865765258 + 19791209299968 * t)
    ∧ (34527865765258 + 19791209299968 * t) % 144 = 10 :=
  ⟨row_ratio ht (by norm_num) (by norm_num),
   row_mod (by norm_num) (by norm_num)⟩

/-- Row 18717: ratio bound and parent residue, all `t >= 0`. -/
theorem row18717 {t : Int} (ht : 0 ≤ t) :
    1376263 * (113994523 + 107495424 * t)
      < 8 * (22412235390346 + 21134460321792 * t)
    ∧ (22412235390346 + 21134460321792 * t) % 144 = 10 :=
  ⟨row_ratio ht (by norm_num) (by norm_num),
   row_mod (by norm_num) (by norm_num)⟩

/-- Row 18808: ratio bound and parent residue, all `t >= 0`. -/
theorem row18808 {t : Int} (ht : 0 ≤ t) :
    1376263 * (1661904667 + 1289945088 * t)
      < 8 * (326743752981898 + 253613523861504 * t)
    ∧ (326743752981898 + 253613523861504 * t) % 144 = 10 :=
  ⟨row_ratio ht (by norm_num) (by norm_num),
   row_mod (by norm_num) (by norm_num)⟩

end CollatzConjecture.B18ThreeRows
