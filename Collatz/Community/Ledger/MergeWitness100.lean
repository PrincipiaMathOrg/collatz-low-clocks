import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 100` (length 771)

Witness from n-98f76177f6 (replayed from `a` in exact arithmetic:
both orbits reach the common endpoint at 771 steps, `o = o' = 487`,
prefix heights `3^(o_j) > 2^j` throughout), checked by `decide +kernel`,
fed into `MergeExtension.J_ge_W`:

* `J100_ge`: `W_{H-771} ≤ J_H(100)` for `H ≥ 771`.

The word-constant identity `c_b - c_b' = 100 * 3^487` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72` / `MergeWitness92`.
-/

namespace CollatzConjecture.MergeWitness100

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 100` merging pair. -/
def a100 : ℕ :=
  7175936867348959104434885074066552309763960772921152645706565599666328742584840539113891145447136076792750526298223430327850154641379797391881382254660880814538948048290285013428150698210360010643220171918579020370067852234265092955

/-- Common value `T^771(a100) = T^771(a100 + 100)`. -/
def X100 : ℕ :=
  13176589029702742875491012856770291567306878741541945176551296374800781620781318687523407008147697590563270409011551549442906372831414174912263668979371468467562432350528088191672264389063720317082133129932955232432941261925479205692

theorem merge100 :
    shortcutStep^[771] a100 = X100 ∧ shortcutStep^[771] (a100 + 100) = X100 ∧
      odd 771 a100 = 487 ∧ odd 771 (a100 + 100) = 487 := by
  decide +kernel

theorem a100_mem : a100 ∈ A 771 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a100_add_mem : a100 + 100 ∈ A 771 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J100_ge {H : ℕ} (hH : 771 ≤ H) : W (H - 771) ≤ J H 100 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge100
  exact J_ge_W hH a100_mem a100_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness100
