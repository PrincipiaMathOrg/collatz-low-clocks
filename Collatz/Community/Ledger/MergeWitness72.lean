import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 72` (length 565)

Witness from n-eb43781827 (replayed from `a` in n-09e94b9ea0), checked by
`decide +kernel`, fed into `MergeExtension.J_ge_W`:

* `J72_ge`: `W_{H-565} ≤ J_H(72)` for `H ≥ 565` (`o = o' = 357`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 565` membership
statements. The word-constant identity `c_b - c_b' = 72 * 3^357` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256`. The maxdiff lower bound `565 ≥ 480`
is not formalized here.
-/

namespace CollatzConjecture.MergeWitness72

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 72` merging pair. -/
def a72 : ℕ :=
  116182411246239022611357306464744576382697157825113241775797511497776404771726696956376708787384745482663395497174334012755691654971151593744111956377080504877537339011751

/-- Common value `T^565(a72) = T^565(a72 + 72)`. -/
def X72 : ℕ :=
  206766782783658408908470923149814003343197815201885598044754920807983609030042308617170361291234496236298953002632070677815714727955845833248853834474100689561542706476661

theorem merge72 :
    shortcutStep^[565] a72 = X72 ∧ shortcutStep^[565] (a72 + 72) = X72 ∧
      odd 565 a72 = 357 ∧ odd 565 (a72 + 72) = 357 := by
  decide +kernel

theorem a72_mem : a72 ∈ A 565 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a72_add_mem : a72 + 72 ∈ A 565 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J72_ge {H : ℕ} (hH : 565 ≤ H) : W (H - 565) ≤ J H 72 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge72
  exact J_ge_W hH a72_mem a72_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness72
