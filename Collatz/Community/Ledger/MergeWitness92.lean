import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witness for `τ = 92` (length 733)

Witness from n-0d7274b4a1 (replayed from `a`, and MATCH-verified in
n-a65b7ec204 subject 1), checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J92_ge`: `W_{H-733} ≤ J_H(92)` for `H ≥ 733` (`o = o' = 463`).

The prefix heights `3^(o_j) > 2^j` are the `SurvivorModFour.A 733` membership
statements. The word-constant identity `c_b - c_b' = 92 * 3^463` is not stated
separately (no `c_b` definition in this framework); it is equivalent to the
merge with equal odd counts through the affine identity, as in
`MergeWitness4044` / `MergeWitness5256` / `MergeWitness72`. The maxdiff lower
bound `733` being first in `[611, 733]` is not formalized here.
-/

namespace CollatzConjecture.MergeWitness92

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 92` merging pair. -/
def a92 : ℕ :=
  43263060697332488417423524767379785854093293215773534081021218380612710870102511024049857233588361329539176365377281070128221528736927351060322201780909157274354875949191349023186333841889280589185025108857277721558750911

/-- Common value `T^733(a92) = T^733(a92 + 92)`. -/
def X92 : ℕ :=
  77316351957324203579814589434002221983264966753168581327817882106098702019172377042140666595279141648018037022925370333293016592612157816331232516178430901526678696937450171108868533811399846685149013320375736918527066155

theorem merge92 :
    shortcutStep^[733] a92 = X92 ∧ shortcutStep^[733] (a92 + 92) = X92 ∧
      odd 733 a92 = 463 ∧ odd 733 (a92 + 92) = 463 := by
  decide +kernel

theorem a92_mem : a92 ∈ A 733 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a92_add_mem : a92 + 92 ∈ A 733 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J92_ge {H : ℕ} (hH : 733 ≤ H) : W (H - 733) ≤ J H 92 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge92
  exact J_ge_W hH a92_mem a92_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness92
