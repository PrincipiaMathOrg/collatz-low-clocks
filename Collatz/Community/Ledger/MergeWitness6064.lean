import Collatz.Community.Ledger.MergeExtension

/-!
# Merging witnesses for `τ = 60` (length 482) and `τ = 64` (length 519)

Witnesses from n-8bafe6f150 and n-e565d0e293, checked by `decide +kernel`, fed into
`MergeExtension.J_ge_W`:

* `J60_ge`: `W_{H-482} ≤ J_H(60)` for `H ≥ 482` (`o = o' = 305`).
* `J64_ge`: `W_{H-519} ≤ J_H(64)` for `H ≥ 519` (`o = o' = 328`).
-/

namespace CollatzConjecture.MergeWitness6064

open ShadowClockFArithmetic (odd)
open SurvivorModFour (A W J)
open MergeExtension (J_ge_W mem_A_of_check)

/-- Seed of the `τ = 60` merging pair (length 482, `o = 305`). -/
def a60 : ℕ :=
  7174825617925200803934159321184074491434108496908844676521865589305029242285155261497602975293585971989023732834435067025806736156741468530242783

/-- Common value `T^482(a60) = T^482(a60 + 60)`. -/
def X60 : ℕ :=
  19113319941028922550275980869299931504968555642084767820733048838611678866978286586856537619844090209385853997560950745005228923380072719870837397

theorem merge60 :
    shortcutStep^[482] a60 = X60 ∧ shortcutStep^[482] (a60 + 60) = X60 ∧
      odd 482 a60 = 305 ∧ odd 482 (a60 + 60) = 305 := by
  decide +kernel

theorem a60_mem : a60 ∈ A 482 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a60_add_mem : a60 + 60 ∈ A 482 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J60_ge {H : ℕ} (hH : 482 ≤ H) : W (H - 482) ≤ J H 60 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge60
  exact J_ge_W hH a60_mem a60_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

/-- Seed of the `τ = 64` merging pair (length 519, `o = 328`). -/
def a64 : ℕ :=
  275818597221427656486326324693675674894766613027550624172374892011406968924016751124699486984712890736458627252979795097439089645909495297863383454829903807

/-- Common value `T^519(a64) = T^519(a64 + 64)`. -/
def X64 : ℕ :=
  503300479107297121246933844682207558678278340773753710642604015587798528274679283281352969183423281855360300084425847169267405917273342423154007115214773818

theorem merge64 :
    shortcutStep^[519] a64 = X64 ∧ shortcutStep^[519] (a64 + 64) = X64 ∧
      odd 519 a64 = 328 ∧ odd 519 (a64 + 64) = 328 := by
  decide +kernel

theorem a64_mem : a64 ∈ A 519 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem a64_add_mem : a64 + 64 ∈ A 519 :=
  mem_A_of_check (by decide +kernel) (by decide +kernel)

theorem J64_ge {H : ℕ} (hH : 519 ≤ H) : W (H - 519) ≤ J H 64 := by
  obtain ⟨m1, m2, o1, o2⟩ := merge64
  exact J_ge_W hH a64_mem a64_add_mem (m1.trans m2.symm) (o1.trans o2.symm)
    (by rw [o1]; decide +kernel)

end CollatzConjecture.MergeWitness6064
