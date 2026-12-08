import Collatz.Community.Ledger.CycleFrontierMillion

/-!
# A certified phase floor for the thirteen-valley exclusion

The new finite interval is an input to an all-period valley-count theorem.
It is not a claim to improve published numerical Collatz verification.
All finite computations reduce in Lean's kernel for the official ordinary map.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.ValleyFloor1500000

open FiniteDescentCertificates

attribute [local irreducible] FiniteDescentCertificates.oddCheck

theorem oddCheck_mono_horizon {H K lo count : ℕ} (hHK : H ≤ K)
    (hc : oddCheck H lo count = true) : oddCheck K lo count = true := by
  apply (oddCheck_spec K lo count).mpr
  intro j hj
  obtain ⟨k, hk, hp, hl⟩ := (oddCheck_spec H lo count).mp hc j hj
  exact ⟨k, hk.trans hHK, hp, hl⟩

theorem block_0 : oddCheck 365 499999 25000 = true := by decide +kernel
theorem block_1 : oddCheck 365 524999 25000 = true := by decide +kernel
theorem block_2 : oddCheck 365 549999 25000 = true := by decide +kernel
theorem block_3 : oddCheck 365 574999 25000 = true := by decide +kernel
theorem block_4 : oddCheck 365 599999 25000 = true := by decide +kernel
theorem block_5 : oddCheck 365 624999 25000 = true := by decide +kernel
theorem block_6 : oddCheck 365 649999 25000 = true := by decide +kernel
theorem block_7 : oddCheck 365 674999 25000 = true := by decide +kernel
theorem block_8 : oddCheck 365 699999 25000 = true := by decide +kernel
theorem block_9 : oddCheck 365 724999 25000 = true := by decide +kernel

theorem new_interval_check : oddCheck 365 499999 250000 = true := by
  have h8 : oddCheck 365 699999 50000 = true :=
    oddCheck_concat block_8 block_9
  have h7 : oddCheck 365 674999 75000 = true :=
    oddCheck_concat block_7 h8
  have h6 : oddCheck 365 649999 100000 = true :=
    oddCheck_concat block_6 h7
  have h5 : oddCheck 365 624999 125000 = true :=
    oddCheck_concat block_5 h6
  have h4 : oddCheck 365 599999 150000 = true :=
    oddCheck_concat block_4 h5
  have h3 : oddCheck 365 574999 175000 = true :=
    oddCheck_concat block_3 h4
  have h2 : oddCheck 365 549999 200000 = true :=
    oddCheck_concat block_2 h3
  have h1 : oddCheck 365 524999 225000 = true :=
    oddCheck_concat block_1 h2
  exact oddCheck_concat block_0 h1

theorem odd_check : oddCheck 365 0 749999 = true :=
  oddCheck_concat
    (oddCheck_mono_horizon (by decide : 287 ≤ 365) FiniteConvergenceMillion.odd_check)
    new_interval_check

theorem reachesOne_le_1499999 (n : ℕ) (hn : 0 < n) (hB : n ≤ 1499999) :
    ReachesOne n := converges_of_oddCheck odd_check n hn hB

theorem reachesOne_le_1500000 (n : ℕ) (hn : 0 < n) (hB : n ≤ 1500000) :
    ReachesOne n := by
  by_cases hs : n ≤ 1499999
  · exact reachesOne_le_1499999 n hn hs
  · have he : n = 1500000 := by omega
    subst n
    apply (reachesOne_iff_iterate 1 1500000).mp
    change ReachesOne 750000
    exact FiniteConvergenceMillion.reachesOne_le_million 750000 (by decide) (by decide)

theorem lowConverges : CycleHeightGap.LowConverges 1500000 :=
  reachesOne_le_1500000

theorem nontrivial_phase_above (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (i : Fin w.length) :
    1500000 < BinaryAlphabet.phaseHeight w i :=
  CyclePackingFrontier.nontrivial_phase_above lowConverges w hpos hd hi hne i

#print axioms odd_check
#print axioms reachesOne_le_1500000
#print axioms nontrivial_phase_above

end CollatzConjecture.ValleyFloor1500000
