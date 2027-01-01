import Mathlib
import Collatz.Community.Ledger.AlignedBlockSuffixGain

/-! [lean-c] Stage7 backup for lean-74fca00539ef: r=600, ell=289
cardinality specialization of suffix_histogram: t in [2^289,2^290) with
given odd-count a number 289.choose a (odd step D). Full aligned theorem /
73 instances / S membership / nonmeeting NOT established. -/
namespace CollatzConjecture.AlignedBlock
open Finset

theorem r600_t_card (a A D : ℕ) (odd : Odd D) :
    ((Finset.Ico (2^289) (2^290)).filter
      fun t => shortcutOddCount 289 (A + D * (t - 2^289)) = a).card =
      Nat.choose 289 a := by
  have hpow : (2:ℕ)^290 = 2^289 + 2^289 := by
    rw [show (290:ℕ) = 289 + 1 from rfl, pow_succ]; ring
  rw [← suffix_histogram 289 a A D odd]
  apply Finset.card_bij (fun t _ => t - 2^289)
  · intro t ht
    obtain ⟨htI, hta⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp htI
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hta⟩
  · intro t ht u hu he
    obtain ⟨ht1, -⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
    obtain ⟨hu1, -⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1
    omega
  · intro i hi
    obtain ⟨hiR, hia⟩ := Finset.mem_filter.mp hi
    have hi2 : i < 2^289 := Finset.mem_range.mp hiR
    refine ⟨i + 2^289, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by rw [hpow]; omega⟩, ?_⟩, by omega⟩
    have : i + 2^289 - 2^289 = i := by omega
    rw [this]; exact hia

end CollatzConjecture.AlignedBlock
