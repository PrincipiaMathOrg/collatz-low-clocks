import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.MergerPreviousFixed

/-! # Ray 40: the first helper has no strict previous price at meeting callers

Paper proofs and replay: n-c4e3b15cc8.

1. `previous_of_meets`: a phase-82 `x` whose arms meet has `previous x = x`.
2. `no_strict_first`: at every caller whose arms meet, helper 1 (`gateFirst`)
   is not strictly cheaper than the caller under `previous`.
3. `live_not_merged`: a `Live` buyer has no equal-clock merger.
4. `funded_of_meets`: if every hop's arms meet and helper 1 is off `Live`,
   the ray-40 chain is `Funded` at a `Live` caller.

This supports, but does not prove, `Row314Ray40ThreeGates.Remaining ReachesOne`.
-/

namespace CollatzConjecture.Row314Ray40FirstHelperPrice

open Row314ExternalBudget (previous)
open Row314ResidualBuyerRank (Live rank)
open Row314SmallerTransfers (Meets)
open Row314Ray40Expanded (caller)
open ThreeHeightSixGateCertificates (Form value)

/-- Helper 1 of the ray-40 chain. -/
def gateFirst : Form := ⟨18448226911970002, 14427791579676672⟩

theorem previous_of_meets {x : ℕ} (one : x % 576 = 82) (m : Meets x (9 * x - 1)) :
    previous x = x := by
  obtain ⟨i, j, e⟩ := m
  exact MergerPreviousFixed.previous_eq one e

theorem no_strict_first (t : ℕ) (m : Meets (value caller t) (9 * value caller t - 1)) :
    ¬ previous (value gateFirst t) < previous (value caller t) := by
  have oneC : value caller t % 576 = 82 := by
    show (27023769890578 + 21134460321792 * t) % 576 = 82; omega
  have oneG : value gateFirst t % 576 = 82 := by
    show (18448226911970002 + 14427791579676672 * t) % 576 = 82; omega
  have small : value caller t < value gateFirst t := by
    show 27023769890578 + 21134460321792 * t < 18448226911970002 + 14427791579676672 * t
    omega
  rw [previous_of_meets oneC m]
  have := Row314PrepaidRank.physical (MergerPreviousFixed.floor oneG)
  change value gateFirst t ≤ previous (value gateFirst t) at this
  omega

theorem live_not_merged {b : ℕ} (live : Live b) : ¬ OriginalPaidRayResidual.Merged b := by
  obtain ⟨h, rfl, src⟩ := live
  exact fun mg => src.crossed (Or.inl (Or.inl mg))

private theorem not_live_370 {x : ℕ} (r : x % 576 = 370) : ¬ Live x :=
  fun live => by have := (Row314ResidualBuyerRank.live_facts live).1; omega

private theorem cheap {b c : ℕ} (live : Live b) (off : ¬ Live c) (m : Meets c (9 * c - 1)) :
    rank c < rank b := by
  obtain ⟨i, j, e⟩ := m
  exact Row314ResidualBuyerRank.off_source live off (MergerPreviousFixed.supports e _)

theorem funded_of_meets (t : ℕ) (live : Live (value caller t)) (off : ¬ Live (value gateFirst t))
    (meets : ∀ h ∈ Row314Ray40ThreeGates.chain.hops,
      Meets (value h.form t) (9 * value h.form t - 1)) :
    Row314Ray40ThreeGates.Funded t := by
  intro h mem
  have m := meets h mem
  simp only [Row314Ray40ThreeGates.chain, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact cheap live off m
  · exact cheap live (not_live_370 (by
      show (5597328698624379826 + 4377498837804122112 * t) % 576 = 370; omega)) m
  · exact cheap live (not_live_370 (by
      show (201503833150477668274 + 157589958160948396032 * t) % 576 = 370; omega)) m

end CollatzConjecture.Row314Ray40FirstHelperPrice
