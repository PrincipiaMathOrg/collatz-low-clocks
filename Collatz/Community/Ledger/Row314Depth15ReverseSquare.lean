import Collatz.Community.Ledger.Row314Depth15ReverseSquareContacts
import Collatz.Community.Ledger.Row314Depth16BridgeEliminated
import Collatz.Community.Ledger.Row314BatchRationalSquare

namespace CollatzConjecture.Row314Depth15ReverseSquare

open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314Depth14Shield (B shieldRays)
open Row314Depth15ReverseSquareContacts

theorem exact_price (v : ℕ) : old (physical v)=K*(2^30*physical v) := by
  have listed : (26865700274,39182082048)∈shieldRays := by
    rw [Row314Depth14Shield.shieldRays_eq]
    decide +kernel
  have physical_eq : B (26865700274+39182082048*v)=physical v := by
    unfold B physical base parentStep
    ring
  simpa only [←physical_eq] using
    Row314Depth16BridgeEliminated.exact_price_of_shield_ray listed v

theorem price_mono {u v : ℕ} (lt : physical u<physical v) :
    old (physical u)<old (physical v) := by
  rw [exact_price,exact_price]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left lt (by decide)) (Nat.succ_pos _)

theorem unit_and_pos (v : ℕ) : 0<physical v ∧ physical v%9=1 := by
  unfold physical base parentStep
  omega

theorem covered (z : ℕ) : Row314BatchRationalSquare.Covered old (buyer z) := by
  obtain ⟨lt,rt,ct⟩ := helpers_smaller z
  obtain ⟨lp,lm⟩ := unit_and_pos (coordinate leftStep z)
  obtain ⟨rp,rm⟩ := unit_and_pos (coordinate rightStep z)
  obtain ⟨cp,cm⟩ := unit_and_pos (coordinate cornerStep z)
  exact ⟨leftHelper z,rightHelper z,cornerHelper z,reverse_contacts z,
    ⟨lp,lm,price_mono lt⟩,⟨rp,rm,price_mono rt⟩,⟨cp,cm,price_mono ct⟩⟩

abbrev index (z : ℕ) := 440167633289216+641959232274432*coordinate boughtStep z

theorem no_source (z : ℕ) : ¬Source (index z) := by
  have eq : parent (index z)=buyer z := by
    unfold parent index buyer physical base parentStep
    ring
  intro source
  apply source.square
  rw [eq]
  exact covered z

#print axioms covered
#print axioms no_source
end CollatzConjecture.Row314Depth15ReverseSquare
