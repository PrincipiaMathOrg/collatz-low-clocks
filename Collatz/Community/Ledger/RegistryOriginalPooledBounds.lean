import Collatz.Community.Ledger.RegistryPooledGrid56
import Collatz.Community.Ledger.RegistryPooledGrid64
import Collatz.Community.Ledger.RegistryUntiedSignatureCertificate

/-! Pooled cardinal bounds for the original sparse request registry and its
original inclusive source and forward clocks. The denominator throughout is
a count of distinct physical parents. -/
namespace CollatzConjecture.RegistryOriginalPooledBounds

open RegistryParentCover RegistryRowZeroWordCount
open RegistryPooledBoxBridge RegistryPooledPhysicalInput RegistryTiedForwardCap
open TriplingFullHorizonResidual
open Classical

/-- Both original forward flags can hold for at most three quarters of the
actual sparse parents in each band from index 56 onward. -/
theorem forward_cap {L : ℕ} (large : 56 ≤ L) :
    4*((actual L).filter paid).card ≤ 3*(actual L).card := by
  have proof := pool (u:=true) (B:=56) (C:=3) (q:=L-56) (by decide) RegistryUntiedSignatureCertificate.histogram
    RegistryPooledGrid56.boxes
  rw [show 56+(L-56)=L by omega] at proof
  exact forward_of_pool proof

/-- The actual original sparse band is bounded by seven times its live
row-zero part in every band from index 64 onward. -/
theorem sparse_bound {L : ℕ} (large : 64 ≤ L) :
    (actual L).card ≤ 7*(rowZeroBand L).card := by
  have proof := pool (u:=false) (B:=64) (C:=6) (q:=L-64) (by decide) RegistryUntiedSignatureCertificate.histogram
    RegistryPooledGrid64.boxes
  rw [show 64+(L-64)=L by omega] at proof
  exact sparse_of_pool proof

/-- Beyond band 3000, the genuine fourth residual contains at least one
twenty-eighth of all actual original sparse parents. -/
theorem residual_share {L : ℕ} (large : 3000 < L) :
    (actual L).card ≤ 28*((actual L).filter Residual4).card :=
  genuine_share large (sparse_bound (by omega))

#print axioms forward_cap
#print axioms sparse_bound
#print axioms residual_share
end CollatzConjecture.RegistryOriginalPooledBounds
