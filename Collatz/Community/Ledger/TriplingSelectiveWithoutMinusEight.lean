import Collatz.Community.Ledger.GSafeMono
import Collatz.Community.Ledger.TriplingThirtyFiveCoreTransfer

namespace CollatzConjecture.TriplingSelectiveWithoutMinusEight

open TriplingLowClockTree (NCover)
open TriplingChargedClassRank
open TriplingTowerForkRoute (digits)
open TriplingIntervalM96Transfer (m97)

def marks : List (ℕ × ℕ) := m97.filter (fun c => c ≠ (2^40, 2^40-8))

theorem size : marks.length = 96 ∧ marks.Nodup := by decide +kernel

private theorem retains_relaxed (c : ℕ × ℕ) (hc : c ∈ TriplingThirtyFiveProfiles.relaxed) :
    c ∈ marks := by
  have h : TriplingThirtyFiveProfiles.relaxed.all (fun z => decide (z ∈ marks)) = true := by
    decide +kernel
  simpa using List.all_eq_true.mp h c hc

theorem coordinates {d D g u v : ℕ} (free : Free marks (2^d*u))
    (adm : (2^d*u)%9=1) (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) :
    (g,d,D) ∈ TriplingThirtyFiveProfiles.profiles :=
  TriplingThirtyFiveProfiles.profile_of_relaxed_free
    (fun c hc => free c (retains_relaxed c hc)) adm ou ov hg phase shape

/-- The same 96 marks apply on all seven leaves. -/
def minusOne : NCover :=
  let w := NCover.word (digits "OODDDGOOOHHOOHHHOOOOHODDIIIRHHHIII")
  .three
    (.three w w (.fork [] [] (digits "DDGOOHOOOHHHOOOOHODDIIIRHHHII")))
    (.three (.word (digits "DII")) w w)
    w

theorem dyadic : gSafe marks 38 38 minusOne 65535 65536 = true := by decide +kernel

/-- Sven Ullrich's fork from n-e5312de263, reused on the literal 19-digit cylinder. -/
def nineteen : NCover := .fork [] [] (
  [2,2,2,0,0,0,0,3,0,0,0,3,0,3,0,3,0,0,0,3,3,3,3,0,0,3,3,3,3,3,3,0,3,3,0,3,3]
  ++ [5,1,1,2,2,2,1,2,1,1,2,1,1,1])

theorem ternary : gSafe marks 38 38 nineteen (3^19) (4*3^19) = true := by decide +kernel

#print axioms coordinates
#print axioms dyadic
#print axioms ternary
end CollatzConjecture.TriplingSelectiveWithoutMinusEight
