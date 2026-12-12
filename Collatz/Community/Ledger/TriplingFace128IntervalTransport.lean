import Collatz.Community.Ledger.TriplingClockThreeDepthSixReduction

/-! Interval transport for the literal W29 rank under face-value pricing at multiples of 128.
The definition and transport proofs are from @williamblount's n-652ab85510,
SHA-pinned archive 90d84639fa398afa82521493ccb62dabe9b950259b94eec700cbc50ba676849b.
This module covers the transport task only; discounted-parent comparisons remain open.
-/
namespace CollatzConjecture.TriplingFace128Audit
open TriplingClockThreeDepthSixTree (banned)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def faceRank (n : ℕ) : ℕ :=
  if 128 ∣ n then n else TriplingChargedClassRank.rank banned n

theorem faceRank_floor (n : ℕ) : n ≤ faceRank n := by
  unfold faceRank TriplingChargedClassRank.rank
  split <;> (try split) <;> omega

theorem faceRank_le (n : ℕ) :
    faceRank n ≤ TriplingChargedClassRank.rank banned n := by
  unfold faceRank TriplingChargedClassRank.rank
  split <;> (try split) <;> omega

theorem prices : TriplingChargedClassRank.Prices banned faceRank := by
  intro x k permitted
  exact (faceRank_le _).trans (TriplingChargedClassRank.prices banned x k permitted)

theorem interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (below : TriplingAgreementBelowWith faceRank P B)
    (pos : 0 < n) (fee : 38*n < faceRank B) : P n ↔ P 1 :=
  TriplingClockThreeDepthSixTree.interval hp prices below pos fee

theorem retain_off128 {P : ℕ → Prop} {B : ℕ} (off : ¬ 128 ∣ B)
    (below : TriplingAgreementBelowWith faceRank P B) :
    TriplingAgreementBelowWith (TriplingChargedClassRank.rank banned) P B := by
  intro c pos adm small
  apply below c pos adm
  exact (faceRank_le c).trans_lt (by simpa [faceRank,off] using small)


/-- Exact arithmetic witness that the old strict wallet domain is not contained
in the new one at the discounted parent 640. This asserts no counterexample P. -/
theorem domain_witness_values :
    TriplingClockThreeDepthSixTree.rank 640 = 97280 ∧ faceRank 640 = 640 ∧
    TriplingClockThreeDepthSixTree.rank 658 = 658 ∧ faceRank 658 = 658 ∧
    640 % 9 = 1 ∧ 658 % 9 = 1 ∧
    TriplingClockThreeDepthSixTree.rank 658 < TriplingClockThreeDepthSixTree.rank 640 ∧
    ¬ faceRank 658 < faceRank 640 := by decide +kernel

theorem old_domain_not_subset :
    ¬ (∀ c : ℕ, 0 < c → c % 9 = 1 →
      TriplingClockThreeDepthSixTree.rank c < TriplingClockThreeDepthSixTree.rank 640 →
      faceRank c < faceRank 640) := by
  intro h
  have old : TriplingClockThreeDepthSixTree.rank 658 <
      TriplingClockThreeDepthSixTree.rank 640 := by decide +kernel
  have missing : ¬ faceRank 658 < faceRank 640 := by decide +kernel
  exact missing (h 658 (by decide) (by decide) old)

#print axioms faceRank_floor
#print axioms faceRank_le
#print axioms prices
#print axioms interval
#print axioms retain_off128
#print axioms domain_witness_values
#print axioms old_domain_not_subset
end CollatzConjecture.TriplingFace128Audit
