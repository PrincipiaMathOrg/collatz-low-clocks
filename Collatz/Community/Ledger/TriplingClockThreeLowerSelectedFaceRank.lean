import Collatz.Community.Ledger.TriplingFace128IntervalTransport
import Collatz.Community.Ledger.TriplingClockThreeLowerSelectedVariableHeight

/-! # The lower-selected clock-three (1,3) purchase at the landed face-128 rank

`TriplingClockThreeLowerSelectedVariableHeight.agreement` is stated with the rank retention, the
original `Below` and the original-B multiplier-38 interval as explicit hypotheses. This file
discharges two of the four at @williamblount's landed `TriplingFace128Audit.faceRank`
(from n-652ab85510): the retention at multiples of 128 holds by definition, and the interval is
the landed `TriplingFace128Audit.interval`. What is left is exactly the global retention
`faceRank B = B` at the parent and the original `Below` at `B`.
-/

namespace CollatzConjecture.TriplingClockThreeLowerSelectedFaceRank

open TriplingFace128Audit (faceRank)

/-- Own `rfl` restatement, so no foreign equation lemma is declared here. -/
private theorem faceRank_eq (n : ℕ) :
    faceRank n = if 128 ∣ n then n else
      TriplingChargedClassRank.rank TriplingClockThreeDepthSixTree.banned n := rfl

/-- The face price keeps every multiple of 128 at its own value. -/
theorem light (d : ℕ) (hd : 128 ∣ d) : faceRank d = d := by
  rw [faceRank_eq, if_pos hd]

/-- The comparison at the landed face-128 rank. -/
theorem agreement_at_faceRank {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (n h m u : ℕ) (hn : 29 ≤ n) (hm : 0 < m) (hmodd : m % 2 = 1)
    (hu : 27 * u + 7 = 8 * (2 ^ n * m)) (hh : h % 54 = 24)
    (hgrow : 3 ^ n ≤ 2 ^ (n + h))
    (hcontact : 3 ^ n * m + 2 ^ h ≡ 1 [MOD 2 ^ (h + 7)])
    (hretain : faceRank (2 * u) = 2 * u)
    (hbelow : TriplingAgreementBelowWith faceRank P (2 * u)) :
    P (2 * u) ↔ P (9 * (2 * u) - 1) :=
  TriplingClockThreeLowerSelectedVariableHeight.agreement hp n h m u hn hm hmodd hu hh hgrow
    hcontact hretain (fun d _ hd => light d hd) hbelow
    (fun k hk hfee => TriplingFace128Audit.interval hp hbelow hk hfee)

#print axioms light
#print axioms agreement_at_faceRank

end CollatzConjecture.TriplingClockThreeLowerSelectedFaceRank
