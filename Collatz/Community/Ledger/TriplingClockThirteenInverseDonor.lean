import Collatz.Community.Ledger.TriplingClockThirteenCrestFold

namespace CollatzConjecture.TriplingClockThirteenInverseDonor
open Function TriplingClockThirteenDenseEarlierParents TriplingClockThirteenCrestFold
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def cofactor : Bool → ℕ → ℕ
  | false, t => 234059577 + 3^18*t
  | true, t => 73488091129868396818 + 3^43*t

def length : Bool → ℕ | false => 83 | true => 137

def donor : Bool → ℕ → ℕ
  | false, t => 5842967513018818668003327 + 2^83*t
  | true, t => 39004293848788468565108975649953218035711 + 2^137*t

theorem donor_returns (deep : Bool) (t : ℕ) :
    shortcutStep^[length deep] (donor deep t) = deepHead deep (cofactor deep t) := by
  cases deep with
  | false =>
    change shortcutStep^[83] (5842967513018818668003327+2^83*t) = _
    rw [shortcutIterate_add_pow,
      show shortcutStep^[83] 5842967513018818668003327 =
        12813990190816446560+36472996377170786403*234059577 by decide +kernel,
      show shortcutSlope 83 5842967513018818668003327 = 3^59 by decide +kernel]
    unfold deepHead cofactor
    ring
  | true =>
    change shortcutStep^[137] (39004293848788468565108975649953218035711+2^137*t) = _
    rw [shortcutIterate_add_pow,
      show shortcutStep^[137] 39004293848788468565108975649953218035711 =
        46427678348808681058780460+174449211009120179071170507*73488091129868396818 by decide +kernel,
      show shortcutSlope 137 39004293848788468565108975649953218035711 = 3^98 by decide +kernel]
    unfold deepHead cofactor
    ring

theorem donor_price (deep : Bool) (t : ℕ) :
    0 < donor deep t ∧ 38*donor deep t < parent (gate deep (cofactor deep t)) := by
  cases deep <;> simp [donor,cofactor,parent,gate,
    TriplingClockThirteenEarlierGateSelector.targetSeed,
    TriplingClockThirteenEarlierGateSelector.targetStride] <;> omega

theorem paid_parent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (parent (gate deep (cofactor deep t)))) :
    let b := parent (gate deep (cofactor deep t))
    P b ↔ P (9*b-1) := by
  dsimp only
  obtain ⟨positive, price⟩ := donor_price deep t
  have paid := TriplingInitialInterval38.initial_interval hp hw below positive
    (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have back := labelIterate hp (length deep) (donor deep t)
  rw [donor_returns] at back
  have forward := labelIterate hp (deepHeight deep) (gate deep (cofactor deep t))
  rw [deepRelease] at forward
  obtain ⟨high, bridge⟩ := earlierTransfer hp hw deep (cofactor deep t) below
  exact bridge.mpr (forward.trans (back.symm.trans (paid.trans high.symm)))

#print axioms paid_parent
end CollatzConjecture.TriplingClockThirteenInverseDonor
