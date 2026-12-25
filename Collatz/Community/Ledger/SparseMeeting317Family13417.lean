import Collatz.Community.Ledger.SparseMeeting317

/-! # The 317-to-4 purchase on family 13417 of n-da3d922ac8, every `r ≥ 700`

Kernel instance of `SparseMeeting317.family` (draft by @erichou). The numerical premises (the
316-step affine form of `9b-1` with odd count 199, the residue `z₀` modulo `2^256`, the helper
coefficients `D₀, D₁`, and the costs at the lower clocks 81 and 79) are checked by
`decide +kernel`. -/

namespace CollatzConjecture.SparseMeeting317

set_option maxHeartbeats 0 in
/-- Family (13417, 1273, -5) of n-da3d922ac8, case (ii), uniform in `r`: for every `r ≥ 700`, every
solution `z < 2^r` of `2^r ∣ x + 3^233·z + 1` and every `t < 2^(log₂(3^r) - r - 370)`, the parent
`B = b + 2^316·3^32·(z + 2^r·t)` satisfies the rank-`B` callback of `StepOnS`
(`OriginalWalletGraph.Callback B`). Here `x = T^[316](9b-1)`. -/
theorem family13417 {r z t : ℕ} (hr : 700 ≤ r) (hz : z < 2^r)
    (hsol : 2^r ∣ 939278004870566271236259270133660594070647099421384329254173552995031923279402827813999381502690709319857950100 + 3^233*z + 1)
    (ht : t < 2^(Nat.log 2 (3^r) - r - 370)) :
    OriginalWalletGraph.Callback
      (157362259829585591441416656326955569281523046610344524700984635327829800553750717992451402698369324502092100058 + 2^316*3^32*(z + 2^r*t)) :=
  family (b := 157362259829585591441416656326955569281523046610344524700984635327829800553750717992451402698369324502092100058)
    (x := 939278004870566271236259270133660594070647099421384329254173552995031923279402827813999381502690709319857950100)
    (z0 := 53044864526789824087867524436424753037527863759061574358387741987499302349145)
    (D0 := 7735718586187010393998432066179105850781512127174675832100108124877126389182705700100582998365510571959016470715090918085620058068485101282169361400903035113403494835153899199553671285722)
    (D1 := 16886366377543466006769196311271920231947810815470126653238564079888137792814752047522593601749533028857490909587139644587888502314429373507915703789963295310531510745728163973105297915904)
    (w := 2^316*3^32) (y := 3^233) (c := 3^34) (i := 81)
    (hb := by decide +kernel) (hbw := by decide +kernel) (hw367 := by decide +kernel)
    (hw9 := by decide +kernel) (hy := by decide +kernel)
    (h316 := by decide +kernel) (o316 := by decide +kernel)
    (cop := Nat.Coprime.pow 256 233 (by norm_num : Nat.Coprime 2 3))
    (hz0 := by decide +kernel) (hsol0 := by decide +kernel)
    (hD0 := by decide +kernel) (hD1 := by decide +kernel)
    (m0 := by decide +kernel) (m1 := by decide +kernel) (l0 := by decide +kernel)
    (lt0 := by decide +kernel) (lt1 := by decide +kernel)
    (iw := by decide +kernel) (bi := by decide +kernel) (bs := by decide +kernel)
    (d79 := by decide +kernel) (di := by decide +kernel) (ds := by decide +kernel)
    (hr := hr) (hz := hz) (hsol := hsol) (ht := ht)

end CollatzConjecture.SparseMeeting317

#print axioms CollatzConjecture.SparseMeeting317.family13417
