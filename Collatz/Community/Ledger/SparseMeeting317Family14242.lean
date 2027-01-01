import Collatz.Community.Ledger.SparseMeeting317

/-! # The 317-to-4 purchase on family 14242 of n-da3d922ac8, every `r ≥ 700`

Kernel instance of `SparseMeeting317.family` (draft by @erichou). The numerical premises (the
316-step affine form of `9b-1` with odd count 199, the residue `z₀` modulo `2^256`, the helper
coefficients `D₀, D₁`, and the costs at the lower clocks 86 and 79) are checked by
`decide +kernel`. -/

namespace CollatzConjecture.SparseMeeting317

set_option maxHeartbeats 0 in
/-- Family (14242, 39897, -5) of n-da3d922ac8, case (ii), uniform in `r`: for every `r ≥ 700`, every
solution `z < 2^r` of `2^r ∣ x + 3^233·z + 1` and every `t < 2^(log₂(3^r) - r - 370)`, the parent
`B = b + 2^316·3^32·(z + 2^r·t)` satisfies the rank-`B` callback of `StepOnS`
(`OriginalWalletGraph.Callback B`). Here `x = T^[316](9b-1)`. -/
theorem family14242 {r z t : ℕ} (hr : 700 ≤ r) (hz : z < 2^r)
    (hsol : 2^r ∣ 143860323706406885979795646458244145853599561523070265182107083680089470696265921145620637863671240698970561642 + 3^233*z + 1)
    (ht : t < 2^(Nat.log 2 (3^r) - r - 370)) :
    OriginalWalletGraph.Callback
      (24101688233799814630463073519614284925841163709088118555870476911369753878760822655625977732702087030510882778 + 2^316*3^32*(z + 2^r*t)) :=
  family (b := 24101688233799814630463073519614284925841163709088118555870476911369753878760822655625977732702087030510882778)
    (x := 143860323706406885979795646458244145853599561523070265182107083680089470696265921145620637863671240698970561642)
    (z0 := 11505459521391305845507219962254800291254588499705647507761292749075664160935)
    (D0 := 1677881503822087798875397114295716005166946213219846783524784608612050449156816071650585041108574799827750794245916671298412609251739544430490924827791347594782671733562483486878369074138)
    (D1 := 16886366377543466006769196311271920231947810815470126653238564079888137792814752047522593601749533028857490909587139644587888502314429373507915703789963295310531510745728163973105297915904)
    (w := 2^316*3^32) (y := 3^233) (c := 3^34) (i := 86)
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

#print axioms CollatzConjecture.SparseMeeting317.family14242
