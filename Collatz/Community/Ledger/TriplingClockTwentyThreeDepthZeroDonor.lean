import Collatz.Community.Ledger.TriplingClockTwentyOneShallowDonors
namespace CollatzConjecture.Clock23DepthZeroAudit
open TriplingClockTwentyOneShallowDonors
private def budget : EarlySignedAffine := ⟨107187769,150994944⟩
private def upper : EarlySignedAffine := ⟨964689920,1358954496⟩
private def lowRoute : DonorRoute := ⟨⟨2263545,3188646⟩, [], (24,1)⟩
private def highRoute : DonorRoute := ⟨⟨115,162⟩, [], (23,0)⟩
private theorem checks : checkDonorRoute budget budget 0 lowRoute = true ∧
    checkDonorRoute budget upper 0 highRoute = true := by decide +kernel
set_option maxRecDepth 3000 in
private theorem tab : ∀ i : Fin 162,
    (8388608*i.val+1)%81=9 → i.val%2=1 → i.val=115 := by decide +kernel
private theorem lowValue (B k : ℕ) (h : 9*B=(8388608*115+1)+81*(16777216*k)) :
    budget.value k=B := by change 107187769+150994944*k=B; omega
private theorem highValue (k : ℕ) : upper.value k=9*budget.value k-1 := by
  change 964689920+1358954496*k=9*(107187769+150994944*k)-1; omega
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B v : ℕ} (adm : B%9=1) (hv : Odd v) (shape : 9*B=1+2^23*v)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  change 9*B=1+8388608*v at shape
  have bv := Nat.mod_add_div B 9
  have vv := Nat.mod_add_div v 162
  have oddv := Nat.odd_iff.mp hv
  have hbase : 9*B=9+81*(B/9) := by omega
  have hupper : 1+8388608*v=(8388608*(v%162)+1)+81*(16777216*(v/162)) := by omega
  have h81 := congrArg (fun t : ℕ => t % 81) (hbase.symm.trans (shape.trans hupper))
  simp only [Nat.add_mul_mod_self_left] at h81
  have oddr : (v%162)%2=1 := by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 162)]; exact oddv
  have residue := tab ⟨v%162, Nat.mod_lt _ (by decide)⟩ h81.symm oddr
  change v%162=115 at residue
  let k := v/162
  have scaled := shape.trans hupper
  rw [residue] at scaled
  have base := lowValue B k scaled
  have high := (highValue k).trans (congrArg (fun n => 9*n-1) base)
  have lo := triplingAffineIntervalDonor38RouteToOne hp hw checks.1 k base.le below
  have hi := triplingAffineIntervalDonor38RouteToOne hp hw checks.2 k base.le below
  rw [base] at lo
  rw [high] at hi
  exact lo.trans hi.symm
#print axioms agreement
end CollatzConjecture.Clock23DepthZeroAudit
