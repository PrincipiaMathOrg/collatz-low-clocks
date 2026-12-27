import Collatz.Community.Ledger.OneFamilySparseEarlierReturn

namespace CollatzConjecture.OneFamilySparseEarlierReturnBuyer
open OneFamilySparseEarlierReturn OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Two positive earlier inputs at the price of the returned original buyer. -/
theorem earlier (n : ℕ) : Funded (1755126480787498+78122880587014757839341762371199214587815657472*n) := by
  have lo : shortcutStep^[64] (1755126480787498+78122880587014757839341762371199214587815657472*n) = 6529878239+290653068861074224846687499893111454171136*n :=
    row _ _ _ _ _ n (by decide +kernel) (by decide +kernel)
  have hi : shortcutStep^[132] (9*(1755126480787498+78122880587014757839341762371199214587815657472*n)-1) = 7262386046+323257909929174534292273980721360271853387*n := by
    rw [show 9*(1755126480787498+78122880587014757839341762371199214587815657472*n)-1=15796138327087481+703105925283132820554075861340792931290340917248*n by omega]
    exact row _ _ _ _ _ n (by decide +kernel) (by decide +kernel)
  apply interval_pair (a:=6529878239+290653068861074224846687499893111454171136*n) (z:=7262386046+323257909929174534292273980721360271853387*n) (by omega) (by omega)
    (by omega) (by omega) 64 0 132 0
  · exact lo
  · exact hi

/-- This entire original buyer cylinder is paid from the strict smaller return. -/
theorem original (n : ℕ) {P : ℕ → Prop} (inv : ∀ a,P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (36938733337588042+1644189341997265782979145436805818397112924110848*n)) :
    Q P (36938733337588042+1644189341997265782979145436805818397112924110848*n) := by
  let c : Header := ⟨25,12937076,614699,1594323,true⟩
  let j := 7644861+340282366920938463463374607431768211456*n
  have F : Funded (b (c.start+c.stride*j)) := by
    rw [show b (c.start+c.stride*j)=1755126480787498+78122880587014757839341762371199214587815657472*n by dsimp [b,c,j];ring]
    exact earlier n
  have buy := transfer c (by decide +kernel) j F
  have raw : b (c.residue+2^c.depth*j)=36938733337588042+1644189341997265782979145436805818397112924110848*n := by dsimp [b,c,j];ring
  rw [raw] at buy
  exact buy _ (Nat.le_refl _) P inv below

#print axioms earlier
#print axioms original
end CollatzConjecture.OneFamilySparseEarlierReturnBuyer
