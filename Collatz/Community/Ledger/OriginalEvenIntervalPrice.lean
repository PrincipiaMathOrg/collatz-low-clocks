import Collatz.Community.Ledger.Row314TariffBottom
namespace CollatzConjecture.OriginalEvenIntervalPrice
open TriplingNineStackedThree (Bottom Free tier)
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private factor_old from Collatz.Community.Ledger.ThreeLowPairRank
set_option exponentiation.threshold 8192
set_option maxHeartbeats 6000000

def rate (s L : ℕ) :=
  Row314TariffBottom.ceiling s * L^4 * (ThreeLowPairRank.step ThreeRow303Closed.budget)^2 *
    cap * TriplingNineStackedThree.weight 5

theorem price (s L : ℕ) (fee : ℕ→ℕ) (k : ℕ) :
    Row314TariffBottom.weight s fee L (10+288*k)=rate s L*(10+288*k) := by
  classical
  let c:=10+288*k
  have row : c%288=10 := by dsimp [c];omega
  have row2 : c%144=10 := by dsimp [c];omega
  have off : ¬Bottom c := by unfold Bottom;omega
  have nl : ¬ThreeRow224Price.Live c := fun x=>by rcases x.2 with h|h <;> omega
  have no : ¬ThreeCompanionSevenRank.Cheap7 c := by
    rintro (⟨h,_⟩|⟨h,_⟩|⟨h,_⟩) <;> omega
  have fr : Free c := by
    apply (free_mod c).mp
    have residues : c%576=10 ∨ c%576=298 := by dsimp [c];omega
    rcases residues with h|h <;> rw [h] <;> decide +kernel
  have tr : tier c=5 := by simp [tier,row2]
  change ThreeRow314Price.weight L fee (Row314TariffBottom.ceiling s) c=rate s L*c
  rw [ThreeRow314Price.at_protected (fun h=>nl h.1)]
  change Row314TariffBottom.ceiling s*(if ThreeRow224Price.Live c then _ else L^4*ThreeRow303Closed.weight c)=_
  rw [ite_eq_right nl]
  change Row314TariffBottom.ceiling s*(L^4*(ThreeLowPairRank.factor ThreeRow303Closed.budget c*ThreeHeightSixRank.W c))=_
  rw [factor_old _ _ (Or.inl no),off_price c off]
  unfold TriplingNineStackedThree.rank
  rw [ite_eq_left fr,tr]
  unfold rate
  ring
abbrev multiplier : ℕ := 985396197313679713038786429090260988109145643333612735294308052108841611566674913189537905706532865
def actualRate : ℕ := multiplier*rate (2^640) (2^78)
theorem magnitude : 2^2113 ≤ actualRate ∧ actualRate < 2^2114 ∧
    2^2130 ≤ actualRate*196609 ∧ actualRate*196609 < 2^2131 := by decide +kernel
theorem retained_magnitude : 2^1772*2^30 ≤ rate (2^640) (2^78)*196609 ∧
    rate (2^640) (2^78)*196609 < 2^1773*2^30 := by decide +kernel
#print axioms magnitude
#print axioms retained_magnitude
#print axioms price
end CollatzConjecture.OriginalEvenIntervalPrice
