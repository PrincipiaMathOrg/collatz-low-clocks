import Collatz.Community.Ledger.FifthCarryWitnesses
import Collatz.Community.Ledger.FifthCarryRank
import Collatz.Community.Ledger.FifthRankReplacement
import Collatz.Community.Ledger.Row314MiddleRaise

namespace CollatzConjecture.FifthUniversalPrice
open FifthCarryAxis (b d h)
open ThreeRow224Price (Live)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open ThreeLowPairRank (Q)
noncomputable abbrev W (E : ℕ→Prop) (L : ℕ) := Row314MiddleRaise.weight E L
private noncomputable abbrev fee := Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade

private theorem one {x : ℕ} (row : x%576=82) (on : Shield x) : fee x=2^30 := by
  unfold fee
  rw [Row314TwoFamilyPrice.off_six grade (by omega : x%4608≠946),Row314FlexiblePrice.at_low grade row on] <;> rfl

theorem h1 (E : ℕ→Prop) (L x : ℕ) (row : x%576=82) (live : Live x) (held : Shield x) :
    W E L x=2^30*x := by
  have stay : ¬Row314MiddleRaise.Promoted E x := fun hit=>by have five:=hit.1;omega
  calc
    W E L x=Row314TwoFamilyIndependentFootprints.weight L x := Row314MiddleRaise.weight_eq stay L
    _ = fee x*x := ThreeRow314Price.at_open314 live (by omega)
    _ = 2^30*x := congrArg (fun n=>n*x) (one row held)

theorem prices (E : ℕ→Prop) (L t : ℕ) :
    W E L (b t)=2^30*b t ∧ W E L (d t)=2^30*d t ∧
    11352*W E L (d t)<W E L (b t) ∧ W E L (b t)<11353*W E L (d t) := by
  obtain ⟨_,_,_,br,dr,_,_,lo,hi⟩ := FifthCarryAxis.source t
  obtain ⟨bl,dl⟩ := FifthCarryRank.live t
  obtain ⟨bs,ds⟩ := FifthCarryWitnesses.shield t
  have bp:=h1 E L _ br bl bs
  have dp:=h1 E L _ dr dl ds
  refine ⟨bp,dp,?_⟩
  rw [bp,dp]
  omega

theorem cheaper (E : ℕ→Prop) (L t : ℕ) : W E L (d t)<W E L (b t) := by
  have h:=(prices E L t).2.2.1
  omega

theorem swapped (E : ℕ→Prop) (L t : ℕ) : Original54CrossedRank.Swapped (W E L) (b t) := by
  obtain ⟨_,_,_,_,_,pos,unit,_⟩ := FifthCarryAxis.source t
  exact ⟨d t,42,0,42,0,pos,unit,cheaper E L t,FifthCarryAxis.upper t,FifthCarryAxis.lower t⟩

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L t : ℕ)
    (old : TriplingAgreementBelowWith (W E L) P (b t)) : Q P (b t) :=
  Original54CrossedRank.buy inv (swapped E L t) old

theorem replay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L r x : ℕ)
    (new : TriplingAgreementBelowWith (FifthRankReplacement.weight (W E L) r) P x) :
    TriplingAgreementBelowWith (W E L) P x :=
  FifthRankReplacement.replay inv (cheaper E L) r x new

theorem transfer {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (E : ℕ→Prop) (L : ℕ)
    (guard : ℕ→Prop) (r : ℕ) :
    FifthRankReplacement.Prior (W E L) guard P ↔ FifthRankReplacement.Remaining (W E L) guard P r :=
  FifthRankReplacement.transfer inv (cheaper E L) guard r

#print axioms h1
#print axioms prices
#print axioms swapped
#print axioms paid
#print axioms replay
#print axioms transfer
end CollatzConjecture.FifthUniversalPrice
