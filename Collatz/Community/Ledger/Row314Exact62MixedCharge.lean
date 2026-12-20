import Collatz.Community.Ledger.Row314CofactorCharge
import Collatz.Community.Ledger.Row314Source4575Paid
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling
namespace CollatzConjecture.Row314Exact62MixedCharge
open Row314CommonRank (parent Paid)
open Row314CofactorCharge (reading stride)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high Row314TwoFamilyIndependentPointed.fee
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

abbrev issuer (t : ℕ) := 675946192951985873460479794+1115404073787878720894140416*t
private abbrev sponsor (n : ℕ) := 573630697882783238155335014152554802+23926103924128485712268527085046202368*n
theorem read_iff (t : ℕ) :
    reading 675946192951985873460479794 74 10 294 12 1 (issuer t) ↔ ∃ n : ℕ,t=294+12288*n := by
  exact Row314CofactorCharge.decode _ 74 10 t 294 12 1

private theorem lower_price (n : ℕ) : stock (sponsor n) < stock (issuer (294+12288*n)) := by
  have sourceEq : issuer (294+12288*n) = Row314Source4575Paid.source (1301396893+2147483648*(294+12288*n)) := by
    unfold issuer Row314Source4575Paid.source
    omega
  have hit : Row314JointInterior.Donors (sponsor n) := by
    refine ⟨Row314JointInterior.b41472_100,.b41472_100Path,
      Row314JointInterior.b41472_100[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (sponsor n)%603979776=1209420082%603979776
    unfold sponsor
    omega
  have fee : stock (sponsor n) = sponsor n := stock_floor (by unfold sponsor; omega)
    (by unfold sponsor Row314OwnThreeFourFive.Raised; omega) (Or.inl (Or.inr (Or.inl hit)))
  rw [fee, sourceEq]
  change sponsor n < Row314Source4575Paid.stock (Row314Source4575Paid.source _)
  rw [Row314Source4575Paid.source_stock]
  unfold sponsor Row314Source4575Paid.source
  omega

/-- A coefficient-selected complete progression at the actual issuer wallet. -/
theorem paid (t h : ℕ) (addr : parent h = issuer t)
    (readout : reading 675946192951985873460479794 74 10 294 12 1 (issuer t)) : Paid stock h := by
  obtain ⟨n,rfl⟩ := (read_iff _).mp readout
  refine Or.inr (Or.inr (Or.inl ⟨sponsor n,by unfold sponsor; omega,by unfold sponsor; omega,?_,?_,?_⟩))
  · rw [addr]
    exact lower_price n
  · rw [addr]
    have s : shortcutStep^[86] (issuer (294+12288*n)) = 464715223792531049123156+19383245667680019896796723*n := by
      rw [show issuer (294+12288*n)=328604743886588329816337762098+13706085258705453722347197431808*n by unfold issuer; omega]
      exact Row314AffineWordReplay.sound 86 328604743886588329816337762098 13706085258705453722347197431808 464715223792531049123156 19383245667680019896796723 (by decide +kernel) n
    have d : shortcutStep^[121] (sponsor n) = 464715223792531049123156+19383245667680019896796723*n := by
      rw [show sponsor n=573630697882783238155335014152554802+23926103924128485712268527085046202368*n by unfold sponsor; omega]
      exact Row314AffineWordReplay.sound 121 573630697882783238155335014152554802 23926103924128485712268527085046202368 464715223792531049123156 19383245667680019896796723 (by decide +kernel) n
    exact ⟨86,121,s.trans d.symm⟩
  · rw [addr]
    have s : shortcutStep^[86] (9*(issuer (294+12288*n))-1) = 3048996583302796213297004054+127173474825648610542883299603*n := by
      rw [show 9*(issuer (294+12288*n))-1=2957442694979294968347039858881+123354767328349083501124776886272*n by unfold issuer; omega]
      exact Row314AffineWordReplay.sound 86 2957442694979294968347039858881 123354767328349083501124776886272 3048996583302796213297004054 127173474825648610542883299603 (by decide +kernel) n
    have d : shortcutStep^[121] (9*(sponsor n)-1) = 3048996583302796213297004054+127173474825648610542883299603*n := by
      rw [show 9*(sponsor n)-1=5162676280945049143398015127372993217+215334935317156371410416743765415821312*n by unfold sponsor; omega]
      exact Row314AffineWordReplay.sound 121 5162676280945049143398015127372993217 215334935317156371410416743765415821312 3048996583302796213297004054 127173474825648610542883299603 (by decide +kernel) n
    exact ⟨86,121,s.trans d.symm⟩

#print axioms read_iff
#print axioms paid
end CollatzConjecture.Row314Exact62MixedCharge
