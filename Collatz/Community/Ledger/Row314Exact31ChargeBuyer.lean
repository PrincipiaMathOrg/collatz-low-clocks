import Collatz.Community.Ledger.Row314Exact31ThirdCharge
import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Exact31ChargeBuyer
open Row314Exact31ThirdCharge (buyer)
open Row314CommonRank (Below parent)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open Row314AffineWordReplay (sound)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

abbrev source (t : ℕ) := 364545938020976434 + 519400496868360192*t
abbrev parameter (j : ℕ) := 37778079+43046721*j
abbrev donor (j : ℕ) := 5249425740236337924489512223263261746+5981525981032121428067131771261550592*j

theorem original_of_witness (t : ℕ) (offer : Witness (source t)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (prior : Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  let s := 367976 + 524288*t
  let ix := 321148848+1162261467*s
  have addr : buyer t = 82+576*(14923+16384*ix) := by dsimp [ix,s,buyer]; omega
  rw [addr] at prior ⊢
  apply Row314RunOneSourceOriginalClient.consume ix _ inv prior
  intro h v at_source marked
  have eq : v=s := by dsimp [ix] at marked; omega
  have hs : 273737926450+990677827584*s=source t := by unfold source; dsimp [s]; omega
  rw [eq,hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ offer
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock s

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_11442,.b13824_11442Path,Row314JointInterior.b13824_11442[12]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (5249425740236337924489512223263261746+5981525981032121428067131771261550592*j)%4831838208 = 13663044658%4831838208
  omega

theorem last_witness (j : ℕ) : Witness (source (parameter j)) := by
  refine ⟨donor j, by dsimp [donor]; omega, by dsimp [donor]; omega, ?_, Or.inl ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,parameter,donor]; omega
  · refine ⟨43,119,?_⟩
    have src : source (parameter j) = 19621953367878101954807602+22358488275953674912530432*j := by unfold source parameter; omega
    have dest : donor j = 5249425740236337924489512223263261746+5981525981032121428067131771261550592*j := by unfold donor; omega
    rw [src,dest]
    exact (sound 43 19621953367878101954807602 22358488275953674912530432 23334514794532917801080 26588814358957503287787 (by decide +kernel) j).trans
      (sound 119 5249425740236337924489512223263261746 5981525981032121428067131771261550592 23334514794532917801080 26588814358957503287787 (by decide +kernel) j).symm
  · refine ⟨43,119,?_⟩
    have src : 9*source (parameter j)-1 = 176597580310902917593268417+201226394483583074212773888*j := by unfold source parameter; omega
    have dest : 9*donor j-1 = 47244831662127041320405610009369355713+53833733829289092852604185941353955328*j := by unfold donor; omega
    rw [src,dest]
    exact (sound 43 176597580310902917593268417 201226394483583074212773888 630031899452388780628823 717897987691852588770249 (by decide +kernel) j).trans
      (sound 119 47244831662127041320405610009369355713 53833733829289092852604185941353955328 630031899452388780628823 717897987691852588770249 (by decide +kernel) j).symm

theorem last_original (t : ℕ)
    (seen : Row314CofactorCharge.reading 4036138705162619529490 39 21 37778079 0 16 (buyer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (buyer t)) : ThreeLowPairRank.Q P (buyer t) := by
  obtain ⟨j,h⟩ := (Row314Exact31ThirdCharge.read_address t 37778079 16).mp seen
  apply original_of_witness t _ inv prior
  rw [h]
  exact last_witness j

#print axioms original_of_witness
#print axioms wallet
#print axioms last_witness
#print axioms last_original
end CollatzConjecture.Row314Exact31ChargeBuyer
