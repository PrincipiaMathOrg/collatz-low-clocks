import Collatz.Community.Ledger.OneFamilySparse2828PoleScreen
import Collatz.Community.Ledger.OneFamilySparseSourcePrice
import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
namespace CollatzConjecture.OneFamilySparseSiblingReturn5312
open TriplingPaperOccupancyCensus TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilySparse2828PoleScreen OneFamilyChainEndToEnd
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
def issuer : RequestRay := ⟨720063,497664,109236250,75497472⟩
def sibling : RequestRay := ⟨720063,497664,46084042,31850496⟩
def screen (r : RequestRay) := decide (r=issuer) || atClock 48 260231194 603979776 r

private def pack := numericGroup05[2]'(by decide)
private theorem registered : sibling ∈ paperRequests := by
  rw [original_numeric_rows]
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨pack, List.mem_flatten.mpr ⟨numericGroup05, ?_, ?_⟩, ?_⟩
  · exact List.mem_of_getElem? (i:=5) (show verifiedPackedGroups[5]?=some numericGroup05 from rfl)
  · exact List.getElem_mem (n:=2) (by decide : 2<numericGroup05.length)
  · exact List.mem_of_getElem? (i:=63) (show (certifiedReader pack.count pack.start pack.bits)[63]?=some sibling by decide +kernel)

theorem along_filing (table : paperRequests.all screen=true) (j : ℕ) (live : S (260231194+603979776*j)) :
    S (109785034+254803968*j) := by
  obtain ⟨r,mem,t,_,filed,_,kept⟩ := sparse_iff.mp live
  have ok := List.all_eq_true.mp table r mem
  simp only [screen,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with rfl|dead
  · change 109236250+75497472*t=260231194+603979776*j at filed
    have param : t=2+8*j := by omega
    have filing : parent sibling t=109785034+254803968*j := by dsimp [parent,sibling];omega
    rw [←filing]
    apply sparse_of_request registered (by decide) (by dsimp [parent,sibling];omega)
    exact kept
  · have fail := soundAtClock dead filed
    simp_all

theorem original_of_table (table : paperRequests.all screen=true) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ n,P n↔P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (260231194+603979776*j)) :
    Q P (260231194+603979776*j) := by
  have prior := OneFamilySparseSourcePrice.comparison (show 0<(109785034+254803968*j) by omega)
    (show (109785034+254803968*j)%9=1 by omega)
    (show 109785034+254803968*j<260231194+603979776*j by omega) (along_filing table j) below
  have left0 := label_iterate inv 26 (260231194+603979776*j)
  have right0 := label_iterate inv 20 (109785034+254803968*j)
  rw [row 260231194 603979776 26 2060795 4782969 j (by decide +kernel) (by decide +kernel)] at left0
  rw [row 109785034 254803968 20 2060795 4782969 j (by decide +kernel) (by decide +kernel)] at right0
  have left1 := label_iterate inv 26 (2342080745+5435817984*j)
  have right1 := label_iterate inv 20 (988065305+2293235712*j)
  rw [row 2342080745 5435817984 26 55641431 129140163 j (by decide +kernel) (by decide +kernel)] at left1
  rw [row 988065305 2293235712 20 55641431 129140163 j (by decide +kernel) (by decide +kernel)] at right1
  change P (109785034+254803968*j)↔P (9*(109785034+254803968*j)-1) at prior
  rw [show 9*(109785034+254803968*j)-1=988065305+2293235712*j by omega] at prior
  change P (260231194+603979776*j)↔P (9*(260231194+603979776*j)-1)
  rw [show 9*(260231194+603979776*j)-1=2342080745+5435817984*j by omega]
  exact (left0.trans right0.symm).trans (prior.trans (right1.trans left1.symm))
#print axioms along_filing
#print axioms original_of_table
end CollatzConjecture.OneFamilySparseSiblingReturn5312
