import Collatz.Community.Ledger.Row314ThirteenStepDonor
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314ThirteenStepOriginal
open Row314AffineWordReplay (sound)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

abbrev nativeW (k : ℕ) := (17480356+43046721*k)
abbrev source (k : ℕ) := (9079305956381759313364786+22358488275953674912530432*k)
abbrev sourceIndex (k : ℕ) := (9164741254504+22568879259648*k)
abbrev tubeIndex (k : ℕ) := 321148848+1162261467*sourceIndex k
abbrev buyer (k : ℕ) := 82+576*(14923+16384*tubeIndex k)

theorem wallet (k : ℕ) : stock (1186020665055676623047976460624690+2920666982925840541048404185186304*k)=(1186020665055676623047976460624690+2920666982925840541048404185186304*k) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),(251350543775701866795852757+618970019642690137449562112*k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_55,.of243_55,Row314FootRank.b243_55[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(251350543775701866795852757+618970019642690137449562112*k))%9437184=11581138%9437184
    omega
  · change (1186020665055676623047976460624690+2920666982925840541048404185186304*k)=8266546+4718592*(251350543775701866795852757+618970019642690137449562112*k)
    omega

theorem witness (k : ℕ) : Witness (source k) := by
  refine Row314ThirteenStepDonor.reissue (source k) (1005402175102807467183411035+2475880078570760549798248448*k) ?_ (Or.inl ⟨?_,?_⟩)
  · rw [show Row314ThirteenStepDonor.donor (9*(1005402175102807467183411035+2475880078570760549798248448*k))=(1186020665055676623047976460624690+2920666982925840541048404185186304*k) by unfold Row314ThirteenStepDonor.donor; omega,wallet]
    dsimp [source]
    omega
  ·
    refine ⟨43,95,?_⟩
    change shortcutStep^[43] (9079305956381759313364786+22358488275953674912530432*k) = shortcutStep^[95] (802+11664*(9*(1005402175102807467183411035+2475880078570760549798248448*k)))
    rw [show (802+11664*(9*(1005402175102807467183411035+2475880078570760549798248448*k)))=(105543098733592316675045756810962+259907987128044159475620929077248*k) by omega]
    exact (sound 43 9079305956381759313364786 22358488275953674912530432 10797151292292132248399 26588814358957503287787 (by decide +kernel) k).trans
      (sound 95 105543098733592316675045756810962 259907987128044159475620929077248 10797151292292132248399 26588814358957503287787 (by decide +kernel) k).symm
  ·
    refine ⟨43,95,?_⟩
    change shortcutStep^[43] (9*(9079305956381759313364786+22358488275953674912530432*k)-1) = shortcutStep^[95] (9*(802+11664*(9*(1005402175102807467183411035+2475880078570760549798248448*k)))-1)
    rw [show (9*(9079305956381759313364786+22358488275953674912530432*k)-1)=(81713753607435833820283073+201226394483583074212773888*k) by omega,show (9*(802+11664*(9*(1005402175102807467183411035+2475880078570760549798248448*k)))-1)=(949887888602330850075411811298657+2339171884152397435280588361695232*k) by omega]
    exact (sound 43 81713753607435833820283073 201226394483583074212773888 291523084891887570706436 717897987691852588770249 (by decide +kernel) k).trans
      (sound 95 949887888602330850075411811298657 2339171884152397435280588361695232 291523084891887570706436 717897987691852588770249 (by decide +kernel) k).symm

theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer k)) : ThreeLowPairRank.Q P (buyer k) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex k) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex k := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex k=source k := by dsimp [sourceIndex,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness k)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _

#print axioms wallet
#print axioms witness
#print axioms original
end CollatzConjecture.Row314ThirteenStepOriginal
