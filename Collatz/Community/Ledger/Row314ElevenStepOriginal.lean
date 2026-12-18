import Collatz.Community.Ledger.Row314ElevenStepDonor
import Collatz.Community.Ledger.Row314Shared54Carry002
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314BoardCrestTriple
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314ElevenStepOriginal
open Row314AffineWordReplay (sound)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev w (k : ℕ) := (3609817+4782969*k)
abbrev source (k : ℕ) := (1874941107949791404181298+2484276475105963879170048*k)
abbrev sourceIndex (k : ℕ) := (1892584103272+2507653251072*k)
abbrev tubeIndex (k : ℕ) := 321148848+1162261467*sourceIndex k
abbrev buyer (k : ℕ) := 82+576*(14923+16384*tubeIndex k)

private theorem bridge {a b x y i j : ℕ} (ha : shortcutStep^[i] a=x) (hb : shortcutStep^[j] b=y)
    (xy : Meets x y) : Meets a b := by
  obtain ⟨l,r,hit⟩ := xy
  exact ⟨l+i,r+j,by rw [Function.iterate_add_apply,Function.iterate_add_apply,ha,hb,hit]⟩

private theorem called (k : ℕ) : stock (17634361211541961867075323149143858+23365335863406724328387233481490432*k)=(17634361211541961867075323149143858+23365335863406724328387233481490432*k) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨542098,419904⟩,Row314JointCheap.book729_212,.of729_212,Row314JointCheap.book729_212[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),(934302076315453946170559095+1237940039285380274899124224*k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_189,.of243_189,Row314FootRank.b243_189[24]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (542098+419904*(934302076315453946170559095+1237940039285380274899124224*k))%95551488=169950034%95551488
    omega
  · change (17634361211541961867075323149143858+23365335863406724328387233481490432*k)=24366898+18874368*(934302076315453946170559095+1237940039285380274899124224*k)
    omega

private theorem carry (k : ℕ) : stock (36779735536234160044946924160658+48732747586508279901678924201984*k)=2^30*(36779735536234160044946924160658+48732747586508279901678924201984*k) := by
  have h := Row314Shared54Coupons.carry56 (13532364639321286017860+17930235239645684170752*k)
  change stock (1357563538+2717908992*(13532364639321286017860+17930235239645684170752*k))=2^30*(1357563538+2717908992*(13532364639321286017860+17930235239645684170752*k)) at h
  rwa [show 1357563538+2717908992*(13532364639321286017860+17930235239645684170752*k)=(36779735536234160044946924160658+48732747586508279901678924201984*k) by omega] at h

theorem witness (k : ℕ) : Witness (source k) := by
  have sLow : shortcutStep^[43] (1874941107949791404181298+2484276475105963879170048*k)=(2229688359873190310966+2954312706550833698643*k) := by
    exact sound 43 1874941107949791404181298 2484276475105963879170048 2229688359873190310966 2954312706550833698643 (by decide +kernel) k
  have sHigh : shortcutStep^[43] (9*(1874941107949791404181298+2484276475105963879170048*k)-1)=(60201585716576138395745+79766443076872509863361*k) := by
    rw [show (9*(1874941107949791404181298+2484276475105963879170048*k)-1)=(16874469971548122637631681+22358488275953674912530432*k) by omega]
    exact sound 43 16874469971548122637631681 22358488275953674912530432 60201585716576138395745 79766443076872509863361 (by decide +kernel) k
  have negLow : shortcutStep^[91] (36779735536234160044946924160658+48732747586508279901678924201984*k)=(2229688359873190310966+2954312706550833698643*k) := by
    exact sound 91 36779735536234160044946924160658 48732747586508279901678924201984 2229688359873190310966 2954312706550833698643 (by decide +kernel) k
  have negHigh : shortcutStep^[91] (9*(36779735536234160044946924160658+48732747586508279901678924201984*k)-1)=(20067195238858712798581+26588814358957503287787*k) := by
    rw [show (9*(36779735536234160044946924160658+48732747586508279901678924201984*k)-1)=(331017619826107440404522317445921+438594728278574519115110317817856*k) by omega]
    exact sound 91 331017619826107440404522317445921 438594728278574519115110317817856 20067195238858712798581 26588814358957503287787 (by decide +kernel) k
  have posLow : shortcutStep^[100] (9*(697452762761181109000537683144850+924117287566379233691096636719104*k)-1)=(2229688359873190310966+2954312706550833698643*k) := by
    rw [show (9*(697452762761181109000537683144850+924117287566379233691096636719104*k)-1)=(6277074864850629981004839148303649+8317055588097413103219869730471936*k) by omega]
    exact sound 100 6277074864850629981004839148303649 8317055588097413103219869730471936 2229688359873190310966 2954312706550833698643 (by decide +kernel) k
  have posHigh : shortcutStep^[100] (697452762761181109000537683144850+924117287566379233691096636719104*k)=(180604757149728415187237+239299329230617529590083*k) := by
    exact sound 100 697452762761181109000537683144850 924117287566379233691096636719104 180604757149728415187237 239299329230617529590083 (by decide +kernel) k
  have fork := Row314BoardCrestTriple.meets (20067195238858712798581+26588814358957503287787*k)
  rw [show 3*(20067195238858712798581+26588814358957503287787*k)+2=(60201585716576138395745+79766443076872509863361*k) by omega,show 9*(20067195238858712798581+26588814358957503287787*k)+8=(180604757149728415187237+239299329230617529590083*k) by omega] at fork
  rcases fork with neg | pos
  · obtain ⟨i,j,neg⟩ := neg
    refine ⟨(36779735536234160044946924160658+48732747586508279901678924201984*k),by omega,by omega,?_,Or.inl ⟨⟨43,91,sLow.trans negLow.symm⟩,?_⟩⟩
    · rw [carry]; dsimp [source]; omega
    · exact bridge sHigh negHigh ⟨j,i,neg.symm⟩
  · apply Row314ElevenStepDonor.reissue (source k) (3737208305261815784682236385+4951760157141521099596496896*k)
    · rw [show Row314ElevenStepDonor.donor (1+9*(3737208305261815784682236385+4951760157141521099596496896*k))=(17634361211541961867075323149143858+23365335863406724328387233481490432*k) by unfold Row314ElevenStepDonor.donor; omega,called]
      dsimp [source]; omega
    · rw [show Row314ElevenStepDonor.image (1+9*(3737208305261815784682236385+4951760157141521099596496896*k))=(697452762761181109000537683144850+924117287566379233691096636719104*k) by unfold Row314ElevenStepDonor.image; omega]
      exact Or.inr ⟨⟨43,100,sLow.trans posLow.symm⟩,bridge sHigh posHigh pos⟩

theorem original (k : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer k)) : ThreeLowPairRank.Q P (buyer k) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex k) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex k := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex k=source k := by dsimp [sourceIndex,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (witness k)
  rw [←hs]; exact Row314RunOneSourceOriginalClient.selected_stock _

abbrev base : ℕ := 4036138705162619529490
abbrev atDegree (t : ℕ) := base+Row314CofactorCharge.stride 39 21*t
theorem selected_original (t : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (read : Row314CofactorCharge.reading base 39 21 3609817 0 14 (atDegree t))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (atDegree t)) :
    ThreeLowPairRank.Q P (atDegree t) := by
  obtain ⟨k,rt⟩ := (Row314CofactorCharge.decode base 39 21 t 3609817 0 14).mp read
  change t=(3609817+4782969*k) at rt
  subst t
  have actual : atDegree (3609817+4782969*k)=buyer k := by
    dsimp [atDegree,base,Row314CofactorCharge.stride,buyer,tubeIndex,sourceIndex]; ring
  rw [actual] at prior ⊢
  exact original k inv prior

#print axioms witness
#print axioms original
#print axioms selected_original
end CollatzConjecture.Row314ElevenStepOriginal
