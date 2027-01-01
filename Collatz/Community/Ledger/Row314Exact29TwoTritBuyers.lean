import Collatz.Community.Ledger.Row314Exact29Crest1865
import Collatz.Community.Ledger.Row314BoardCrestTriple

namespace CollatzConjecture.Row314Exact29TwoTritBuyers
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open Row314AffineWordReplay (sound)
open Row314Exact29Crest1865 (source donor sourceIndex tubeIndex)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem lift {x y X Y h g : ℕ} (left : shortcutStep^[h] x=X)
    (right : shortcutStep^[g] y=Y) (hit : Meets X Y) : Meets x y := by
  obtain ⟨i,j,eqn⟩ := hit
  refine ⟨i+h,j+g,?_⟩
  rw [Function.iterate_add_apply shortcutStep i h,Function.iterate_add_apply shortcutStep j g,left,right,eqn]
private theorem flip {x y : ℕ} (hit : Meets x y) : Meets y x := by
  obtain ⟨i,j,eqn⟩ := hit
  exact ⟨j,i,eqn.symm⟩


private theorem oddOne (j : ℕ) : Witness (source (0+4*j)) := by
  have sl : shortcutStep^[43] (source (0+4*j))=(96012564935438696+450283905890997363*j) := by
    calc shortcutStep^[43] (source (0+4*j)) = shortcutStep^[43] (242210402292351190834+1135928886651103739904*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (96012564935438696+450283905890997363*j) := sound 43 242210402292351190834 1135928886651103739904 96012564935438696 450283905890997363 (by decide +kernel) j
         _ = (96012564935438696+450283905890997363*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have su : shortcutStep^[43] (9*(source (0+4*j))-1)=(7777017759770534063+36472996377170786403*j) := by
    calc shortcutStep^[43] (9*(source (0+4*j))-1) = shortcutStep^[43] (2179893620631160717505+10223359979859933659136*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (7777017759770534063+36472996377170786403*j) := sound 43 2179893620631160717505 10223359979859933659136 7777017759770534063 36472996377170786403 (by decide +kernel) j
         _ = (7777017759770534063+36472996377170786403*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have dl : shortcutStep^[106] (donor (0+4*j))=(7777017759770534063+36472996377170786403*j) := by
    calc shortcutStep^[106] (donor (0+4*j)) = shortcutStep^[106] (155691067726525641471352369137970+730166745731460135262101046296576*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (7777017759770534063+36472996377170786403*j) := sound 106 155691067726525641471352369137970 730166745731460135262101046296576 7777017759770534063 36472996377170786403 (by decide +kernel) j
         _ = (7777017759770534063+36472996377170786403*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have du : shortcutStep^[106] (9*(donor (0+4*j))-1)=(96012564935438696+450283905890997363*j) := by
    calc shortcutStep^[106] (9*(donor (0+4*j))-1) = shortcutStep^[106] (1401219609538730773242171322241729+6571500711583141217358909416669184*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (96012564935438696+450283905890997363*j) := sound 106 1401219609538730773242171322241729 6571500711583141217358909416669184 96012564935438696 450283905890997363 (by decide +kernel) j
         _ = (96012564935438696+450283905890997363*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  refine ⟨donor (0+4*j),by first | omega | (dsimp only [donor]; omega),by first | omega | (dsimp only [donor]; omega),?_,Or.inr ⟨⟨43,106,sl.trans du.symm⟩,⟨43,106,su.trans dl.symm⟩⟩⟩
  rw [Row314Exact29Crest1865.wallet]; dsimp [source,donor]; omega
private theorem oddWallet (j : ℕ) : stock (381426592230656036863500962098+534790096971284278756421664768*j)=(381426592230656036863500962098+534790096971284278756421664768*j) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (381426592230656036863500962098+534790096971284278756421664768*j)%309237645312=908794612018%309237645312
  omega
private theorem oddThree (j : ℕ) : Witness (source (2+4*j)) := by
  have sl : shortcutStep^[43] (source (2+4*j))=(963463553642812133+1350851717672992089*j) := by
    calc shortcutStep^[43] (source (2+4*j)) = shortcutStep^[43] (810174845617903060786+1135928886651103739904*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (963463553642812133+1350851717672992089*j) := sound 43 810174845617903060786 1135928886651103739904 963463553642812133 1350851717672992089 (by decide +kernel) j
         _ = (963463553642812133+1350851717672992089*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have su : shortcutStep^[43] (9*(source (2+4*j))-1)=(8671171982785309088+12157665459056928801*j) := by
    calc shortcutStep^[43] (9*(source (2+4*j))-1) = shortcutStep^[43] (7291573610561127547073+10223359979859933659136*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (8671171982785309088+12157665459056928801*j) := sound 43 7291573610561127547073 10223359979859933659136 8671171982785309088 12157665459056928801 (by decide +kernel) j
         _ = (8671171982785309088+12157665459056928801*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have dl : shortcutStep^[94] ((381426592230656036863500962098+534790096971284278756421664768*j))=(8671171982785309088+12157665459056928801*j) := by
    calc shortcutStep^[94] ((381426592230656036863500962098+534790096971284278756421664768*j)) = shortcutStep^[94] (381426592230656036863500962098+534790096971284278756421664768*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (8671171982785309088+12157665459056928801*j) := sound 94 381426592230656036863500962098 534790096971284278756421664768 8671171982785309088 12157665459056928801 (by decide +kernel) j
         _ = (8671171982785309088+12157665459056928801*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have du : shortcutStep^[94] (9*((381426592230656036863500962098+534790096971284278756421664768*j))-1)=(963463553642812133+1350851717672992089*j) := by
    calc shortcutStep^[94] (9*((381426592230656036863500962098+534790096971284278756421664768*j))-1) = shortcutStep^[94] (3432839330075904331771508658881+4813110872741558508807794982912*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (963463553642812133+1350851717672992089*j) := sound 94 3432839330075904331771508658881 4813110872741558508807794982912 963463553642812133 1350851717672992089 (by decide +kernel) j
         _ = (963463553642812133+1350851717672992089*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  refine ⟨(381426592230656036863500962098+534790096971284278756421664768*j),by first | omega | (dsimp only [donor]; omega),by first | omega | (dsimp only [donor]; omega),?_,Or.inr ⟨⟨43,94,sl.trans du.symm⟩,⟨43,94,su.trans dl.symm⟩⟩⟩
  rw [oddWallet]; dsimp [source]; omega
private theorem calledWallet (j : ℕ) : stock (824137806614494253509125045298+2852213850513516153367582212096*j)=(824137806614494253509125045298+2852213850513516153367582212096*j) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩,Row314JointCheap.book729_220,.of729_220,Row314JointCheap.book729_220[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),(87328784371958229648708+302231454903657293676544*j),?_,?_⟩
  · refine ⟨Row314FootRank.b81_28,.of81_28,Row314FootRank.b81_28[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (546706+419904*(87328784371958229648708+302231454903657293676544*j))%147456=198802%147456
    omega
  · change (824137806614494253509125045298+2852213850513516153367582212096*j)=12287026+9437184*(87328784371958229648708+302231454903657293676544*j)
    omega
private theorem calledEven (j : ℕ) : Witness (source (1263+4374*j)) := by
  have sl : shortcutStep^[42] (source (1263+4374*j))=(853638935100107136380+2954312706550833698643*j) := by
    calc shortcutStep^[42] (source (1263+4374*j)) = shortcutStep^[42] (358911756362378357065522+1242138237552981939585024*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (853638935100107136380+2954312706550833698643*j) := sound 42 358911756362378357065522 1242138237552981939585024 853638935100107136380 2954312706550833698643 (by decide +kernel) j
         _ = (853638935100107136380+2954312706550833698643*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have su : shortcutStep^[42] (9*(source (1263+4374*j))-1)=3*(7682750415900964227206+26588814358957503287787*j)+2 := by
    calc shortcutStep^[42] (9*(source (1263+4374*j))-1) = shortcutStep^[42] (3230205807261405213589697+11179244137976837456265216*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (23048251247702892681620+79766443076872509863361*j) := sound 42 3230205807261405213589697 11179244137976837456265216 23048251247702892681620 79766443076872509863361 (by decide +kernel) j
         _ = 3*(7682750415900964227206+26588814358957503287787*j)+2 := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have dl : shortcutStep^[98] ((824137806614494253509125045298+2852213850513516153367582212096*j))=(853638935100107136380+2954312706550833698643*j) := by
    calc shortcutStep^[98] ((824137806614494253509125045298+2852213850513516153367582212096*j)) = shortcutStep^[98] (824137806614494253509125045298+2852213850513516153367582212096*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (853638935100107136380+2954312706550833698643*j) := sound 98 824137806614494253509125045298 2852213850513516153367582212096 853638935100107136380 2954312706550833698643 (by decide +kernel) j
         _ = (853638935100107136380+2954312706550833698643*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have du : shortcutStep^[98] (9*(824137806614494253509125045298+2852213850513516153367582212096*j)-1)=(7682750415900964227206+26588814358957503287787*j) := by
    calc shortcutStep^[98] (9*(824137806614494253509125045298+2852213850513516153367582212096*j)-1) = shortcutStep^[98] (7417240259530448281582125407681+25669924654621645380308239908864*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (7682750415900964227206+26588814358957503287787*j) := sound 98 7417240259530448281582125407681 25669924654621645380308239908864 7682750415900964227206 26588814358957503287787 (by decide +kernel) j
         _ = (7682750415900964227206+26588814358957503287787*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have ol : shortcutStep^[105] (donor (1263+4374*j))=9*(7682750415900964227206+26588814358957503287787*j)+8 := by
    calc shortcutStep^[105] (donor (1263+4374*j)) = shortcutStep^[105] (230705841032435063350479757737281842+798437336457351657909107494125305856*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (69144753743108678044862+239299329230617529590083*j) := sound 105 230705841032435063350479757737281842 798437336457351657909107494125305856 69144753743108678044862 239299329230617529590083 (by decide +kernel) j
         _ = 9*(7682750415900964227206+26588814358957503287787*j)+8 := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have ou : shortcutStep^[105] (9*(donor (1263+4374*j))-1)=(853638935100107136380+2954312706550833698643*j) := by
    calc shortcutStep^[105] (9*(donor (1263+4374*j))-1) = shortcutStep^[105] (2076352569291915570154317819635536577+7185936028116164921181967447127752704*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (853638935100107136380+2954312706550833698643*j) := sound 105 2076352569291915570154317819635536577 7185936028116164921181967447127752704 853638935100107136380 2954312706550833698643 (by decide +kernel) j
         _ = (853638935100107136380+2954312706550833698643*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  rcases Row314BoardCrestTriple.meets (7682750415900964227206+26588814358957503287787*j) with low | high
  · refine ⟨(824137806614494253509125045298+2852213850513516153367582212096*j),by omega,by omega,?_,Or.inl ⟨⟨42,98,sl.trans dl.symm⟩,lift su du (flip low)⟩⟩
    rw [calledWallet]; dsimp [source]; omega
  · refine ⟨donor (1263+4374*j),by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inr ⟨⟨42,105,sl.trans ou.symm⟩,lift su ol high⟩⟩
    rw [Row314Exact29Crest1865.wallet]; dsimp [source,donor]; omega
theorem calledWitness (n : ℕ) : Witness (source (1263+2187*n)) := by
  by_cases even : n%2=0
  · have idx : 1263+2187*n=1263+4374*(n/2) := by omega
    rw [idx]
    exact calledEven _
  · by_cases first : (1263+2187*n)%4=0
    · have idx : 1263+2187*n=0+4*((1263+2187*n)/4) := by omega
      rw [idx]
      exact oddOne _
    · have idx : 1263+2187*n=2+4*((1263+2187*n)/4) := by omega
      rw [idx]
      exact oddThree _
theorem calledOriginal (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*tubeIndex (1263+2187*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*tubeIndex (1263+2187*n))) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex (1263+2187*n)) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex (1263+2187*n) := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex (1263+2187*n)=source (1263+2187*n) := by dsimp [sourceIndex,Row314Exact29Crest1865.t,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (calledWitness n)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _
theorem calledParameter (n : ℕ) : Row314Exact29Crest1865.t (1263+2187*n)=2764046+4782969*n := by dsimp [Row314Exact29Crest1865.t]; omega
#print axioms calledOriginal
private theorem interiorWallet (j : ℕ) : stock (6170815352207765248999464754+713053462628379038341895553024*j)=(6170815352207765248999464754+713053462628379038341895553024*j) := by
  apply stock_floor (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_33970,.b124416_33970Path,Row314JointInterior.b124416_33970[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (6170815352207765248999464754+713053462628379038341895553024*j)%77309411328=98417811250%77309411328
  omega
private theorem interiorEven (j : ℕ) : Witness (source (37+4374*j)) := by
  have sl : shortcutStep^[42] (source (37+4374*j))=(25566832166562985823+2954312706550833698643*j) := by
    calc shortcutStep^[42] (source (37+4374*j)) = shortcutStep^[42] (10749552603815060784946+1242138237552981939585024*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (25566832166562985823+2954312706550833698643*j) := sound 42 10749552603815060784946 1242138237552981939585024 25566832166562985823 2954312706550833698643 (by decide +kernel) j
         _ = (25566832166562985823+2954312706550833698643*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have su : shortcutStep^[42] (9*(source (37+4374*j))-1)=3*(230101489499066872193+26588814358957503287787*j)+2 := by
    calc shortcutStep^[42] (9*(source (37+4374*j))-1) = shortcutStep^[42] (96745973434335547064513+11179244137976837456265216*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (690304468497200616581+79766443076872509863361*j) := sound 42 96745973434335547064513 11179244137976837456265216 690304468497200616581 79766443076872509863361 (by decide +kernel) j
         _ = 3*(230101489499066872193+26588814358957503287787*j)+2 := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have dl : shortcutStep^[96] ((6170815352207765248999464754+713053462628379038341895553024*j))=(25566832166562985823+2954312706550833698643*j) := by
    calc shortcutStep^[96] ((6170815352207765248999464754+713053462628379038341895553024*j)) = shortcutStep^[96] (6170815352207765248999464754+713053462628379038341895553024*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (25566832166562985823+2954312706550833698643*j) := sound 96 6170815352207765248999464754 713053462628379038341895553024 25566832166562985823 2954312706550833698643 (by decide +kernel) j
         _ = (25566832166562985823+2954312706550833698643*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have du : shortcutStep^[96] (9*(6170815352207765248999464754+713053462628379038341895553024*j)-1)=(230101489499066872193+26588814358957503287787*j) := by
    calc shortcutStep^[96] (9*(6170815352207765248999464754+713053462628379038341895553024*j)-1) = shortcutStep^[96] (55537338169869887240995182785+6417481163655411345077059977216*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (230101489499066872193+26588814358957503287787*j) := sound 96 55537338169869887240995182785 6417481163655411345077059977216 230101489499066872193 26588814358957503287787 (by decide +kernel) j
         _ = (230101489499066872193+26588814358957503287787*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have ol : shortcutStep^[105] (donor (37+4374*j))=9*(230101489499066872193+26588814358957503287787*j)+8 := by
    calc shortcutStep^[105] (donor (37+4374*j)) = shortcutStep^[105] (6909733465742531892645787047381298+798437336457351657909107494125305856*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (2070913405491601849745+239299329230617529590083*j) := sound 105 6909733465742531892645787047381298 798437336457351657909107494125305856 2070913405491601849745 239299329230617529590083 (by decide +kernel) j
         _ = 9*(230101489499066872193+26588814358957503287787*j)+8 := by first | rfl | omega | (dsimp only [source,donor]; omega)
  have ou : shortcutStep^[105] (9*(donor (37+4374*j))-1)=(25566832166562985823+2954312706550833698643*j) := by
    calc shortcutStep^[105] (9*(donor (37+4374*j))-1) = shortcutStep^[105] (62187601191682787033812083426431681+7185936028116164921181967447127752704*j) := congrArg _ (by first | rfl | omega | (dsimp only [source,donor]; omega))
         _ = (25566832166562985823+2954312706550833698643*j) := sound 105 62187601191682787033812083426431681 7185936028116164921181967447127752704 25566832166562985823 2954312706550833698643 (by decide +kernel) j
         _ = (25566832166562985823+2954312706550833698643*j) := by first | rfl | omega | (dsimp only [source,donor]; omega)
  rcases Row314BoardCrestTriple.meets (230101489499066872193+26588814358957503287787*j) with low | high
  · refine ⟨(6170815352207765248999464754+713053462628379038341895553024*j),by omega,by omega,?_,Or.inl ⟨⟨42,96,sl.trans dl.symm⟩,lift su du (flip low)⟩⟩
    rw [interiorWallet]; dsimp [source]; omega
  · refine ⟨donor (37+4374*j),by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inr ⟨⟨42,105,sl.trans ou.symm⟩,lift su ol high⟩⟩
    rw [Row314Exact29Crest1865.wallet]; dsimp [source,donor]; omega
theorem interiorWitness (n : ℕ) : Witness (source (37+2187*n)) := by
  by_cases even : n%2=0
  · have idx : 37+2187*n=37+4374*(n/2) := by omega
    rw [idx]
    exact interiorEven _
  · by_cases first : (37+2187*n)%4=0
    · have idx : 37+2187*n=0+4*((37+2187*n)/4) := by omega
      rw [idx]
      exact oddOne _
    · have idx : 37+2187*n=2+4*((37+2187*n)/4) := by omega
      rw [idx]
      exact oddThree _
theorem interiorOriginal (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (82+576*(14923+16384*tubeIndex (37+2187*n)))) :
    ThreeLowPairRank.Q P (82+576*(14923+16384*tubeIndex (37+2187*n))) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex (37+2187*n)) _ inv prior
  intro h v at_source marked
  have hv : v=sourceIndex (37+2187*n) := by dsimp [tubeIndex] at marked; omega
  subst v
  have hs : 273737926450+990677827584*sourceIndex (37+2187*n)=source (37+2187*n) := by dsimp [sourceIndex,Row314Exact29Crest1865.t,source]; omega
  rw [hs] at at_source
  apply Row314RunOneSourceOriginalClient.funded_of_witness at_source _ (interiorWitness n)
  rw [←hs]
  exact Row314RunOneSourceOriginalClient.selected_stock _
theorem interiorParameter (n : ℕ) : Row314Exact29Crest1865.t (37+2187*n)=82784+4782969*n := by dsimp [Row314Exact29Crest1865.t]; omega
#print axioms interiorOriginal
end CollatzConjecture.Row314Exact29TwoTritBuyers
