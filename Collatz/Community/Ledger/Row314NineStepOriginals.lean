import Collatz.Community.Ledger.Row314NineStepInterior
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.Row314NineStepOriginals
open Row314AffineWordReplay (sound)
open Row314RunOneSourceOriginalClient (Witness)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace Crossed
abbrev w (k : ℕ) := (1320686+1594323*k)
abbrev source (k : ℕ) := (685965329153025169508146+828092158368654626390016*k)
abbrev sourceIndex (k : ℕ) := (692420189544+835884417024*k)
abbrev tubeIndex (k : ℕ) := 321148848+1162261467*sourceIndex k
abbrev buyer (k : ℕ) := 82+576*(14923+16384*tubeIndex k)

theorem witness (k : ℕ) : Witness (source k) := by
  apply Row314NineStepInterior.reissue (source k) (4005743512447830059082444+4835703278458516698824704*k)
  · dsimp [source,Row314NineStepInterior.donor]; omega
  · apply Or.inr
    constructor
    · refine ⟨37,99,?_⟩
      have left := sound 37 685965329153025169508146 828092158368654626390016 1933636836893208725114 2334271768138930329792 (by decide +kernel) k
      have right := sound 99 24496304202287147809053162911900609 29571753202124135478115092375011328 1933636836893208725114 2334271768138930329792 (by decide +kernel) k
      convert left.trans right.symm using 2 <;> dsimp [source,Row314NineStepInterior.image] <;> omega
    · refine ⟨37,99,?_⟩
      have left := sound 37 6173687962377226525573313 7452829425317891637510144 156624583788349906732130 189076013219253356713152 (by decide +kernel) k
      have right := sound 99 2721811578031905312117018101322290 3285750355791570608679454708334592 156624583788349906732130 189076013219253356713152 (by decide +kernel) k
      convert left.trans right.symm using 2 <;> dsimp [source,Row314NineStepInterior.image] <;> omega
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
    (read : Row314CofactorCharge.reading base 39 21 1320686 0 13 (atDegree t))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (atDegree t)) :
    ThreeLowPairRank.Q P (atDegree t) := by
  obtain ⟨k,rt⟩ := (Row314CofactorCharge.decode base 39 21 t 1320686 0 13).mp read
  change t=(1320686+1594323*k) at rt
  subst t
  have actual : atDegree (1320686+1594323*k)=buyer k := by
    dsimp [atDegree,base,Row314CofactorCharge.stride,buyer,tubeIndex,sourceIndex]; ring
  rw [actual] at prior ⊢
  exact original k inv prior

end Crossed

namespace Straight
abbrev w (k : ℕ) := (380936+1594323*k)
abbrev source (k : ℕ) := (197858712220983679076146+828092158368654626390016*k)
abbrev sourceIndex (k : ℕ) := (199720541544+835884417024*k)
abbrev tubeIndex (k : ℕ) := 321148848+1162261467*sourceIndex k
abbrev buyer (k : ℕ) := 82+576*(14923+16384*tubeIndex k)

theorem witness (k : ℕ) : Witness (source k) := by
  apply Row314NineStepInterior.reissue (source k) (2310820151330653444209288+9671406556917033397649408*k)
  · dsimp [source,Row314NineStepInterior.donor]; omega
  · apply Or.inl
    constructor
    · refine ⟨41,104,?_⟩
      have left := sound 41 197858712220983679076146 828092158368654626390016 104575318402881438959 437675956526049436836 (by decide +kernel) k
      have right := sound 104 1570149717049095940313050193367602 6571500711583141217358909416669184 104575318402881438959 437675956526049436836 (by decide +kernel) k
      convert left.trans right.symm using 2 <;> dsimp [source,Row314NineStepInterior.image] <;> omega
    · refine ⟨41,104,?_⟩
      have left := sound 41 1780728409988853111685313 7452829425317891637510144 25411802371900189665824 106355257435830013151148 (by decide +kernel) k
      have right := sound 104 14131347453441863462817451740308417 59143506404248270956230184750022656 25411802371900189665824 106355257435830013151148 (by decide +kernel) k
      convert left.trans right.symm using 2 <;> dsimp [source,Row314NineStepInterior.image] <;> omega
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
    (read : Row314CofactorCharge.reading base 39 21 380936 0 13 (atDegree t))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (atDegree t)) :
    ThreeLowPairRank.Q P (atDegree t) := by
  obtain ⟨k,rt⟩ := (Row314CofactorCharge.decode base 39 21 t 380936 0 13).mp read
  change t=(380936+1594323*k) at rt
  subst t
  have actual : atDegree (380936+1594323*k)=buyer k := by
    dsimp [atDegree,base,Row314CofactorCharge.stride,buyer,tubeIndex,sourceIndex]; ring
  rw [actual] at prior ⊢
  exact original k inv prior

end Straight

theorem selected_original (t : ℕ) {P : ℕ → Prop} (inv : ∀ u, P u ↔ P (shortcutStep u))
    (read : Row314CofactorCharge.reading Crossed.base 39 21 1320686 0 13 (Crossed.atDegree t) ∨
      Row314CofactorCharge.reading Crossed.base 39 21 380936 0 13 (Crossed.atDegree t))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (Crossed.atDegree t)) :
    ThreeLowPairRank.Q P (Crossed.atDegree t) := by
  rcases read with a | b
  · exact Crossed.selected_original t inv a prior
  · exact Straight.selected_original t inv b prior

#print axioms Crossed.original
#print axioms Straight.original
#print axioms selected_original
end CollatzConjecture.Row314NineStepOriginals
