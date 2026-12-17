import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock0
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock1
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock2
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock3
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock4
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock5
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock6
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock7
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock8
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock9
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock10
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock11
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock12
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock13
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock14
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock15
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock16
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock17
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock18
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock19
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock20
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock21
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock22
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock23
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock24
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock25
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock26
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock27
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock28
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock29
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock30
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock31
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock32
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock33
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock34
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock35
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock36
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock37
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock38
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock39
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock40
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock41
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock42
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock43
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock44
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock45
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock46
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock47
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock48
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock49
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock50
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock51
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock52
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock53
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock54
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock55
import Collatz.Community.Ledger.OneFamilySparseFourClockCatalogueBlock56

namespace CollatzConjecture.OneFamilySparseFourClockCatalogue
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

def charts : List Chart := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56
private theorem catalogue : charts.all valid = true := by
  simp only [charts,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40,checked41,checked42,checked43,checked44,checked45,checked46,checked47,checked48,checked49,checked50,checked51,checked52,checked53,checked54,checked55,checked56,Bool.and_self]

/-- The fixed-charge Jacobi coefficient selects one of the original two-port comparisons. -/
def Selected (B : ℕ) : Prop := ∃ c ∈ charts, Accepts B c.b (2^c.two*3^c.three)

theorem support (B : ℕ) : Selected B ↔ ∃ c ∈ charts, ∃ j, B = c.b+c.s*j := by
  constructor
  · rintro ⟨c,mem,paid⟩
    have ok := of_decide_eq_true (show decide _ = true from List.all_eq_true.mp catalogue c mem)
    rcases (actual_membership B c.b c.two c.three).mp paid with ⟨j,h⟩
    exact ⟨c,mem,j,by rw [ok.2.1]; exact h⟩
  · rintro ⟨c,mem,j,rfl⟩
    have ok := of_decide_eq_true (show decide _ = true from List.all_eq_true.mp catalogue c mem)
    refine ⟨c,mem,(actual_membership _ _ _ _).mpr ⟨j,?_⟩⟩
    rw [ok.2.1]

theorem selected_original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (B : ℕ) (reading : Selected B) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨c,mem,j,rfl⟩ := (support B).mp reading
  have ok := of_decide_eq_true (show decide _ = true from List.all_eq_true.mp catalogue c mem)
  have low := paidPort inv _ _ _ _ _ _ _ j ok.2.2.1 below
  have high := paidPort inv _ _ _ _ _ _ _ j ok.2.2.2 below
  have pos := ok.1
  change P (c.b+c.s*j) ↔ P (9*(c.b+c.s*j)-1)
  have eqUpper : 9*(c.b+c.s*j)-1 = (9*c.b-1)+(9*c.s)*j := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [eqUpper]
  exact low.trans high.symm

#print axioms support
#print axioms selected_original
end CollatzConjecture.OneFamilySparseFourClockCatalogue
