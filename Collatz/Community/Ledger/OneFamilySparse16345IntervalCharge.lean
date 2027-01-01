import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock0
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock1
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock2
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock3
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock4
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock5
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock6
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock7
import Collatz.Community.Ledger.OneFamilySparse16345IntervalChargeBlock8

namespace CollatzConjecture.OneFamilySparse16345IntervalCharge
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
set_option maxRecDepth 60000
set_option maxHeartbeats 6000000

open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

def charts : List Chart := block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8
private theorem catalogue : charts.all valid = true := by
  simp only [charts,List.all_append,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,Bool.and_self]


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
end CollatzConjecture.OneFamilySparse16345IntervalCharge
