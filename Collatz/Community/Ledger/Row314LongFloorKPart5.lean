import Collatz.Community.Ledger.Row314LongFloorKCore
namespace CollatzConjecture.Row314LongFloorK.Part5
open Row314Shared54Coupons (priced)
open Row314DirectAffineCoupons (stock)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem wallet14062276 (k : ℕ) : stock (44723819179472081267982795678514 + 45635421608216258453881315393536 * k) = (44723819179472081267982795678514 + 45635421608216258453881315393536 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(9478212818457726641333429 + 9671406556917033397649408 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b729_435,.of729_435,Row314FootRank.b729_435[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(9478212818457726641333429 + 9671406556917033397649408 * k)) % 18874368 = 30142162 % 18874368
    omega
  · change (44723819179472081267982795678514 + 45635421608216258453881315393536 * k) = 8266546+4718592*(9478212818457726641333429 + 9671406556917033397649408 * k)
    omega


private theorem funded14062276 : Paid 14062276 :=
  of_fee_one _ (44723819179472081267982795678514, 45635421608216258453881315393536) 89 false (fun j => wallet14062276 j) (by decide +kernel)

def cells : List ℕ := [14062276]
theorem funded : ∀ v ∈ cells, Paid v := by
  simp only [cells, List.forall_mem_cons]
  exact ⟨funded14062276, fun _ h => by cases h⟩

#print axioms funded
end CollatzConjecture.Row314LongFloorK.Part5
