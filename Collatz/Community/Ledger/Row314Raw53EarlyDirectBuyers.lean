import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source

namespace CollatzConjecture.Row314Raw53EarlyDirectBuyers
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (buyer)
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

def Paid (r : ℕ) : Prop := ∀ (k : ℕ) {P : ℕ → Prop}, (∀ n, P n ↔ P (shortcutStep n)) →
  Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+531441*k)) →
  ThreeLowPairRank.Q P (buyer (r+531441*k))

private theorem wallet345655 (k : ℕ) : stock (7246532648123909409801019186 + 11141460353568422474092118016 * k) = (7246532648123909409801019186 + 11141460353568422474092118016 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_34660,.b41472_34660Path,Row314JointInterior.b41472_34660[14]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (7246532648123909409801019186 + 11141460353568422474092118016 * k) % 77309411328 = 219230281522 % 77309411328
  omega



theorem buyer_345655 : Paid 345655 := by
  intro k P inv prior
  exact Row314SignedFloorBuyer.original 345655 531441 (7246532648123909409801019186, 11141460353568422474092118016) 90 true .zero
    (wallet345655) (by decide +kernel) k True.intro inv prior

private theorem wallet359883 (k : ℕ) : stock (11317225961947394106757370674 + 16712190530352633711138177024 * k) = (11317225961947394106757370674 + 16712190530352633711138177024 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_42162,.b124416_42162Path,Row314JointInterior.b124416_42162[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
  change (11317225961947394106757370674 + 16712190530352633711138177024 * k) % 28991029248 = 67806581554 % 28991029248
  omega



theorem buyer_359883 : Paid 359883 := by
  intro k P inv prior
  exact Row314SignedFloorBuyer.original 359883 531441 (11317225961947394106757370674, 16712190530352633711138177024) 89 true .zero
    (wallet359883) (by decide +kernel) k True.intro inv prior

private theorem wallet477915 (k : ℕ) : stock (80154509771200612662209553202 + 89131682828547379792736944128 * k) = (80154509771200612662209553202 + 89131682828547379792736944128 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨735634,419904⟩,Row314JointCheap.book729_548,.of729_548,Row314JointCheap.book729_548[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(16986954958428406749768 + 18889465931478580854784 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_77,.of243_77,Row314FootRank.b243_77[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (735634+419904*(16986954958428406749768 + 18889465931478580854784 * k)) % 339738624 = 447679378 % 339738624
    omega
  · change (80154509771200612662209553202 + 89131682828547379792736944128 * k) = 8266546+4718592*(16986954958428406749768 + 18889465931478580854784 * k)
    omega



theorem buyer_477915 : Paid 477915 := by
  intro k P inv prior
  exact Row314SignedFloorBuyer.original 477915 531441 (80154509771200612662209553202, 89131682828547379792736944128) 93 false .zero
    (wallet477915) (by decide +kernel) k True.intro inv prior

private theorem wallet484474 (k : ℕ) : stock (20801168763714506721872556582706 + 22817710804108129226940657696768 * k) = (20801168763714506721872556582706 + 22817710804108129226940657696768 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨545554,419904⟩,Row314JointCheap.book729_218,.of729_218,Row314JointCheap.book729_218[17]'(by decide +kernel), List.getElem_mem (by decide +kernel),(538127723556490685424 + 590295810358705651712 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b243_205,.of243_205,Row314FootRank.b243_205[18]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (545554+419904*(538127723556490685424 + 590295810358705651712 * k)) % 28311552 = 52219666 % 28311552
    omega
  · change (20801168763714506721872556582706 + 22817710804108129226940657696768 * k) = 50221541170+38654705664*(538127723556490685424 + 590295810358705651712 * k)
    omega



theorem buyer_484474 : Paid 484474 := by
  intro k P inv prior
  exact Row314SignedFloorBuyer.original 484474 531441 (20801168763714506721872556582706, 22817710804108129226940657696768) 101 false .zero
    (wallet484474) (by decide +kernel) k True.intro inv prior

def residues : List ℕ := [345655, 359883, 477915, 484474]

theorem selected_original (r : ℕ) (inside : r ∈ residues) : Paid r := by
  simp only [residues,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl
  · exact buyer_345655
  · exact buyer_359883
  · exact buyer_477915
  · exact buyer_484474

#print axioms buyer_345655
#print axioms buyer_359883
#print axioms buyer_477915
#print axioms buyer_484474
#print axioms selected_original
end CollatzConjecture.Row314Raw53EarlyDirectBuyers
