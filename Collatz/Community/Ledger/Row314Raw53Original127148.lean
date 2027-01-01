import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314Raw53Original6696

namespace CollatzConjecture.Row314Raw53Original127148
open Function
open Row314DirectAffineCoupons (stock val)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer)
open Row314SignedCarryBuyer (Crest)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards same_buyer signedBuyer)
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
private theorem arbitrary (x : ℕ) : Crest x 1 ∨ Crest x 3 := by
  obtain ⟨e,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  have whole : Odd (3^e*m) := (Odd.pow (by decide)).mul odd
  have unit : 3^e*m%2=1 := Nat.odd_iff.mp whole
  have choice : 3^e*m % 4=1 ∨ 3^e*m % 4=3 := by omega
  rcases choice with left|right
  · exact Or.inl ⟨e,m,fac,Nat.odd_iff.mp odd,left⟩
  · exact Or.inr ⟨e,m,fac,Nat.odd_iff.mp odd,right⟩


theorem wallet0 (k : ℕ) : stock (7996847135850131625815233330 + 11141460353568422474092118016 * k) = (7996847135850131625815233330 + 11141460353568422474092118016 * k) := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨470098,419904⟩,Row314JointCheap.book729_87,.of729_87,Row314JointCheap.book729_87[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),(26480512936413723977 + 36893488147419103232 * k),?_,?_⟩
  · refine ⟨Row314FootRank.b81_73,.of81_73,Row314FootRank.b81_73[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),?_⟩
    change (470098+419904*(26480512936413723977 + 36893488147419103232 * k)) % 663552 = 1263250 % 663552
    omega
  · change (7996847135850131625815233330 + 11141460353568422474092118016 * k) = 338088754+301989888*(26480512936413723977 + 36893488147419103232 * k)
    omega


private theorem chart0 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (127148+177147*k)-1)) 3) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (127148+177147*k))) :
    ThreeLowPairRank.Q P (buyer (127148+177147*k)) := by
  exact Row314SignedFloorBuyer.original 127148 177147 (7996847135850131625815233330,11141460353568422474092118016) 90 false .plus wallet0 (by decide +kernel) k hi inv below

private def foot_b729_654_8 : FootEntry :=
  ⟨⟨6373810,3359232⟩, Row314FootRank.b729_654[8]'(by decide +kernel),
    ⟨Row314FootRank.b729_654, .b729_654, .of729_654, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace243_119_0 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace243_119[0]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace243_119, .breplace243_119, List.getElem_mem (by decide +kernel)⟩⟩

private def c1 : Chart := ⟨foot_b729_654_8,unit_replace243_119_0,(13240256468206861718,18446744073709551616),(33514399185148618727,46693320936577302528),127148,177147,84,false⟩
private theorem chart1 (k : ℕ) (hi : Crest (shortcutStep^[24] (9*val source (127148+177147*k)-1)) 1) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (127148+177147*k))) :
    ThreeLowPairRank.Q P (buyer (127148+177147*k)) := by
  exact Row314SignedCarryBuyer.original c1 .zero .minus (by decide +kernel) k trivial hi inv below

theorem raw_original (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (127148+177147*k))) :
    ThreeLowPairRank.Q P (buyer (127148+177147*k)) := by
  rcases arbitrary (shortcutStep^[24] (9*val source (127148+177147*k)-1)) with lo | hi
  · exact chart1 k lo inv below
  · exact chart0 k hi inv below

theorem signed_original (g : Guard) (mem : g ∈ guards) (i : ℕ)
    (addr : raw g.nativeRow i % 177147 = 127148) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ mem] at below ⊢
  have eqn : raw g.nativeRow i = 127148+177147*(raw g.nativeRow i/177147) := by omega
  rw [eqn] at below ⊢
  exact raw_original _ inv below
#print axioms raw_original
#print axioms signed_original
end CollatzConjecture.Row314Raw53Original127148
