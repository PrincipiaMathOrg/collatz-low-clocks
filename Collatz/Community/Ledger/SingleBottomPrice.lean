import Collatz.Community.Ledger.OneBottomTransport
import Collatz.Community.Ledger.ThirdTypedPurchase
namespace CollatzConjecture.SingleBottomPrice
open Finset Function TriplingNineStackedThree EvenCoverActualParent
open OneBottomTransport (d G hit)
open private low224 from Collatz.Community.Ledger.ThreeExtendedSkipRank
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000

theorem row (q : ℕ) : ∃ k,G q=244+288*k ∧ (56+72*k)%32=16 ∧ k%12≠9 := by
  refine ⟨1415+16384*q,?_,by omega,by omega⟩
  unfold G;omega

theorem bottom_price (q : ℕ) : W (G q)=81000*G q := by
  obtain ⟨k,shape,height,phase⟩:=row q
  have index : G q/288=k := by omega
  have low : ¬2^19 ∣ 56+72*k := by
    intro d
    obtain ⟨n,hn⟩:=(by decide : (32:ℕ)∣2^19).trans d
    omega
  have ext : ThreeExtendedSkipRank.W (G q)=81*G q := by
    rw [shape,low224 k low,residueRank_224,ite_eq_right phase]
  have nonspecial : ¬((G q)%288=244 ∧ 2^39∣56+72*(G q/288)) := by
    rintro ⟨_,v⟩;rw [index] at v
    exact low ((by decide : (2:ℕ)^19 ∣ 2^39).trans v)
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right nonspecial];split <;> rw [ext] <;> ring

theorem current_price (q : ℕ) : W (d q)=ExactEvenGatePrice.rate*d q := by
  have shape : d q=10+288*(1+12*q) := by unfold d;omega
  rw [shape,ExactEvenGatePrice.price]

theorem discount (q : ℕ) : 2^65*W (G q)<W (d q) := by
  rw [bottom_price,current_price]
  have size : G q≤1369*d q := by unfold G d;omega
  have bound : 2^65*(81000*1369)<ExactEvenGatePrice.rate := by decide +kernel
  have pos : 0<d q := by unfold d;omega
  calc
    2^65*(81000*G q) ≤ 2^65*(81000*(1369*d q)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ size)
    _ = (2^65*(81000*1369))*d q := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right bound pos

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) {B q : ℕ}
    (h : hit q) (fee : 81000*G q<W B) (outer : TriplingAgreementBelowWith W P B) :
    P (d q) ↔ P (9*d q-1) := by
  apply (OneBottomTransport.transport inv h).mpr
  apply outer _ (by unfold G;omega) (by unfold G;omega)
  rwa [bottom_price]

instance instHit (q : ℕ) : Decidable (hit q) := by unfold hit;infer_instance

def frontier (B : ℕ) := (ThirdTypedPurchase.frontier B).filter fun e =>
  ¬(e%3456=298 ∧ hit (e/3456) ∧ 81000*G (e/3456)<W B)

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔
    (∀ B, Bottom B → TriplingAgreementBelowWith W P B → ∀ e∈frontier B,P e ↔ P (9*e-1)) := by
  constructor
  · intro all B bot outer e mem
    exact (ThirdTypedPurchase.criterion inv).mp all B bot outer e (mem_filter.mp mem).1
  intro all
  apply (ThirdTypedPurchase.criterion inv).mpr
  intro B bot outer e mem
  by_cases found : e%3456=298 ∧ hit (e/3456) ∧ 81000*G (e/3456)<W B
  · have form : e=d (e/3456) := by unfold d;omega
    exact form ▸ pay inv found.2.1 found.2.2 outer
  exact all B bot outer e (mem_filter.mpr ⟨mem,found⟩)

theorem count {B : ℕ} (large : WholeParentPowerBlocks.cutoff≤196609*ScaledOuterTrajectories.top B) :
    (frontier B).card^20≤ WholeParentPowerBlocks.constant*(196609*ScaledOuterTrajectories.top B)^19 :=
  (Nat.pow_le_pow_left (card_filter_le ..) 20).trans (ThirdTypedPurchase.count large)

#print axioms bottom_price
#print axioms discount
#print axioms pay
#print axioms criterion
end CollatzConjecture.SingleBottomPrice
