import Collatz.Community.Ledger.MixedMersennePrice
import Collatz.Community.Ledger.MersenneFiveWords
import Collatz.Community.Ledger.TriplingProfile214MersennePurchase
namespace CollatzConjecture.MersenneAdjacentPrice
open Function MixedNamedEvenHelper MersenneFiveWords TriplingNineStackedThree EvenCoverActualParent
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem exact_fee {x : ℕ} (hx : normal x) : W x=81000*x := by
  have bot : Bottom x := by
    rcases hx with h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
  have rk:=ThreeOriginalPrices.rank_bottom x bot
  have mult : residueMultiplier x=81 := by
    unfold residueMultiplier weight224
    rcases hx with ⟨row,_,phase⟩|⟨row,_,phase⟩
    · rw [ite_eq_left row,ite_eq_right phase]
    · rw [ite_eq_right (by omega : x%288≠244),ite_eq_left row,ite_eq_right phase]
  have ext : ThreeExtendedSkipRank.W x=81*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rcases hx with ⟨row,low,_⟩|⟨row,low,_⟩ <;>
        rintro (off|⟨bad,hi,_⟩|⟨bad,hi⟩|⟨bad,hi⟩) <;> first | exact off bot | exact low hi | omega),
      ite_eq_right (by rcases hx with h|h <;> rintro ⟨bad,_,_⟩ <;> have :=h.1 <;> omega)]
    unfold residueRank;rw [mult,rk]
  have ns : ¬(x%288=244 ∧ 2^39 ∣ 56+72*(x/288)) := by
    rintro ⟨row,d⟩
    rcases hx with h|h
    · exact h.2.1 ((by decide : (2:ℕ)^19∣2^39).trans d)
    · have :=h.1;omega
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right ns];split <;> rw [ext] <;> ring

private theorem prior {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s k : ℕ)
    (eqn : 2^(a (9*s))=base k) (below : TriplingAgreementBelowWith W P (B (9*s))) :
    P (2^(a (9*s)-4)-1) ↔ P (2^(a (9*s)-24)-1) := by
  let t:=9*s
  have shapeB : B t=base k-12 := by unfold B;rw [eqn]
  have outer:=exact_fee (source_fee_row k)
  have chain:=MersenneFiveWords.chain inv k (by
    intro f hf
    obtain ⟨row,pos,unit,sm⟩:=tariff k f hf
    apply below _ pos unit
    rw [shapeB,outer,exact_fee row];omega)
  have scale (j : ℕ) (hj : j≤a t) : base k/2^j=2^(a t-j) := by
    have f : base k=2^(a t-j)*2^j := by rw [←pow_add,Nat.sub_add_cancel hj,eqn]
    rw [f,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  change P (base k/2^5-1) ↔ P (base k/2^24-1) at chain
  rw [scale 5 (by unfold t a;omega),scale 24 (by unfold t a;omega)] at chain
  have odd : (a t-5)%2=1 := by unfold t a;omega
  have adj:=TriplingProfile214MersennePurchase.odd_mersenne_successor
    (TriplingProfile214LowFive.ordinary_of_hp inv) (a t-5) odd
  rw [show a t-5+1=a t-4 by unfold a t;omega] at adj
  exact adj.symm.trans chain

theorem source {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*s))) :
    (P (c (9*s)) ↔ P (9*c (9*s)-1)) ↔
    (P (2^(a (9*s)-4)-1) ↔ P (2^(a (9*s)-3)-1)) := by
  obtain ⟨k,e⟩:=coordinate s
  have left:=MixedMersennePrice.source inv s below
  have right:=prior inv s k e below
  exact ⟨fun old=>right.trans (left.mp old).symm,fun edge=>left.mpr (edge.symm.trans right)⟩

#print axioms exact_fee
#print axioms source
end CollatzConjecture.MersenneAdjacentPrice
