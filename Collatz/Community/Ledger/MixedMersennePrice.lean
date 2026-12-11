import Collatz.Community.Ledger.MixedMersenneDonor
import Collatz.Community.Ledger.ScaledOuterWallet
namespace CollatzConjecture.MixedMersennePrice
open Function MixedNamedEvenHelper MixedMersenneDonor TriplingNineStackedThree EvenCoverActualParent
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

theorem price (s : ℕ) : W (D (9*s))=81000*D (9*s) := by
  let x:=D (9*s)
  have ph : x%1152=667 := (shape s).1
  have row : x%144=91 := by omega
  have oddrow : x%288≠244 ∧ x%288≠82 := by omega
  have bot : Bottom x := Or.inr (Or.inl row)
  have low : ¬2^23 ∣ 3*x-1 := by
    rintro ⟨m,e⟩;norm_num at e;omega
  have ext : ThreeExtendedSkipRank.W x=81*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨_,bad⟩|⟨bad,_⟩)
      · exact off bot
      · omega
      · exact low bad
      · omega),ite_eq_right (by rintro ⟨bad,_,_⟩;omega)]
    unfold residueRank residueMultiplier
    rw [ite_eq_right oddrow.1,ite_eq_left row,ite_eq_right (by omega : x/144%8≠5),ThreeOriginalPrices.rank_bottom x bot]
  change W x=81000*x
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩;omega),ite_eq_left (Or.inl ⟨row,low⟩),ext];ring

theorem affordable (s : ℕ) : W (D (9*s))<W (B (9*s)) := by
  have phase:=MixedMersenneDonor.phase s
  have f:=Nat.mod_add_div ((2:ℕ)^(a (9*s))) 10368
  rw [phase] at f
  have row : Bottom (B (9*s)) := Or.inl (by unfold B;rw [←f];omega)
  have floor:=ScaledOuterWallet.floor row
  have form:=(shape s).2
  have pos:=(shape s).1
  rw [price];apply Nat.lt_of_lt_of_le _ floor
  unfold B;omega

/-- The remaining height-four comparison on this one ninth of the named
exponents reduces at its own original caller to a gap of 21 Mersenne exponents. -/
theorem source {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (s : ℕ)
    (below : TriplingAgreementBelowWith W P (B (9*s))) :
    (P (c (9*s)) ↔ P (9*c (9*s)-1)) ↔
    (P (2^(a (9*s)-3)-1) ↔ P (2^(a (9*s)-24)-1)) := by
  have ph:=(shape s).1
  exact comparison inv s (below _ (by omega) (by omega) (affordable s))

#print axioms price
#print axioms source
end CollatzConjecture.MixedMersennePrice
