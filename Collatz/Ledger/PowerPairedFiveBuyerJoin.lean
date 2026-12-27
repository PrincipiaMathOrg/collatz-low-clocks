import Collatz.Ledger.PowerPairedFiveBuyer

/-!
# A two-case test at the original reversed buyer

At q=8^j u the comparison uses the actual q, even if its odd
cofactor u is much larger than the first signed cofactor.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)
open PowerSixShort (turn)
open PowerPairedSlide (half)

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z n e X M : ℕ}


structure BuyerJoin (s : Data) (X : ℕ) : Prop where
  shape : X%4=3 ∨ X%16=9
  small : (9*X)%16≠15
  upper : (9*X)%64≠39
  lost : ∃ w, OddJoin s X w
  echo : X%16=9 → ¬s.P (2*(9*X)-5)

theorem OddPanel.buyer (g : OddPanel s.P X)
    (a : s.P (3*X-7)) (c : s.P (9*X-10))
    (b : s.P (9*X-1)) (u : s.P (27*X-1)) : BuyerJoin s X := by
  have y:=g.shape inv b u
  have l:=g.size
  have r : FiveNeighbours s.P (9*X) :=
    ⟨⟨_,rfl⟩,by omega,by rw [show 9*X/9=X by omega];exact g.base,c,g.seven,g.bad⟩
  refine ⟨by omega,(r.residue inv).1,?_,g.join b u,?_⟩
  · intro e
    obtain ⟨i,p|p⟩:=signedFive_oneOddResidual_upperAtLeastTwo_checkpoints e (by omega)
    · exact g.bad (PowerPairedEcho.transport inv p b)
    rw [show 9*X/3=3*X by omega] at p
    exact g.bad (PowerPairedEcho.transport inv p a)
  intro e
  rcases y with h|h
  · omega
  exact h.2

theorem buyer_by_labels (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (c : BuyerCosts s.m q) (o : u%2=1)
    (b : s.P (3^(42+2*j)*u-1)) (z : s.P (3^(43+2*j)*u-1)) :
    BuyerJoin s (buyerX j u) := by
  obtain ⟨g,a,r⟩:=buyer_panel d f e c o
  apply g.buyer a r
  · rw [buyerX_pow,show 9*(3^(40+2*j)*u)=3^(42+2*j)*u by rw [pow_add,pow_add 3 42];ring]
    exact b
  rw [buyerX_pow,show 27*(3^(40+2*j)*u)=3^(43+2*j)*u by rw [pow_add,pow_add 3 43];ring]
  exact z

theorem buyer_by_size (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (c : BuyerCosts s.m q) (o : u%2=1) (l : 2^(43+2*j)*u≤ s.m) :
    BuyerJoin s (buyerX j u) := by
  apply buyer_by_labels d f e c o
  · apply d.minus (by omega) (by omega)
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))) l
  exact d.minus (by omega) (by omega) l

theorem buyer_by_price (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (c : BuyerCosts s.m q) (o : u%2=1)
    (m : FirstColumn s t k) (h : u < toll t ∨ (u=toll t ∧ 43+2*j≤ k)) :
    BuyerJoin s (buyerX j u) :=
  buyer_by_labels d f e c o (m.line d (by omega) (by omega) (by omega))
    (m.line d (by omega) h (by omega))

theorem buyer_costs_of_size (p : 6*2^60*q≤ x) : BuyerCosts x q :=
  ⟨.inl p,.inl (by omega)⟩

theorem buyer_costs_of_height (p : 2≤ j) (e : q=8^j*u) : BuyerCosts x q := by
  have a : 8^2∣q := by rw [e]; exact dvd_mul_of_dvd_left (pow_dvd_pow 8 p) u
  exact ⟨.inr (dvd_trans (by decide) a),.inr (dvd_trans (by decide) a)⟩

theorem buyer_large_price (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (o : u%2=1) (p : 6*2^60*q≤ s.m) : BuyerJoin s (buyerX j u) := by
  apply buyer_by_size d f e (buyer_costs_of_size p) o
  have a : 2^(43+2*j)*u≤ 2^43*q := by
    rw [e,←mul_assoc,show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  omega

theorem buyer_all_heights (d : U s) (f : Reverse s q) (e : q=8^j*u)
    (o : u%2=1) (p : 3≤ j) : BuyerJoin s (buyerX j u) := by
  apply buyer_by_size d f e (buyer_costs_of_height (by omega) e) o
  apply le_trans _ f.price.small
  rw [e,←mul_assoc,show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms OddPanel.buyer
#print axioms buyer_by_labels
#print axioms buyer_by_size
#print axioms buyer_by_price
#print axioms buyer_costs_of_size
#print axioms buyer_costs_of_height
#print axioms buyer_large_price
#print axioms buyer_all_heights
end CollatzConjecture.PowerPairedPropagation
