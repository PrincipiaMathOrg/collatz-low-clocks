import Collatz.Ledger.PowerTradedSupply

/-!
# Rechecking the reductions with the new reserve
-/
namespace CollatzConjecture.PowerTradedReplay
open PowerTradedPrice (cap capL capT capR Wide high)
open PowerTradedRank (rank table member Tab discharge)
open PowerBridgeChain (room)
open PowerTradedSupply (fit)
open PowerCofactorJoins (left right turn)
open PowerCofactorRank (line X Y Poles)
open PowerSignedLifts (Entry)
open PowerDoorTree (Children Cut)
open PowerDoorDrop (doorL doorT doorR Ladder)
open PowerDoorOrder (Isolated)
open PowerClockBudget (Join)
open PowerTernaryBudget (Hit)
open PowerNormalizedDoors (Kind pair)
open PowerLeftFocus (Prior)
open PowerLeftWalk (edge)
open Row314CriticalTransfer (Inv Active)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {d x y z u t N : ℕ}

theorem earlier (c : Children d x y z) : cap x<cap d ∧ cap y<cap d ∧ cap z<cap d := by
  cases c with
  | t u p =>
    rw [capL (by omega),capT (by omega),capT (by omega),capL (by omega)]
    unfold left turn
    omega
  | r u p =>
    refine ⟨PowerTradedPrice.trade p,?_,?_⟩
    · rw [capT (by omega)]
      apply lt_of_lt_of_le _ (PowerTradedPrice.range _).1
      rw [PowerRightReserve.capR (by omega)]
      unfold turn right
      omega
    rw [capL (by omega)]
    apply lt_of_lt_of_le _ (PowerTradedPrice.base _)
    unfold left right
    omega

theorem tree (a : Active rank d) : ¬Cut d := by
  rintro ⟨x,y,z,h⟩
  have aa:=a
  obtain ⟨_,P,i,l,n⟩:=aa
  have b:=table a l
  obtain ⟨_,c,e,f⟩:=h.doors
  obtain ⟨r,s,t⟩:=earlier h
  exact n (h.pay i (b x c r) (b y e s) (b z f t))

theorem residual (a : Active rank (line t)) :
    ¬Poles t ∧ Isolated t ∧ ¬Join t ∧ ¬Hit 3592 t := by
  have door:=member a
  have aa:=a
  obtain ⟨_,P,i,l,n⟩:=aa
  have s:=table a l
  have b : ¬ (P (X t) ↔ P (Y t)) := fun g => n ((PowerFiveHundredTwelfthRank.normalize i t).mpr g)
  have j : ¬Join t := by
    intro h
    unfold Join at h
    rw [PowerClockBudget.on_door door] at h
    obtain ⟨w,p,⟨_,c,f⟩,⟨_,e,g⟩⟩:=h
    exact b ((meet_labels i c).trans
      ((fit i s p f).trans ((fit i s p g).symm.trans (meet_labels i e).symm)))
  refine ⟨fun p => (PowerCofactorRank.poles p).1.2 door,?_,j,fun h => j (PowerDoorFocus.ternary h)⟩
  intro r H f g hit
  by_contra no
  have big:=PowerSignedBudget.large door f hit no
  obtain ⟨v,e⟩:=hit
  have p : 0<v := by
    by_contra! z
    rw [show v=0 by omega,mul_zero] at e
    unfold X at e
    omega
  obtain ⟨c,d⟩:=PowerSignedBudget.both f g p e big
  exact b ((fit i s p c).trans (fit i s p d).symm)

theorem prior (e : d=left u ∨ d=turn u ∨ d=right u) (p : 0<u) (l : Tab P d) : Prior P 0 u := by
  intro v y z
  rw [edge,pow_zero,one_mul]
  apply l _ (doorL y)
  rw [capL y]
  rcases e with rfl|rfl|rfl
  · rw [capL p];unfold left;omega
  · rw [capT p];unfold left turn;omega
  apply lt_of_lt_of_le _ (PowerTradedPrice.base _)
  unfold left right
  omega

theorem unused (a : Active rank d) : ¬PowerPositiveContact.Test d := by
  rintro ⟨D,u,rfl,p,h⟩
  have aa:=a
  obtain ⟨_,P,i,l,n⟩:=aa
  exact n ((pair D i p).mpr (PowerPositiveContact.agree i (prior (D.door _) p (table a l)) h))

theorem full {D : Kind} (p : 0<u) (s : Tab P (D.buyer u)) : Ladder P (room D u) := by
  constructor
  · intro v a b
    apply s _ (doorL a)
    rw [capL a]
    cases D <;> simp only [Kind.buyer,room] at *
    · rw [capL p];unfold left;omega
    · rw [capT p];unfold left turn;omega
    apply lt_of_lt_of_le _ (PowerTradedPrice.range _).1
    rw [PowerRightReserve.capR p]
    unfold left right
    omega
  intro v a b
  apply s _ (doorT a)
  rw [capT a]
  cases D <;> simp only [Kind.buyer,room] at *
  · rw [capL p];unfold left turn;omega
  · rw [capT p];unfold turn;omega
  apply lt_of_lt_of_le _ (PowerTradedPrice.range _).1
  rw [PowerRightReserve.capR p]
  unfold turn right
  omega

theorem covered (h : PowerBridgeChain.Test d) (i : Inv P) (l : Below rank P d) : Q P d := by
  obtain ⟨D,u,rfl,p,c⟩:=h
  have m : PowerCofactorPaths.Door (D.buyer u) := by
    cases D
    · exact doorL p
    · exact doorT p
    exact doorR p
  exact discharge m (fun _ j s => (pair D j p).mpr (c.agree j (full p s))) i l

theorem excluded (a : Active rank d) : ¬PowerBridgeChain.Test d := by
  obtain ⟨_,P,i,l,n⟩:=a
  exact fun h => n (covered h i l)

theorem wide (p : 0<u) (w : Wide u) (s : Tab P (right u)) : Ladder P (2^28*u) := by
  constructor
  · intro v q b
    apply s _ (doorL q)
    rw [capL q,capR p,high w]
    unfold left right
    omega
  intro v q b
  apply s _ (doorT q)
  rw [capT q,capR p,high w]
  unfold turn right
  omega

#print axioms tree
#print axioms residual
#print axioms prior
#print axioms unused
#print axioms full
#print axioms covered
#print axioms excluded
#print axioms wide
end
end CollatzConjecture.PowerTradedReplay
