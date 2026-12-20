import Collatz.Ledger.PowerAdjacentAnchor

/-!
# Prices on the residue 3 mod 4 in each of the two directions

At the top pair the adjacent comparison is the odd trit comparison
at a prescribed residue. Both candidates are numerically smaller
than the physical caller. Their rank tests remain indispensable.
-/
namespace CollatzConjecture.PowerAdjacentRoom
open PowerAdjacentWalk (In Zone ok modulus)
open PowerAdjacentRules (Slot src dst core Gap rule split_core gap_iff)
open PowerTwinPrice (Closed Size Legs)
open PowerTritFirst (Choice)
open PowerSixBand (First)
open PowerCofactorPaths (Door)
open PowerTradedRank (rank)
open PowerLeftWalk (price)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

def idx (t : Slot → ℕ) (u : Bool) := core (t (.top,u))/9

structure Ticket (d b m q : ℕ) : Prop where
  residue : q%4=3
  bound : 81*q ≤ 65536*m
  size : Size d q
  trit : rank d ≤ price 0 (9*q) (27*q)
  choice : ∃ c, Choice q c ∧ c < d ∧ rank d ≤ rank c ∧
    PowerDoorOrder.rank b ≤ PowerDoorOrder.rank c ∧ rank d ≤ price 0 c (9*c-1)

variable {d b a y x z m n q v : ℕ} {P : ℕ → Prop} {t : Slot → ℕ} {u : Bool}

theorem top (v : ℕ) (e : In .top v) : (core v/9)%4=3 ∧ 81*(core v/9)+1=4*v ∧
    core v=9*(core v/9) := by
  simp only [In,ok,modulus] at e
  unfold core
  omega

theorem entry (e : q%4=3) :
    ∃ v, In .top v ∧ 4*v=81*q+1 ∧ core v=9*q := by
  exact ⟨(81*q+1)/4,by simp only [In,ok,modulus];omega,by omega,by unfold core;omega⟩

theorem top_price (f : Positions t m) (u : Bool) :
    (idx t u)%4=3 ∧ 81*(idx t u)+1=4*t (.top,u) ∧ core (t (.top,u))=9*(idx t u) ∧
      81*(idx t u) ≤ 65536*m := by
  obtain ⟨a,c,h⟩:=top _ (f.valid (.top,u))
  have w:=f.cap (.top,u)
  have e : (rule (.top,u)).cap=65536 := by cases u <;> rfl
  rw [e] at w
  exact ⟨a,c,h,by unfold idx;omega⟩

theorem top_iff (p : Strict d b x z t P) (h : In .top v) (e : core v=9*q) :
    Gap P (.top,u) v ↔
      if u then P (9*q) ∧ ¬P (27*q) else P (27*q) ∧ ¬P (9*q) := by
  rw [gap_iff p.1.inv h,e,show 3*(9*q)=27*q by omega]

theorem ticket (g : Door d) (p : Base d b x z P) (h : First P m) (n : ¬Q P d)
    (e : q%4=3) (w : 81*q ≤ 65536*m) (l : ¬(P (9*q) ↔ P (27*q))) : Ticket d b m q := by
  have high:=h.high
  have o : q%2=1 := by omega
  have s:=PowerTritDoors.small (x:=q/4+1) g p.inv h (by omega) n
  have sz : Size d q := by
    refine ⟨by have := s.all;omega,?_,?_⟩
    · intro j r k
      have := s.left j r k
      omega
    intro j r k
    have := s.turn j r k
    omega
  have c : ∃ c, Choice q c ∧ ¬Q P c := by
    by_cases b₀ : P (9*q)
    · obtain ⟨c,i,y₀⟩:=PowerTritFirst.choose p.inv (x:=q)
        ⟨o,b₀,fun k => l (iff_of_true b₀ k)⟩
      exact ⟨c,i,fun k => y₀.2 (k.mp y₀.1)⟩
    have u₀ : P (27*q) := Classical.byContradiction fun k => l (iff_of_false b₀ k)
    obtain ⟨c,i,y₀⟩:=PowerReverseFirst.choose p.inv (x:=q) ⟨o,u₀,b₀⟩
    exact ⟨c,i,fun k => y₀.1 (k.mpr y₀.2)⟩
  obtain ⟨c,i,f⟩:=c
  have r:=PowerTriplingWindow.price p.left p.right f i.valid
  have j:=i.valid.1
  exact ⟨e,w,sz,le_of_not_gt (fun k => l (PowerTradedRank.compare p.inv p.left
    (by omega : 0<9*q) (by omega : 0<27*q) k)),c,i,
    by have := sz.all;have := i.indices;omega,r.1,r.2,
    le_of_not_gt (fun k => f (PowerTradedRank.compare p.inv p.left j (by omega) k))⟩

theorem Six.top_gap (s : Six d b a y x z t) (h : Positions t m)
    (p : Strict d b x z t P) (e : P a) (n : ¬P y) (u : Bool) :
    if u then P (9*idx t u) ∧ ¬P (27*idx t u) else P (27*idx t u) ∧ ¬P (9*idx t u) :=
  (top_iff p (h.valid (.top,u)) (top_price h u).2.2.1).mp (s.gap p e n (.top,u))

theorem Six.tickets (s : Six d b a y x z t) (g : Door d) (f : Positions t m)
    (p : Strict d b x z t P) (e : P a) (n : ¬P y) (w : First P m) (k : ¬Q P d) (u : Bool) :
    Ticket d b m (idx t u) := by
  obtain ⟨a₀,_,_,c⟩:=top_price f u
  apply ticket g p.1 w k a₀ c
  have z₀:=s.top_gap f p e n u
  intro l
  cases u
  · exact z₀.2 (l.mpr z₀.1)
  exact z₀.2 (l.mp z₀.1)

theorem earliest (p : Strict d b x z t P) (h : Positions t m) (e : q%4=3)
    (w : if u then P (9*q) ∧ ¬P (27*q) else P (27*q) ∧ ¬P (9*q)) : idx t u ≤ q := by
  obtain ⟨v,i,f,r⟩:=entry e
  have l:=(top_iff p i r (u:=u)).mpr w
  have a₀:=(top_price h u).2.1
  exact le_of_not_gt (fun b => l.2.2 (prior p (.top,u) v (by omega) i l.2.1))

#print axioms top
#print axioms entry
#print axioms top_price
#print axioms top_iff
#print axioms ticket
#print axioms Six.top_gap
#print axioms Six.tickets
#print axioms earliest
end CollatzConjecture.PowerAdjacentRoom
