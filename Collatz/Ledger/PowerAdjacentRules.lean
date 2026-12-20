import Collatz.Ledger.PowerAdjacentLowUp
import Collatz.Ledger.PowerAdjacentLowDown
import Collatz.Ledger.PowerAdjacentMiddleUp
import Collatz.Ledger.PowerAdjacentMiddleDown
import Collatz.Ledger.PowerAdjacentTopUp
import Collatz.Ledger.PowerAdjacentTopDown

/-!
# Six independent directed tests at consecutive integers

The sets partition A=7 mod 9 according to the number of factors
of three in u=(4A-1)/9. Two ordinary steps identify the endpoints
with u and 3u. On any one set either direction is sufficient.
-/
namespace CollatzConjecture.PowerAdjacentRules
open PowerAdjacentWalk
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxHeartbeats 4900000
set_option maxRecDepth 65000

abbrev Slot := Zone × Bool
def rule : Slot → Scheme
  | (.low,true) => lowUp
  | (.low,false) => lowDown
  | (.middle,true) => middleUp
  | (.middle,false) => middleDown
  | (.top,true) => topUp
  | (.top,false) => topDown

def src (r : Slot) (v : ℕ) := if r.2 then v+1 else v
def dst (r : Slot) (v : ℕ) := if r.2 then v else v+1
def core (v : ℕ) := (4*v-1)/9

def Prior (P : ℕ → Prop) (r : Slot) (v : ℕ) :=
  ∀ w, w<v → In r.1 w → P (src r w) → P (dst r w)

def Gap (P : ℕ → Prop) (r : Slot) (v : ℕ) :=
  In r.1 v ∧ P (src r v) ∧ ¬P (dst r v)

structure Rows (s : Scheme) : Prop where
  a : Solves s 24 7
  b : Solves s 24 15
  c : Solves s 96 27
  d : Solves s 96 91

theorem covers : ∀ r, Rows (rule r)
  | (.low,true) => ⟨LowUp7.solved,
      LowUp15.solved,
      LowUp27.solved,
      LowUp91.solved⟩
  | (.low,false) => ⟨LowDown7.solved,
      LowDown15.solved,
      LowDown27.solved,
      LowDown91.solved⟩
  | (.middle,true) => ⟨MiddleUp7.solved,
      MiddleUp15.solved,
      MiddleUp27.solved,
      MiddleUp91.solved⟩
  | (.middle,false) => ⟨MiddleDown7.solved,
      MiddleDown15.solved,
      MiddleDown27.solved,
      MiddleDown91.solved⟩
  | (.top,true) => ⟨TopUp7.solved,
      TopUp15.solved,
      TopUp27.solved,
      TopUp91.solved⟩
  | (.top,false) => ⟨TopDown7.solved,
      TopDown15.solved,
      TopDown27.solved,
      TopDown91.solved⟩

variable {P : ℕ → Prop} {m v w n : ℕ} {z : Zone} {r s : Slot}

theorem info (r : Slot) : (rule r).zone=r.1 ∧ (rule r).up=r.2 ∧ (rule r).down=(!r.2) := by
  rcases r with ⟨_|_|_,_|_⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem eliminate (r : Slot) (i : Inv P) (h : First P m) (l : License (rule r) P m) : False := by
  have f:=PowerTriplingBand.at_first i h
  have t:=f.trit
  have e:=f.bits
  have a : m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by omega
  rcases a with a|a|a|a
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact (covers r).a P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact (covers r).b P i j h l
  · obtain ⟨j,rfl⟩:∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact (covers r).c P i j h l
  obtain ⟨j,rfl⟩:∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact (covers r).d P i j h l

theorem witness (r : Slot) (i : Inv P) (h : First P m) :
    ∃ v, 4*v ≤ (rule r).cap*m+1 ∧ Gap P r v := by
  by_contra no
  apply eliminate r i h
  intro v ok p
  rw [(info r).1] at ok
  have q : P (src r v) → P (dst r v) :=
    fun t => Classical.byContradiction fun g => no ⟨v,p,ok,t,g⟩
  unfold Law
  rw [(info r).2.1,(info r).2.2]
  unfold src dst at q
  cases e : r.2 <;> simp [e] at q ⊢ <;> exact q

theorem complete (i : Inv P) (o : P 1) (r : Slot)
    (f : ∀ v, In r.1 v → P (src r v) → P (dst r v)) (n : ℕ) (p : 0<n) : P n := by
  by_contra g
  obtain ⟨m,_,h⟩:=PowerSixBand.first o p g
  obtain ⟨v,_,a,b,c⟩:=witness r i h
  exact c (f _ a b)

theorem cost (i : Inv P) (h : First P m) (l : Prior P r v) :
    4*v ≤ (rule r).cap*m+1 := by
  obtain ⟨t,a,b,c,d⟩:=witness r i h
  exact le_of_not_gt (fun f => d (l t (by omega) b c))

theorem nine (h : In z v) : v%9=7 := by
  cases z <;> simp only [In,ok,modulus] at h <;> omega

theorem unique (a : In z v) (b : In r.1 v) : z=r.1 := by
  cases z <;> cases e : r.1 <;> rw [e] at b <;>
    simp only [In,ok,modulus] at a b <;> omega

theorem zone (h : v%9=7) : ∃ z, In z v := by
  by_cases a : In .low v
  · exact ⟨_,a⟩
  by_cases b : In .middle v
  · exact ⟨_,b⟩
  exact ⟨.top,by simp only [In,ok,modulus] at *;omega⟩

theorem split_core (h : In z v) : core v%4=3 ∧ 4*v=9*core v+1 := by
  have g:=nine h
  unfold core
  omega

theorem adjacent (i : Inv P) (a : v%9=7) :
    (P (v+1) ↔ P (core v)) ∧ (P v ↔ P (3*core v)) := by
  have b : core v%4=3 ∧ 4*v=9*core v+1 := by unfold core; omega
  have t:=turn i (x:=core v) (y:=(3*core v+1)/2) (by omega) (by omega)
  have u:=turn i (x:=(3*core v+1)/2) (y:=v+1) (by omega) (by omega)
  have y:=turn i (x:=3*core v) (y:=2*v) (by omega) (by omega)
  exact ⟨(t.trans u).symm,(y.trans (halves i v)).symm⟩

theorem gap_iff (i : Inv P) (a : In r.1 v) : Gap P r v ↔
    if r.2 then P (core v) ∧ ¬P (3*core v) else P (3*core v) ∧ ¬P (core v) := by
  obtain ⟨f,g⟩:=adjacent i (nine a)
  unfold Gap src dst
  cases e : r.2 <;> simp [a,f,g]

theorem separated (g : Gap P r v) (h : Gap P s v) : r=s := by
  have p:=unique g.1 h.1
  apply Prod.ext p
  by_contra u
  unfold Gap src dst at g h
  cases e : r.2 <;> cases f : s.2 <;> simp [e,f] at u g h
  · exact g.2.2 h.2.1
  exact g.2.2 h.2.1

theorem least (i : Inv P) (h : First P m) :
    ∃ z v, core v=m ∧ Gap P (z,false) v ∧ Prior P (z,false) v := by
  let a:=(9*m+1)/4
  have y:=PowerTriplingBand.at_first i h
  have w:=y.bits
  have b : a%9=7 := by unfold a;omega
  obtain ⟨z,p⟩:=zone b
  have c : core a=m := by unfold core a;omega
  refine ⟨z,a,c,(gap_iff i (r:=(z,false)) p).mpr ?_,?_⟩
  · simpa only [Bool.false_eq_true,ite_false,c] using And.intro y.paid h.missing
  intro v l g t
  have f:=split_core g
  have e:=split_core p
  have d : P (core v):=h.earlier _ (by omega) (by omega)
  exact (adjacent i (nine g)).1.mpr d

theorem unique_gap (g : Gap P r v) (l : Prior P r v)
    (h : Gap P r w) (u : Prior P r w) : v=w := by
  rcases lt_trichotomy v w with e|e|e
  · exact (g.2.2 (u v e g.1 g.2.1)).elim
  · exact e
  exact (h.2.2 (l w e h.1 h.2.1)).elim

#print axioms covers
#print axioms info
#print axioms eliminate
#print axioms witness
#print axioms complete
#print axioms cost
#print axioms nine
#print axioms unique
#print axioms zone
#print axioms split_core
#print axioms adjacent
#print axioms gap_iff
#print axioms separated
#print axioms least
#print axioms unique_gap
end CollatzConjecture.PowerAdjacentRules
