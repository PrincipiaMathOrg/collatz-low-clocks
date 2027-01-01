import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.PowerOddNormal

/-!
# Short exits after any number of primitive shifts

At most four shifts land on the smaller side of the price
comparison. At five shifts reverse the argument. The even outputs
are allowed because the odd normal form never enlarges this index.
-/
namespace CollatzConjecture.PowerOddExit
open PowerPairTransfer (Inv)
open PowerSixOrder (shift)
open PowerSixOrbit (middle head)
open PowerOddNormal (normal)
open PowerSixShort (turn)
open PowerBoundaryQuartet (halves)
set_option maxRecDepth 93000
set_option maxHeartbeats 168000000

variable {P : ℕ → Prop} {n x y k z : ℕ}

def Same (x y : ℕ) := ∀ P, PowerPairTransfer.Inv P → (P (6*x+1) ↔ P (6*y+1))

def Edge (x y : ℕ) := 0<y ∧ y<x ∧ Same x y

def down (x : ℕ) := normal (6*x+1)

theorem edge (e : Edge x y) :
    down y%2=1 ∧ down y<x ∧ Same x (down y) := by
  exact ⟨PowerOddNormal.odd (by omega),(PowerOddNormal.target e.1).trans_lt e.2.1,
    fun _ i => (e.2.2 _ i).trans (PowerOddNormal.same i (by omega))⟩

def jump (n : ℕ) := 9*n+5
def row (k n : ℕ) := 8^k*(16*n+10)-1

theorem first (n : ℕ) : Same (row 0 n) (jump n) := by
  intro P inv
  have a : head (middle (row 0 n))%4=1 := by
    rw [head,dite_eq_left (by unfold middle row;norm_num;omega),
      head,dite_eq_right (by unfold middle row;norm_num;omega)]
    unfold middle row
    norm_num
    omega
  have d:=PowerSixReturn.return_three inv (y:=jump n) (by unfold jump;omega)
  rw [show PowerSixReturn.back (jump n)=3*row 0 n by
    unfold PowerSixReturn.back jump row;norm_num;omega] at d
  exact (PowerSixOrbit.right inv (by unfold row;norm_num;omega) a).symm.trans d

theorem next (k n : ℕ) : Same (row (k+1) n) (row k (jump n)) := by
  intro P inv
  let r:=8^k*(8*n+5)
  have a : 0<r := by unfold r;positivity
  have h:=shift inv (r-1)
  have e : row (k+1) n=16*r-1 := by
    unfold row r
    rw [pow_succ]
    congr 1
    ring
  have g : row k (jump n)=18*r-1 := by
    unfold row r jump
    congr 1
    ring
  rwa [show 16*(r-1)+15=row (k+1) n by omega,
    show 18*(r-1)+17=row k (jump n) by omega] at h

theorem path (k n : ℕ) : Same (row k n) (jump^[k+1] n) := by
  induction k generalizing n with
  | zero => exact first n
  | succ k ih =>
    intro P inv
    rw [Function.iterate_succ_apply jump (k+1)]
    exact (next k n P inv).trans (ih (jump n) P inv)

theorem earlier (n : ℕ) (p : k≤4) : Edge (row k n) (jump^[k+1] n) := by
  refine ⟨?_,?_,path _ _⟩
  all_goals interval_cases k <;> norm_num [row,Function.iterate_succ_apply,jump] <;> omega

theorem later (n : ℕ) : Edge (jump^[6] n) (row 5 n) := by
  refine ⟨?_,?_,fun P inv => (path 5 n P inv).symm⟩
  all_goals norm_num [row,Function.iterate_succ_apply,jump]; omega

theorem three (n : ℕ) : Edge (8*n+3) (3*n+1) := by
  refine ⟨by omega,by omega,?_⟩
  intro P inv
  have a:=turn inv (x:=6*(8*n+3)+1) (y:=72*n+29) (by omega) (by omega)
  have b:=turn inv (x:=72*n+29) (y:=2*(2*(27*n+11))) (by omega) (by omega)
  have c:=turn inv (x:=6*(3*n+1)+1) (y:=27*n+11) (by omega) (by omega)
  exact a.trans (b.trans ((halves inv _).trans ((halves inv _).trans c.symm)))

theorem short (q : x%32=13) : Edge x (PowerSixExit.out x) :=
  ⟨by unfold PowerSixExit.out;omega,by unfold PowerSixExit.out;omega,
    fun _ inv => PowerSixExit.cross inv q⟩

theorem shifted (q : x%256=239) : Edge x (227+243*(x/256)) :=
  ⟨by omega,by omega,fun _ inv => PowerSixReturn.push_one inv q⟩

theorem seventeen (n : ℕ) : Edge (4371+4374*n) (4093+4096*n) := by
  refine ⟨by omega,by omega,?_⟩
  intro P inv
  have h:=shortcutIterate_minusSeventeenBlocks 1 (12+12*n) (by omega)
  rw [pow_one,pow_one,show 2048*(12+12*n)-17=6*(4093+4096*n)+1 by omega,
    show 2187*(12+12*n)-17=6*(4371+4374*n)+1 by omega] at h
  exact ((PowerWindowCenter.moved inv _ _).trans (iff_of_eq (congrArg P h))).symm

def exit (x : ℕ) :=
  if x%8=3 then 3*(x/8)+1
  else if x%32=13 then PowerSixExit.out x
  else if x%256=239 then 227+243*(x/256)
  else if x%16=9 then jump (x/16)
  else if x%128=79 then jump^[2] (x/128)
  else if x%1024=639 then jump^[3] (x/1024)
  else if x%8192=5119 then jump^[4] (x/8192)
  else if x%65536=40959 then jump^[5] (x/65536)
  else if x%1062882=863591 then row 5 (2*(x/1062882)+1)
  else if x%4374=4371 then 4093+4096*(x/4374)
  else x

def Clear (x : ℕ) :=
  x%8≠3 ∧ x%32≠13 ∧ x%256≠239 ∧ x%16≠9 ∧ x%128≠79 ∧ x%1024≠639 ∧
  x%8192≠5119 ∧ x%65536≠40959 ∧ x%1062882≠863591 ∧ x%4374≠4371

private theorem exit0 (h : x%8=3) : Edge x (3*(x/8)+1) := by
  have g:=three (x/8)
  rw [show 8*(x/8)+3=x by omega] at g
  exact g

private theorem exit1 (h : x%32=13) : Edge x (PowerSixExit.out x) := by
  exact (short h)

private theorem exit2 (h : x%256=239) : Edge x (227+243*(x/256)) := by
  exact (shifted h)

private theorem exit3 (h : x%16=9) : Edge x (jump^[1] (x/16)) := by
  have g:=earlier (x/16) (k:=0) (by decide)
  rw [show row 0 (x/16)=x by unfold row;norm_num;omega] at g
  exact g

private theorem exit4 (h : x%128=79) : Edge x (jump^[2] (x/128)) := by
  have g:=earlier (x/128) (k:=1) (by decide)
  rw [show row 1 (x/128)=x by unfold row;norm_num;omega] at g
  exact g

private theorem exit5 (h : x%1024=639) : Edge x (jump^[3] (x/1024)) := by
  have g:=earlier (x/1024) (k:=2) (by decide)
  rw [show row 2 (x/1024)=x by unfold row;norm_num;omega] at g
  exact g

private theorem exit6 (h : x%8192=5119) : Edge x (jump^[4] (x/8192)) := by
  have g:=earlier (x/8192) (k:=3) (by decide)
  rw [show row 3 (x/8192)=x by unfold row;norm_num;omega] at g
  exact g

private theorem exit7 (h : x%65536=40959) : Edge x (jump^[5] (x/65536)) := by
  have g:=earlier (x/65536) (k:=4) (by decide)
  rw [show row 4 (x/65536)=x by unfold row;norm_num;omega] at g
  exact g

private theorem exit8 (h : x%1062882=863591) : Edge x (row 5 (2*(x/1062882)+1)) := by
  have g:=later (2*(x/1062882)+1)
  rw [show jump^[6] (2*(x/1062882)+1)=x by norm_num [Function.iterate_succ_apply,jump];omega] at g
  exact g

private theorem exit9 (h : x%4374=4371) : Edge x (4093+4096*(x/4374)) := by
  have g:=seventeen (x/4374)
  rw [show 4371+4374*(x/4374)=x by omega] at g
  exact g

theorem exits (x : ℕ) : (Clear x ∧ exit x=x) ∨ Edge x (exit x) := by
  unfold exit
  split
  · right;exact exit0 (by assumption)
  split
  · right;exact exit1 (by assumption)
  split
  · right;exact exit2 (by assumption)
  split
  · right;exact exit3 (by assumption)
  split
  · right;exact exit4 (by assumption)
  split
  · right;exact exit5 (by assumption)
  split
  · right;exact exit6 (by assumption)
  split
  · right;exact exit7 (by assumption)
  split
  · right;exact exit8 (by assumption)
  split
  · right;exact exit9 (by assumption)
  exact .inl ⟨⟨by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption⟩,rfl⟩

def hop (x : ℕ) := if exit x=x then x else down (exit x)

theorem hop_spec (x : ℕ) :
    (Clear x ∧ hop x=x) ∨ (hop x%2=1 ∧ hop x<x ∧ Same x (hop x)) := by
  rcases exits x with ⟨c,e⟩|a
  · exact .inl ⟨c,by rw [hop,ite_eq_left e]⟩
  right
  rw [hop,ite_eq_right a.2.1.ne]
  exact edge a

#print axioms edge
#print axioms first
#print axioms next
#print axioms path
#print axioms earlier
#print axioms later
#print axioms three
#print axioms short
#print axioms shifted
#print axioms seventeen
#print axioms exits
#print axioms hop_spec
end CollatzConjecture.PowerOddExit
