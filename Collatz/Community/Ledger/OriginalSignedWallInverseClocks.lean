import Collatz.Community.Ledger.OriginalSignedWallInverseWords
import Collatz.Community.Ledger.TowerClockChart

/-! # Meeting clocks after an arbitrary sequence of original-pair descents

At source clock 52 both ordinary trajectories agree, up to interchanging
the arms, with the final trajectories at a single later clock. Each late
synchronous first meeting therefore has an exact clock at the last child.
Independent-clock delay also passes to the final child.
-/
namespace CollatzConjecture.OriginalSignedWallInverseClocks

open Function
open OriginalSinglePairReduction (upper)
open OriginalSignedWallInverseWords (Rule Route letter Paid)
open OriginalSignedWallIteration (ExactChain facing)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalTernaryReturnWords (clock Trace)
open TowerClockChart (FirstPair)
local notation "T" => shortcutStep

def PairEq (a b c d : ℕ) := (a=c ∧ b=d) ∨ (a=d ∧ b=c)

private theorem PairEq.map {a b c d : ℕ} (h : PairEq a b c d) (f : ℕ→ℕ) :
    PairEq (f a) (f b) (f c) (f d) := by
  rcases h with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨congrArg f l,congrArg f r⟩
  · exact .inr ⟨congrArg f l,congrArg f r⟩

private theorem PairEq.trans {a b c d x y : ℕ} (h : PairEq a b c d) (k : PairEq c d x y) :
    PairEq a b x y := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [PairEq]

def Replay (a D B W : ℕ) := PairEq (T^[a] B) (T^[a] (upper B)) (T^[a+D] W) (T^[a+D] (upper W))
def shift (k r : ℕ) (word : List Rule) := 38*(k+1)+30*(r+1)+clock (word.map letter)

private theorem prefix_replay {d k w B C Z Y r : ℕ} (start : ExactChain d k w B C Z) (middle : TerminalRun r Z Y) :
    Replay 52 (38*(k+1)+30*(r+1)) B Y := by
  obtain ⟨lo,hi⟩:=middle.endpoints start
  have lower:=congrArg (T^[48]) lo
  simp only [←iterate_add_apply] at lower
  rw [show 48+(4+38*(k+1)+30*(r+1))=52+(38*(k+1)+30*(r+1)) by omega] at lower
  rw [show 52+38*(k+1)+30*(r+1)=52+(38*(k+1)+30*(r+1)) by omega] at hi
  by_cases ev : (k+(r+1))%2=0
  · have odd : (k+1+(r+1))%2≠0 := by omega
    exact .inr ⟨by simpa only [facing,ite_eq_right odd] using lower,by simpa only [facing,ite_eq_left ev] using hi⟩
  · have even : (k+1+(r+1))%2=0 := by omega
    exact .inl ⟨by simpa only [facing,ite_eq_left even] using lower,by simpa only [facing,ite_eq_right ev] using hi⟩

private theorem of_trace {j Y W : ℕ} {b : Bool} (h : Trace j b Y W) :
    PairEq Y (upper Y) (T^[j] W) (T^[j] (upper W)) := by
  rcases h with ⟨lo,hi⟩
  cases b with
  | false => exact .inl ⟨lo.symm,hi.symm⟩
  | true => exact .inr ⟨hi.symm,lo.symm⟩

theorem replay {d k w B C Z Y W r : ℕ} {word : List Rule} (start : ExactChain d k w B C Z)
    (middle : TerminalRun r Z Y) (last : Route word Y W) : Replay 52 (shift k r word) B W := by
  let p:=38*(k+1)+30*(r+1)
  have head : Replay 52 p B Y := prefix_replay start middle
  have tail := (of_trace last.trace).map (T^[52+p])
  simp only [←iterate_add_apply] at tail
  simpa only [Replay,shift,p,Nat.add_assoc] using (PairEq.trans head tail)

theorem Replay.advance {a D B W j : ℕ} (h : Replay a D B W) (enough : a≤j) : Replay j D B W := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le enough
  have extended:=(PairEq.map h (T^[t]))
  simp only [←iterate_add_apply] at extended
  simpa only [Replay,show a+t=t+a by omega,show t+(a+D)=t+a+D by omega] using extended

/-- Any independent meeting of the last pair within N would give
one of the first pair within N+a, whatever the replay lag. -/
theorem Replay.apart {a D B W N : ℕ} (h : Replay a D B W) (late : Apart B (N+a)) : Apart W N := by
  intro i hi j hj hit
  have same : T^[i] (T^[a+D] W)=T^[j] (T^[a+D] (upper W)) := by
    have adv:=congrArg (T^[a+D]) hit
    simpa only [←iterate_add_apply,Nat.add_comm (a+D)] using adv
  rcases h with ⟨lo,up⟩|⟨lo,up⟩
  · exact late (i+a) (by omega) (j+a) (by omega) (by simpa only [iterate_add_apply,lo,up] using same)
  · exact late (j+a) (by omega) (i+a) (by omega) (by simpa only [iterate_add_apply,lo,up] using same.symm)

/-- A synchronous first meeting after the replay starts occurs at the
same value exactly D steps later on the final child. -/
theorem Replay.first {a D B W t z : ℕ} (h : Replay a D B W) (late : a<t)
    (f : FirstPair B (upper B) t z) : FirstPair W (upper W) (t+D) z := by
  have atEnd:=h.advance late.le
  have both : T^[t+D] W=z ∧ T^[t+D] (upper W)=z := by
    rcases atEnd with ⟨l,u⟩|⟨l,u⟩
    · exact ⟨l.symm.trans f.lower,u.symm.trans f.upper⟩
    · exact ⟨u.symm.trans f.upper,l.symm.trans f.lower⟩
  refine ⟨both.1,both.2,fun i early hit=>?_⟩
  let s:=t-1
  have divergent:=f.earlier s (by dsimp only [s];omega)
  have atPrev:=h.advance (show a ≤ s by dsimp only [s];omega)
  have cap : i ≤ s+D := by dsimp only [s];omega
  have joined : T^[s+D] W=T^[s+D] (upper W) := by
    rw [show s+D=(s+D-i)+i by omega,iterate_add_apply,iterate_add_apply,hit]
  rcases atPrev with ⟨l,u⟩|⟨l,u⟩
  · exact divergent (l.trans (joined.trans u.symm))
  · exact divergent (l.trans (joined.symm.trans u.symm))

/-- Arbitrarily delayed meetings at the final child coexist with a
freely prescribed word, final digits and final size. -/
theorem cofinal (head : Rule) (tail : List Rule) (d k r p c N L : ℕ)
    (deep : 244≤d) (digits : 2≤p) (admitted : c%9=1) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y W, L<B ∧ ExactChain d k w B C Z ∧ Apart B (N+52) ∧
      TerminalRun r Z Y ∧ L<W ∧ W ≡ c [MOD 3^p] ∧ Route (head::tail) Y W ∧
      Paid (head::tail) Y W ∧ Apart W N := by
  obtain ⟨w,big,odd,B,C,Z,Y,W,grow,h,apart,middle,size,res,last,pay,_⟩:=
    OriginalSignedWallInverseWords.cofinal head tail d k r p c (N+52) L deep digits admitted
  exact ⟨w,big,odd,B,C,Z,Y,W,grow,h,apart,middle,size,res,last,pay,(replay h middle last).apart apart⟩

#print axioms replay
#print axioms Replay.first
#print axioms cofinal
end CollatzConjecture.OriginalSignedWallInverseClocks
