import Collatz.Ledger.PowerGapClocks

/-!
# A path through an unbounded gap

The two long runs, the intermediate word and the single high gap
can be chosen independently at each occurrence.
-/

namespace CollatzConjecture.PowerGapThirteen
open PowerGapClocks (Frame Path Edge Walk)
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000

def A : Frame := ⟨10,4⟩
def B : Frame := ⟨48,5⟩
def H : Frame := ⟨16,2⟩
def O : Frame := ⟨13,0⟩
def D : Frame := ⟨8,3⟩

def Turn (w : List ℕ) := w=[2,5] ∨ w=[2,4,2] ∨ w=[2,4,3]
def Out (r : ℕ) (w : List ℕ) (h : ℕ) := List.replicate r 1 ++ w ++ [h]
def In (s : ℕ) := List.replicate s 2

variable {r s h : ℕ} {w t : List ℕ}

theorem ones (l : 4 ≤ r) : Path 13 A (List.replicate r 1) B := by
  have p : Path 13 A [1,1,1,1] B :=
    .cons (b:=⟨10,5⟩) (by decide)
      (.cons (b:=⟨18,5⟩) (by decide)
      (.cons (b:=⟨30,5⟩) (by decide) (.cons (by decide) (.nil _))))
  obtain ⟨n,g⟩:=Nat.exists_eq_add_of_le l
  rw [g,add_comm,List.replicate_add]
  exact (Path.loop (C:=13) (a:=A) (e:=1) (by decide) n).append p

theorem mid (l : Turn w) : Path 13 B w H := by
  rcases l with rfl|rfl|rfl
  · exact .cons (b:=⟨44,4⟩) (by decide) (.cons (by decide) (.nil _))
  · exact .cons (b:=⟨44,5⟩) (by decide)
      (.cons (b:=⟨20,2⟩) (by decide) (.cons (by decide) (.nil _)))
  exact .cons (b:=⟨44,5⟩) (by decide)
    (.cons (b:=⟨20,4⟩) (by decide) (.cons (by decide) (.nil _)))

theorem any_high (l : 3 ≤ h) : Path 13 H [h] O := by
  refine .cons (b:=O) ?_ (.nil _)
  simp only [Edge,H,O]
  constructor
  · omega
  ring

theorem out (l : 4 ≤ r) (u : Turn w) (p : 3 ≤ h) : Path 13 A (Out r w h) O :=
  ((ones l).append (mid u)).append (any_high p)

theorem twos (l : s=1 ∨ 3 ≤ s) : Path 13 O (In s) A := by
  rcases l with rfl|l
  · exact .cons (by decide) (.nil _)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le l
  have a : Path 13 O [2,2] D :=
    .cons (b:=⟨10,1⟩) (by decide) (.cons (by decide) (.nil _))
  have b : Path 13 D [2,2] A :=
    .cons (b:=⟨8,4⟩) (by decide) (.cons (by decide) (.nil _))
  cases n with
  | zero =>
    exact .cons (b:=⟨10,1⟩) (by decide)
      (.cons (b:=⟨8,4⟩) (by decide) (.cons (by decide) (.nil _)))
  | succ n =>
    rw [In,show 3+n.succ=2+n+2 by omega,List.replicate_add,List.replicate_add]
    exact (a.append (Path.loop (e:=2) (by decide) n)).append b

def Leg (w : List ℕ) :=
  ∃ r t h, 4 ≤ r ∧ Turn t ∧ 3 ≤ h ∧ w=Out r t h

def Back (w : List ℕ) := ∃ s, (s=1 ∨ 3 ≤ s) ∧ w=In s

theorem Leg.path (l : Leg w) : Path 13 A w O := by
  obtain ⟨r,t,h,a,b,c,rfl⟩:=l
  exact out a b c

theorem Leg.pos (l : Leg w) : 0 < w.length := by
  obtain ⟨r,t,h,_,_,_,rfl⟩:=l
  simp [Out]

theorem Back.path (l : Back w) : Path 13 O w A := by
  obtain ⟨s,a,rfl⟩:=l
  exact twos a

#print axioms ones
#print axioms mid
#print axioms any_high
#print axioms out
#print axioms twos
#print axioms Leg.path
#print axioms Back.path
end CollatzConjecture.PowerGapThirteen
