import Collatz.Ledger.HLRestartPairs

/-!
# Mixed runs of 5 with arbitrary pauses

The 91 states below are rational affine relations at the same odd
clock, shifted five places along the output. The ten-state menu
describes the admissible short runs before each long block.
-/

namespace CollatzConjecture.HLRestartMixed

open HLScopeFilter HLPriority HLPrimePacket HLRestartDyadic HLGridBound
open HLRestartMachine HLRestartPairs

abbrev Q := Fin 91
abbrev J := Fin 10

def machine : Machine Q where
  denom := 82944
  slope := ![1658, 13264, 212224, 1697792, 848896, 848896, 212224, 212224,
    106112, 106112, 424448, 26528, 13264, 13264, 13264, 6632,
    3316, 1658, 6632, 6632, 3316, 3316, 53056, 26528,
    13264, 26528, 13264, 13264, 3316, 3316, 53056, 6632,
    6632, 3316, 106112, 106112, 3316, 13264, 3316, 53056,
    6632, 6632, 53056, 26528, 26528, 26528, 3316, 3316,
    1658, 26528, 13264, 6632, 6632, 13264, 212224, 26528,
    53056, 53056, 6632, 6632, 106112, 106112, 53056, 13264,
    13264, 13264, 424448, 424448, 26528, 26528, 6632, 6632,
    106112, 106112, 106112, 106112, 53056, 26528, 6632, 6632,
    53056, 1658, 1658, 829, 13264, 13264, 13264, 829,
    13264, 212224, 212224]
  shift := ![22718, 37360, 90880, 35840, -376832, -948224, -5888, -73472,
    -87424, -142720, -11776, -56416, -28208, -7472, 23632, 35144,
    17572, 33086, 22568, 72008, 73084, 66172, 139072, 111776,
    97936, 69536, 66256, 134224, 59044, 128380, 232384, 18680,
    4136, 22180, 66176, 87680, 3748, 10960, 12820, 43840,
    10088, 53288, 80704, 68000, 130208, 223520, 36004, 93820,
    46910, 111008, 97360, 90440, 173816, 181744, 307456, 49568,
    99136, 163648, 118088, 215288, 361088, 530048, 265024, 103120,
    189520, 319120, 181760, 101888, -1120, 26528, 44360, 104696,
    195200, 281216, 410240, 603776, 301888, 233888, 7496, 49400,
    56128, 6410, 50258, 58015, 128080, 226960, 375280, 11305,
    513520, 805120, 1143040]
  rows := ![[⟨5,2,1⟩, ⟨5,3,31⟩], [⟨5,1,2⟩],
    [⟨5,2,3⟩], [⟨1,2,4⟩, ⟨5,7,10⟩, ⟨5,8,6⟩],
    [⟨1,1,5⟩], [⟨1,6,11⟩, ⟨1,7,12⟩],
    [⟨1,1,7⟩], [⟨1,2,8⟩],
    [⟨1,1,9⟩], [⟨1,3,11⟩, ⟨1,4,12⟩],
    [⟨5,5,10⟩, ⟨5,6,6⟩], [⟨1,1,11⟩, ⟨1,2,12⟩],
    [⟨1,1,13⟩], [⟨1,1,14⟩],
    [⟨1,2,15⟩, ⟨1,3,16⟩], [⟨1,3,0⟩],
    [⟨1,1,21⟩, ⟨1,2,17⟩], [⟨5,3,18⟩],
    [⟨1,1,19⟩, ⟨1,2,46⟩], [⟨1,2,20⟩],
    [⟨5,3,1⟩, ⟨5,4,31⟩], [⟨5,1,22⟩, ⟨5,2,25⟩],
    [⟨1,2,23⟩], [⟨1,2,24⟩],
    [⟨1,1,53⟩, ⟨1,4,0⟩], [⟨1,2,26⟩],
    [⟨1,1,27⟩], [⟨1,2,58⟩, ⟨1,3,28⟩],
    [⟨1,1,29⟩], [⟨5,1,30⟩],
    [⟨5,2,66⟩, ⟨5,3,2⟩], [⟨5,1,34⟩, ⟨5,5,32⟩],
    [⟨1,1,70⟩, ⟨1,2,33⟩], [⟨1,1,20⟩],
    [⟨1,1,35⟩, ⟨1,2,39⟩, ⟨1,4,37⟩], [⟨1,5,78⟩, ⟨1,6,36⟩],
    [⟨1,2,0⟩], [⟨1,3,38⟩, ⟨1,4,81⟩],
    [⟨1,1,28⟩], [⟨1,1,42⟩, ⟨1,4,40⟩],
    [⟨1,1,41⟩], [⟨1,1,58⟩, ⟨1,2,28⟩],
    [⟨1,2,43⟩], [⟨1,1,44⟩],
    [⟨1,1,45⟩], [⟨1,2,53⟩, ⟨1,5,0⟩],
    [⟨1,1,47⟩, ⟨1,2,48⟩], [⟨5,4,18⟩],
    [⟨5,1,49⟩], [⟨1,2,50⟩],
    [⟨1,2,51⟩, ⟨1,5,87⟩], [⟨1,1,52⟩],
    [⟨5,4,1⟩, ⟨5,5,31⟩], [⟨5,1,54⟩],
    [⟨1,3,56⟩, ⟨1,4,55⟩], [⟨1,4,38⟩, ⟨1,5,81⟩],
    [⟨1,1,57⟩], [⟨1,2,44⟩],
    [⟨1,1,59⟩], [⟨5,1,60⟩, ⟨5,5,18⟩],
    [⟨1,1,61⟩, ⟨1,2,62⟩, ⟨1,4,26⟩], [⟨1,4,24⟩],
    [⟨1,3,63⟩], [⟨1,1,64⟩],
    [⟨1,1,65⟩], [⟨1,1,88⟩, ⟨1,3,29⟩],
    [⟨1,1,67⟩], [⟨1,5,68⟩],
    [⟨1,1,69⟩], [⟨1,1,43⟩],
    [⟨1,1,71⟩], [⟨5,1,72⟩],
    [⟨1,1,73⟩], [⟨1,1,74⟩, ⟨1,6,38⟩, ⟨1,7,81⟩],
    [⟨1,1,75⟩, ⟨1,2,76⟩], [⟨1,3,45⟩],
    [⟨1,2,77⟩], [⟨1,2,64⟩],
    [⟨1,1,79⟩], [⟨5,2,80⟩],
    [⟨1,1,56⟩, ⟨1,2,55⟩], [⟨1,1,82⟩],
    [⟨1,2,83⟩], [⟨5,1,84⟩],
    [⟨1,1,85⟩], [⟨1,1,86⟩, ⟨1,3,47⟩, ⟨1,4,48⟩],
    [⟨5,5,1⟩, ⟨5,6,31⟩], [⟨1,1,83⟩],
    [⟨5,1,89⟩], [⟨1,1,90⟩],
    [⟨1,5,63⟩]]

def pairs : List (Q × Q) :=
  [(18,60), (19,61), (20,42), (32,34), (33,39), (34,32),
    (35,70), (39,33), (42,20), (46,62), (60,18), (61,19),
    (62,46), (70,35), (71,78), (72,79), (78,71), (79,72)]

def A (g : ℕ) := 5 :: List.replicate g 1
def B (g : ℕ) := 5 :: A g

def menu : Menu J :=
  ![[(A 2,1), (A 3,4), (A 4,5), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 2,1), (A 3,8), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 2,1), (A 3,8), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 4,7), (A 5,4), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 4,7), (A 5,4), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 2,1), (A 3,4), (A 4,5), (A 5,9), (B 7,4)],
    [(A 4,7), (A 5,4), (A 7,9), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 2,2), (B 7,4)],
    [(A 2,2), (B 2,6), (B 3,3), (B 4,7), (B 5,5), (B 6,4)],
    [(A 5,9), (B 7,4)]]

def pools : J → List Q :=
  ![[0,17,21], [20,47,48], [47,48,86], [0,79], [0,53],
    [29,59], [20,71], [29,83], [52,83], [29,88]]

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem valid : Valid machine 3 := by
  unfold Valid
  decide

theorem inputs : ∀ t : Q, ∀ v ∈ machine.rows t, v.input=1 ∨ v.input=5 := by
  decide

theorem factor : machine.denom = 2^10*3^4 := by decide

theorem separated : Separates machine 2 pairs := by
  have h : ∀ t, (machine.rows t).all (fun a =>
      (machine.rows t).all (fun b =>
        decide (a.output % 4 = b.output % 4 → a=b ∨ (a.next,b.next) ∈ pairs))) = true := by
    decide
  have r : pairs.all (fun p => decide (p.1 ≠ p.2) &&
      (machine.rows p.1).all (fun a => (machine.rows p.2).all (fun b =>
        decide (a.output % 4 = b.output % 4 → (a.next,b.next) ∈ pairs)))) = true := by
    decide
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h r
  exact ⟨h,r⟩

theorem simulation : Simulates machine menu pools [1,1,1,1] [5,5,5] 0 12 3 := by
  unfold Simulates
  decide

#print axioms valid
#print axioms inputs
#print axioms factor
#print axioms separated
#print axioms simulation

theorem more_flats (n : ℕ) : Reads machine 11 (List.replicate (n+1) 1) 12 := by
  rw [List.replicate_add]
  have lp : Reads machine 11 (List.replicate n 1) 11 :=
    Reads.loop (b:=1) (by decide) n
  exact lp.append (.cons (v:=12) (b:=2) (by decide) (.nil _))

theorem three_flats (n : ℕ) : Reads machine 3 (List.replicate (n+3) 1) 12 := by
  rw [show n+3=n+1+1+1 by omega,List.replicate_succ,List.replicate_succ]
  refine .cons (v:=4) (b:=2) (by decide) ?_
  refine .cons (v:=5) (b:=1) (by decide) ?_
  cases n with
  | zero => exact .cons (v:=12) (b:=7) (by decide) (.nil _)
  | succ n =>
    rw [show n.succ+1=n+1+1 by omega,List.replicate_succ]
    exact .cons (v:=11) (b:=6) (by decide) (more_flats n)

theorem long_flats (n : ℕ) : Reads machine 6 (List.replicate (n+4) 1) 12 := by
  rw [show n+4=n+1+1+1+1 by omega,List.replicate_succ,List.replicate_succ,
    List.replicate_succ]
  refine .cons (v:=7) (b:=1) (by decide) ?_
  refine .cons (v:=8) (b:=2) (by decide) ?_
  refine .cons (v:=9) (b:=1) (by decide) ?_
  cases n with
  | zero => exact .cons (v:=12) (b:=4) (by decide) (.nil _)
  | succ n =>
    rw [show n.succ+1=n+1+1 by omega,List.replicate_succ]
    exact .cons (v:=11) (b:=3) (by decide) (more_flats n)

theorem more_fives (n : ℕ) : Reads machine 3 (List.replicate (n+1) 5) 6 := by
  cases n with
  | zero => exact .cons (v:=6) (b:=8) (by decide) (.nil _)
  | succ n =>
    rw [List.replicate_succ]
    refine .cons (v:=10) (b:=7) (by decide) ?_
    rw [List.replicate_add]
    have lp : Reads machine 10 (List.replicate n 5) 10 :=
      Reads.loop (b:=5) (by decide) n
    exact lp.append (.cons (v:=6) (b:=6) (by decide) (.nil _))

def Block (l : List ℕ) : Prop :=
  ∃ t g w, ((t=3 ∧ 7≤g) ∨ (4≤t ∧ 8≤g)) ∧ Allowed menu 0 w ∧
    l = List.replicate t 5 ++ (List.replicate g 1 ++ w)

theorem read (l : List ℕ) (p : Block l) :
    ∃ v, l = [5,5,5] ++ v ∧ Reads machine 3 (v++[5,5,5]) 3 := by
  obtain ⟨t,g,w,cond,a,rfl⟩ := p
  refine ⟨List.replicate (t-3) 5 ++ (List.replicate g 1 ++ w),?_,?_⟩
  · have h : List.replicate t 5 = [5,5,5] ++ List.replicate (t-3) 5 := by
      conv => lhs; rw [show t=3+(t-3) by omega,List.replicate_add]
      rfl
    rw [h,List.append_assoc]
  have core : Reads machine 3 (List.replicate (t-3) 5 ++ List.replicate (g-4) 1) 12 := by
    rcases cond with ⟨rfl,ge⟩ | ⟨t4,ge⟩
    · rw [show g-4=(g-7)+3 by omega]
      exact three_flats _
    rw [show t-3=(t-4)+1 by omega,show g-4=(g-8)+4 by omega]
    exact (more_fives _).append (long_flats _)
  have gsplit : List.replicate g 1 = List.replicate (g-4) 1 ++ [1,1,1,1] := by
    conv => lhs; rw [show g=(g-4)+4 by omega,List.replicate_add]
    rfl
  rw [gsplit]
  simpa only [List.append_assoc] using core.append (simulation.read a)

variable {x e y f : Seq} {L : List Test}

theorem path (p : Concatenation Block e) : ∃ q f, Run machine q (drop e 3) f := by
  have g : Concatenation (fun w => Reads machine 3 w 3) (drop e 3) :=
    rotate (head:=[5,5,5]) p read
  exact g.run (fun _ r => r)

theorem visitor (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : Concatenation Block e) : Available (Good 1) := by
  obtain ⟨q,f,w⟩ := path p
  exact separated.entry valid w (HLScopeCommon.shift hx 3) (HLScopeCommon.unb_shift hx u 3)
    factor

theorem no_kept (m : Preferred chain L x e) (memb : chain ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (j : keep (tests L) e f) (p : Concatenation Block f) : False := by
  obtain ⟨q,g,w⟩ := path p
  have out : Available (Good 1) := separated.entry valid w (HLScopeCommon.shift hy 3)
    (HLScopeCommon.unb_shift hy u 3) factor
  have t : Good 1 (drop f 3) := retained m memb (j.trans (keep_tail _ _ 3)) out
  have a (i : ℕ) : drop f 3 i=1 ∨ drop f 3 i=5 := inputs _ _ (w i)
  apply Nat.zero_ne_one (t 0 1 ?_)
  intro n
  dsimp only
  rcases a (0+n) with z|z <;> rcases a (1+n) with v|v <;> rw [z,v] <;> decide

theorem no_tail (m : Preferred chain L x e) (memb : chain ∈ L) (i : ℕ) :
    ¬ Concatenation Block (fun n => e (i+n)) :=
  no_kept m memb (HLScopeCommon.shift m.min.marks i)
    (HLScopeCommon.unb_shift m.min.marks m.min.escapes i) (keep_tail _ _ i)

#print axioms more_flats
#print axioms three_flats
#print axioms long_flats
#print axioms more_fives
#print axioms read
#print axioms path
#print axioms visitor
#print axioms no_kept
#print axioms no_tail

end CollatzConjecture.HLRestartMixed
