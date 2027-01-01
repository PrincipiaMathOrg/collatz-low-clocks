import Collatz.Ledger.HLForkMachine

/-!
# The 9471 comparison on every A and B run above the two cutoffs
Each state refers to the previous odd slot of the output and the
current odd slot of the input. The affine charts use a common
denominator. All rows, including the changes of pad, are checked.
-/

namespace CollatzConjecture.HLForkTable

open HLRestartMachine HLPriority HLScopeFilter HLForkMachine
open HLForkGate (Short Wins)

abbrev Q := Fin 52

private def entries : List (ℕ × ℤ × List (Row Q)) :=
  [(404096,-316800,[⟨1,5,1⟩,⟨1,7,2⟩]),
   (25256,-40280,[⟨1,1,1⟩,⟨1,3,2⟩]),
   (6314,-10070,[⟨1,2,3⟩]),
   (3157,7253,[⟨1,1,4⟩]),
   (3157,42069,[⟨1,1,5⟩]),
   (3157,94293,[⟨1,1,6⟩]),
   (3157,172629,[⟨1,1,7⟩]),
   (3157,290133,[⟨1,1,8⟩]),
   (3157,466389,[⟨1,1,9⟩]),
   (3157,730773,[⟨1,1,10⟩]),
   (3157,1127349,[⟨1,1,11⟩]),
   (3157,1722213,[⟨1,1,12⟩]),
   (3157,2614509,[⟨1,1,13⟩]),
   (3157,3952953,[⟨1,1,14⟩]),
   (3157,5960619,[⟨2,1,15⟩]),
   (6314,8972118,[⟨2,2,16⟩]),
   (6314,6743894,[⟨2,1,17⟩]),
   (12628,10145452,[⟨2,1,18⟩]),
   (25256,15244632,[⟨2,2,19⟩]),
   (25256,11443544,[⟨2,1,20⟩]),
   (50512,17185456,[⟨2,1,21⟩]),
   (101024,25785696,[⟨2,1,22⟩]),
   (202048,38660800,[⟨2,2,23⟩]),
   (202048,28961472,[⟨2,3,24⟩]),
   (101024,10843488,[⟨2,1,25⟩]),
   (202048,16247488,[⟨2,1,26⟩]),
   (404096,24302976,[⟨2,2,27⟩]),
   (404096,18142592,[⟨2,1,28⟩]),
   (808192,27044608,[⟨2,2,29⟩]),
   (808192,20097792,[⟨2,1,30⟩]),
   (1616384,29775360,[⟨2,1,31⟩]),
   (3232768,43887616,[⟨2,1,32⟩]),
   (6465536,64247808,[⟨2,1,33⟩]),
   (12931072,93171712,[⟨2,1,34⟩]),
   (25862144,133324800,[⟨2,3,35⟩]),
   (12931072,46772224,[⟨2,1,36⟩]),
   (25862144,63725568,[⟨2,1,37⟩]),
   (51724288,82690048,[⟨2,1,38⟩]),
   (103448576,98205696,[⟨2,4,39⟩]),
   (25862144,11952128,[⟨2,2,40⟩]),
   (25862144,2514944,[⟨2,2,41⟩]),
   (25862144,-4562944,[⟨2,4,42⟩]),
   (6465536,-2467840,[⟨2,3,43⟩]),
   (3232768,-1725440,[⟨2,1,44⟩]),
   (6465536,-4171776,[⟨2,1,45⟩]),
   (12931072,-9457664,[⟨2,5,46⟩]),
   (1616384,-1288704,[⟨2,4,47⟩,⟨2,6,48⟩]),
   (404096,-338560,[⟨2,2,47⟩,⟨2,4,48⟩]),
   (101024,-84640,[⟨2,1,49⟩]),
   (202048,-144704,[⟨2,1,50⟩]),
   (404096,-285312,[⟨2,1,51⟩]),
   (808192,-597248,[⟨2,3,0⟩])]

private def datum (i : Q) := entries[i.val]?.getD (0,0,[])

def graph : Machine Q where
  denom := 65536
  slope i := (datum i).1
  shift i := (datum i).2.1
  rows i := (datum i).2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid : Valid graph 2 := by
  unfold Valid
  decide +kernel

#print axioms valid

private def first (u : Q) : ℕ :=
  [5,1,2,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,2,1,1,1,2,3,1,1,2,1,2,1,1,1,1,1,3,1,1,1,4,2,2,4,3,1,1,5,4,2,1,1,1,3][u.val]?.getD 0

private def labels : Labels Q where
  out u := first u % 2
  incoming v := first (v-1) % 2
  source v := if 1≤v.val ∧ v.val≤14 then 1 else 2
  output u v := first u + if (u.val≤1 ∧ v.val=2) ∨
            ((u.val=46 ∨ u.val=47) ∧ v.val=48) then 2 else 0
  back v f :=
    if v.val=1 then (if f=5 then 0 else 1)
    else if v.val=2 then (if f=7 then 0 else 1)
    else if v.val=47 then (if f=4 then 46 else 47)
    else if v.val=48 then (if f=6 then 46 else 47)
    else v-1
  advance u c :=
    if u.val≤1 then (if c=1 then 1 else 2)
    else if u.val=46 ∨ u.val=47 then (if c=0 then 47 else 48)
    else u+1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem rules {q : ℕ → Q} {e f : Seq} (v : Run graph q e f) : Rules q e f := by
  apply rules_of_checked (a:=labels) _ v
  unfold Checks
  decide +kernel

#print axioms rules

private theorem startW : Reads graph 0 (List.replicate 13 1 ++ List.replicate 32 2) 46 := by
  exact HLForkMachine.read [⟨1,7,2⟩,⟨1,2,3⟩,⟨1,1,4⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,7⟩,⟨1,1,8⟩,
    ⟨1,1,9⟩,⟨1,1,10⟩,⟨1,1,11⟩,⟨1,1,12⟩,⟨1,1,13⟩,⟨1,1,14⟩,⟨2,1,15⟩,
    ⟨2,2,16⟩,⟨2,1,17⟩,⟨2,1,18⟩,⟨2,2,19⟩,⟨2,1,20⟩,⟨2,1,21⟩,⟨2,1,22⟩,
    ⟨2,2,23⟩,⟨2,3,24⟩,⟨2,1,25⟩,⟨2,1,26⟩,⟨2,2,27⟩,⟨2,1,28⟩,⟨2,2,29⟩,
    ⟨2,1,30⟩,⟨2,1,31⟩,⟨2,1,32⟩,⟨2,1,33⟩,⟨2,1,34⟩,⟨2,3,35⟩,⟨2,1,36⟩,
    ⟨2,1,37⟩,⟨2,1,38⟩,⟨2,4,39⟩,⟨2,2,40⟩,⟨2,2,41⟩,⟨2,4,42⟩,⟨2,3,43⟩,
    ⟨2,1,44⟩,⟨2,1,45⟩,⟨2,5,46⟩] (by decide +kernel) (by decide +kernel)

private theorem paddedW : Reads graph 1 (List.replicate 13 1 ++ List.replicate 32 2) 46 := by
  exact HLForkMachine.read [⟨1,3,2⟩,⟨1,2,3⟩,⟨1,1,4⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,7⟩,⟨1,1,8⟩,
    ⟨1,1,9⟩,⟨1,1,10⟩,⟨1,1,11⟩,⟨1,1,12⟩,⟨1,1,13⟩,⟨1,1,14⟩,⟨2,1,15⟩,
    ⟨2,2,16⟩,⟨2,1,17⟩,⟨2,1,18⟩,⟨2,2,19⟩,⟨2,1,20⟩,⟨2,1,21⟩,⟨2,1,22⟩,
    ⟨2,2,23⟩,⟨2,3,24⟩,⟨2,1,25⟩,⟨2,1,26⟩,⟨2,2,27⟩,⟨2,1,28⟩,⟨2,2,29⟩,
    ⟨2,1,30⟩,⟨2,1,31⟩,⟨2,1,32⟩,⟨2,1,33⟩,⟨2,1,34⟩,⟨2,3,35⟩,⟨2,1,36⟩,
    ⟨2,1,37⟩,⟨2,1,38⟩,⟨2,4,39⟩,⟨2,2,40⟩,⟨2,2,41⟩,⟨2,4,42⟩,⟨2,3,43⟩,
    ⟨2,1,44⟩,⟨2,1,45⟩,⟨2,5,46⟩] (by decide +kernel) (by decide +kernel)

private theorem startV : Reads graph 46 (List.replicate 5 2) 0 := by
  exact HLForkMachine.read [⟨2,6,48⟩,⟨2,1,49⟩,⟨2,1,50⟩,⟨2,1,51⟩,⟨2,3,0⟩] (by decide +kernel) (by decide +kernel)

private theorem paddedV : Reads graph 47 (List.replicate 5 2) 0 := by
  exact HLForkMachine.read [⟨2,4,48⟩,⟨2,1,49⟩,⟨2,1,50⟩,⟨2,1,51⟩,⟨2,3,0⟩] (by decide +kernel) (by decide +kernel)

theorem block {w : List ℕ} (h : Block 13 37 w) : Reads graph 0 w 0 := by
  obtain ⟨m,n,rfl⟩ := h
  have l : Reads graph 0 (List.replicate (m+13) 1 ++ List.replicate 32 2) 46 := by
    rw [List.replicate_add,List.append_assoc]
    cases m with
    | zero => simpa using startW
    | succ m =>
      rw [List.replicate_succ,List.cons_append]
      exact .cons (b:=5) (v:=1) (by decide +kernel)
        ((Reads.loop (b:=1) (by decide +kernel) m).append paddedW)
  have r : Reads graph 46 (List.replicate (n+5) 2) 0 := by
    rw [List.replicate_add]
    cases n with
    | zero => simpa using startV
    | succ n =>
      rw [List.replicate_succ,List.cons_append]
      exact .cons (b:=4) (v:=47) (by decide +kernel)
        ((Reads.loop (b:=2) (by decide +kernel) n).append paddedV)
  rw [show 37+n=32+(n+5) by omega,List.replicate_add 32,←List.append_assoc]
  exact l.append r

#print axioms block

theorem short {x e : Seq} (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (w : Concatenation (Block 13 37) e) (s : Short e) (H : ℕ) :
    Available (Wins H) := by
  obtain ⟨q,f,t⟩ := w.run (fun _ h => block h)
  exact from_short valid t (r:=16) (s:=0) (by decide +kernel) hx esc (rules t) s H

#print axioms short

end CollatzConjecture.HLForkTable
