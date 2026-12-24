import Collatz.Ledger.HLForkMachine

/-!
# The second, 93997 comparison for arbitrary long strings of ones
Each state refers to the previous odd slot of the output and the
current odd slot of the input. The affine charts use a common
denominator. All rows, including the changes of pad, are checked.
-/

namespace CollatzConjecture.HLForkPad

open HLRestartMachine HLPriority HLScopeFilter HLForkMachine
open HLForkGate (Short Wins)

abbrev Q := Fin 30

private def entries : List (ℕ × ℤ × List (Row Q)) :=
  [(6015808,4705088,[⟨1,2,1⟩,⟨1,3,2⟩]),
   (3007904,2221472,[⟨1,1,1⟩,⟨1,2,2⟩]),
   (1503952,1110736,[⟨1,1,3⟩]),
   (1503952,1307344,[⟨1,1,4⟩]),
   (1503952,1602256,[⟨1,1,5⟩]),
   (1503952,2044624,[⟨1,1,6⟩]),
   (1503952,2708176,[⟨1,1,7⟩]),
   (1503952,3703504,[⟨1,1,8⟩]),
   (1503952,5196496,[⟨1,2,9⟩]),
   (751976,3717992,[⟨1,3,10⟩]),
   (187994,1398554,[⟨1,1,11⟩]),
   (187994,2397050,[⟨1,1,12⟩]),
   (187994,3894794,[⟨1,1,13⟩]),
   (187994,6141410,[⟨1,1,14⟩]),
   (187994,9511334,[⟨2,1,15⟩]),
   (375988,14566220,[⟨2,1,16⟩]),
   (751976,22054552,[⟨2,3,17⟩]),
   (375988,8274764,[⟨2,1,18⟩]),
   (751976,12617368,[⟨2,2,19⟩]),
   (751976,9471640,[⟨2,3,20⟩]),
   (375988,3556172,[⟨2,4,21⟩]),
   (93997,692435,[⟨2,2,21⟩,⟨2,1,22⟩]),
   (187994,1384870,[⟨2,1,23⟩]),
   (375988,2376524,[⟨2,3,24⟩]),
   (187994,942502,[⟨2,1,25⟩]),
   (375988,1712972,[⟨2,1,26⟩]),
   (751976,2774680,[⟨2,1,27⟩]),
   (1503952,4179248,[⟨2,1,28⟩]),
   (3007904,5910112,[⟨2,2,29⟩]),
   (3007904,3877216,[⟨2,1,0⟩])]

private def datum (i : Q) := entries[i.val]?.getD (0,0,[])

def graph : Machine Q where
  denom := 786432
  slope i := (datum i).1
  shift i := (datum i).2.1
  rows i := (datum i).2.2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem valid : Valid graph 2 := by
  unfold Valid
  decide +kernel

#print axioms valid

private theorem startW : Reads graph 0 (List.replicate 13 1 ++ List.replicate 6 2) 20 := by
  exact HLForkMachine.read [⟨1,3,2⟩,⟨1,1,3⟩,⟨1,1,4⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,7⟩,⟨1,1,8⟩,
    ⟨1,2,9⟩,⟨1,3,10⟩,⟨1,1,11⟩,⟨1,1,12⟩,⟨1,1,13⟩,⟨1,1,14⟩,⟨2,1,15⟩,
    ⟨2,1,16⟩,⟨2,3,17⟩,⟨2,1,18⟩,⟨2,2,19⟩,⟨2,3,20⟩] (by decide +kernel) (by decide +kernel)

private theorem paddedW : Reads graph 1 (List.replicate 13 1 ++ List.replicate 6 2) 20 := by
  exact HLForkMachine.read [⟨1,2,2⟩,⟨1,1,3⟩,⟨1,1,4⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,7⟩,⟨1,1,8⟩,
    ⟨1,2,9⟩,⟨1,3,10⟩,⟨1,1,11⟩,⟨1,1,12⟩,⟨1,1,13⟩,⟨1,1,14⟩,⟨2,1,15⟩,
    ⟨2,1,16⟩,⟨2,3,17⟩,⟨2,1,18⟩,⟨2,2,19⟩,⟨2,3,20⟩] (by decide +kernel) (by decide +kernel)

private theorem startV : Reads graph 20 (List.replicate 10 2) 0 := by
  exact HLForkMachine.read [⟨2,4,21⟩,⟨2,1,22⟩,⟨2,1,23⟩,⟨2,3,24⟩,⟨2,1,25⟩,⟨2,1,26⟩,⟨2,1,27⟩,
    ⟨2,1,28⟩,⟨2,2,29⟩,⟨2,1,0⟩] (by decide +kernel) (by decide +kernel)

private theorem paddedV : Reads graph 21 (List.replicate 10 2) 0 := by
  exact HLForkMachine.read [⟨2,2,21⟩,⟨2,1,22⟩,⟨2,1,23⟩,⟨2,3,24⟩,⟨2,1,25⟩,⟨2,1,26⟩,⟨2,1,27⟩,
    ⟨2,1,28⟩,⟨2,2,29⟩,⟨2,1,0⟩] (by decide +kernel) (by decide +kernel)

theorem block {w : List ℕ} (h : Block 13 16 w) : Reads graph 0 w 0 := by
  obtain ⟨m,n,rfl⟩ := h
  have l : Reads graph 0 (List.replicate (m+13) 1 ++ List.replicate 6 2) 20 := by
    rw [List.replicate_add,List.append_assoc]
    cases m with
    | zero => simpa using startW
    | succ m =>
      rw [List.replicate_succ,List.cons_append]
      exact .cons (b:=2) (v:=1) (by decide +kernel)
        ((Reads.loop (b:=1) (by decide +kernel) m).append paddedW)
  have r : Reads graph 20 (List.replicate (n+10) 2) 0 := by
    rw [List.replicate_add]
    cases n with
    | zero => simpa using startV
    | succ n =>
      rw [List.replicate_succ,List.cons_append]
      exact .cons (b:=4) (v:=21) (by decide +kernel)
        ((Reads.loop (b:=2) (by decide +kernel) n).append paddedV)
  rw [show 16+n=6+(n+10) by omega,List.replicate_add 6,←List.append_assoc]
  exact l.append r

#print axioms block

open HLRestartSpike (Ones)
open HLRestartPads (Pad)
open HLForkGate (Big)
variable {x e f : Seq} {q : ℕ → Q} {i j n H : ℕ}

theorem edges : ∀ u, ∀ v ∈ graph.rows u,
    (v.input=1 → u.val<v.next.val ∨ u.val=1 ∧ v.next.val=1) ∧
    (u.val=1 → v.input=1 ∧
      (v.next.val=1 → v.output=1) ∧
      (v.next.val≠1 → v.output=2 ∧ v.next.val=2)) ∧
    (2≤u.val → u.val<8 → v.output=1 ∧ v.next.val=u.val+1) ∧
    (u.val=8 → v.next.val=9) ∧ (u.val=9 → 2<v.output) := by
  decide +kernel

theorem rise (v : Run graph q e f) (a : 1 < (q i).val) (w : Ones e i n) :
    (q i).val+n ≤ (q (i+n)).val := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have y := ih (fun k l b => w k l (by omega))
    have z := (edges _ _ (v (i+n))).1 (w _ (by omega) (by omega))
    dsimp only at z
    rw [←Nat.add_assoc i n 1]
    omega

theorem middle (v : Run graph q e f) (w : Ones e i n)
    (l : i<j) (r : j+30 ≤ i+n) : (q j).val=1 := by
  have t := (edges _ _ (v (j-1))).1 (w _ (by omega) (by omega))
  dsimp only at t
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at t
  by_contra ne
  have g := rise (i:=j) (n:=30) v (by omega)
    (fun k l' r' => w k (by omega) (by omega))
  have := (q (j+30)).isLt
  change (q (j+30)).val < 30 at this
  omega

theorem follow (v : Run graph q e f) (b : (q i).val=2) :
    Ones f i 6 ∧ 2 < f (i+7) := by
  have t (k : ℕ) (l : k≤6) : (q (i+k)).val=2+k := by
    induction k with
    | zero => exact b
    | succ k ih =>
      have x := ih (by omega)
      have a := ((edges _ _ (v (i+k))).2.2.1 (by omega) (by omega)).2
      dsimp only at a
      rw [←Nat.add_assoc]
      omega
  constructor
  · intro j a c
    have s := t (j-i) (by omega)
    rw [Nat.add_sub_of_le a] at s
    exact ((edges _ _ (v j)).2.2.1 (by omega) (by omega)).1
  exact (edges _ _ (v (i+7))).2.2.2.2 ((edges _ _ (v (i+6))).2.2.2.1 (t 6 le_rfl))

#print axioms edges
#print axioms rise
#print axioms middle
#print axioms follow

theorem emit (v : Run graph q e f) (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (long : ¬ Short e) (n : ℕ) :
    ∃ i, n ≤ i ∧ Ones f i n ∧ f (i+n)=2 ∧ Ones f (i+n+1) 6 ∧ 2 < f (i+n+1+7) := by
  classical
  unfold Short at long
  push Not at long
  obtain ⟨a,u⟩ := long (2*n+33)
  let b := a+n+1
  have begin1 (j : ℕ) (l : b ≤ j) (r : j ≤ b+n) : (q j).val=1 := by
    dsimp only [b] at l r
    exact middle v u (by omega) (by omega)
  let P (i : ℕ) := b ≤ i ∧ (q i).val ≠ 1
  have ex : ∃ i, P i := by
    by_contra! no
    have ones (i : ℕ) (l : b ≤ i) : e i=1 :=
      ((edges _ _ (v i)).2.1 (by by_contra ne; exact no i ⟨l,ne⟩)).1
    have y := HLScopeLift.distinct hx esc (i:=b) (j:=b+1) (fun k => by
      rw [ones _ (by omega),ones (b+1+k) (by omega)])
    omega
  let J := Nat.find ex
  have first : b ≤ J ∧ (q J).val ≠ 1 := Nat.find_spec ex
  have len : b+n < J := by
    by_contra! r
    exact first.2 (begin1 J first.1 r)
  have one (k : ℕ) (l : b ≤ k) (r : k<J) : (q k).val=1 := by
    by_contra ne
    exact Nat.find_min ex r ⟨l,ne⟩
  have t := ((edges _ _ (v (J-1))).2.1 (one _ (by omega) (by omega))).2.2
  dsimp only at t
  rw [Nat.sub_add_cancel (by omega : 1≤J)] at t
  obtain ⟨g,h⟩ := t first.2
  have q' := follow v h
  refine ⟨J-1-n,by unfold b at len; omega,?_,?_⟩
  · intro i a₁ a₂
    exact ((edges _ _ (v i)).2.1 (one _ (by omega) (by omega))).2.1
      (one _ (by omega) (by omega))
  rw [show J-1-n+n=J-1 by omega,show J-1+1=J by omega]
  exact ⟨g,q'⟩

theorem long {x e : Seq} (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (w : Concatenation (Block 13 16) e) (u : ¬ Short e) (hi : H≤7) :
    Available (Wins H) := by
  obtain ⟨q,f,v⟩ := w.run (fun _ h => block h)
  apply ready valid v (r:=18) (s:=1) (by decide +kernel) hx esc
  refine ⟨HLForkMachine.bounded valid v,Or.inr ⟨?_,?_⟩⟩
  · intro n
    obtain ⟨i,l,t,y,b,_⟩ := emit v hx esc u n
    exact ⟨i,l,t,y,fun j a z => b j a (by omega)⟩
  intro n
  obtain ⟨i,l,_,_,_,b⟩ := emit v hx esc u n
  exact ⟨i+n+1+7,by omega,b⟩

#print axioms emit
#print axioms long

end CollatzConjecture.HLForkPad
