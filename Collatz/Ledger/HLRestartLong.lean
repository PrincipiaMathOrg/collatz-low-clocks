import Collatz.Ledger.HLRestartMachine

/-!
# Arbitrarily long runs of gap 5

At the simultaneous dyadic minimum forbid an arbitrary concatenation
of runs 5^3 1^(7+u) and 5^(4+v) 1^(8+w). All three parameters can
vary independently at each occurrence. The output clock is shifted
by five odd visits to allow deterministic decoding modulo 4.
-/

namespace CollatzConjecture.HLRestartLong

open HLScopeFilter HLPriority HLPrimePacket HLRestartDyadic
open HLRestartMachine

def machine : Machine (Fin 16) where
  denom := 41472
  slope := ![829, 6632, 106112, 848896, 424448, 424448, 106112, 106112, 53056, 53056, 212224, 13264, 6632, 6632, 6632, 3316]
  shift := ![11359, 18680, 45440, 17920, -188416, -474112, -2944, -36736, -43712, -71360, -5888, -28208, -14104, -3736, 11816, 17572]
  rows := ![[⟨5,2,1⟩],
  [⟨5,1,2⟩],
  [⟨5,2,3⟩],
  [⟨1,2,4⟩, ⟨5,8,6⟩, ⟨5,7,10⟩],
  [⟨1,1,5⟩],
  [⟨1,6,11⟩, ⟨1,7,12⟩],
  [⟨1,1,7⟩],
  [⟨1,2,8⟩],
  [⟨1,1,9⟩],
  [⟨1,3,11⟩, ⟨1,4,12⟩],
  [⟨5,5,10⟩, ⟨5,6,6⟩],
  [⟨1,1,11⟩, ⟨1,2,12⟩],
  [⟨1,1,13⟩],
  [⟨1,1,14⟩],
  [⟨1,2,15⟩],
  [⟨1,3,0⟩]]

set_option maxRecDepth 4096 in
theorem valid : Valid machine 1 := by
  unfold Valid
  decide

set_option maxRecDepth 4096 in
theorem inputs : ∀ t : Fin 16, ∀ v ∈ machine.rows t, v.input=1 ∨ v.input=5 := by
  decide

theorem factor : machine.denom = 2^9*3^4 := by decide

theorem start : Reads machine 0 [5,5,5] 3 := by
  refine .cons (v:=1) (b:=2) (by decide) ?_
  refine .cons (v:=2) (b:=1) (by decide) ?_
  exact .cons (v:=3) (b:=2) (by decide) (.nil _)

theorem last : Reads machine 12 [1,1,1,1] 0 := by
  refine .cons (v:=13) (b:=1) (by decide) ?_
  refine .cons (v:=14) (b:=1) (by decide) ?_
  refine .cons (v:=15) (b:=2) (by decide) ?_
  exact .cons (v:=0) (b:=3) (by decide) (.nil _)

theorem more_flats (n : ℕ) : Reads machine 11 (List.replicate (n+5) 1) 0 := by
  rw [List.replicate_add]
  have lp : Reads machine 11 (List.replicate n 1) 11 :=
    Reads.loop (b:=1) (by decide) n
  exact lp.append (.cons (v:=12) (b:=2) (by decide) last)

theorem three_flats (n : ℕ) : Reads machine 3 (List.replicate (n+7) 1) 0 := by
  rw [show n+7=n+5+1+1 by omega,List.replicate_succ,List.replicate_succ]
  refine .cons (v:=4) (b:=2) (by decide) ?_
  refine .cons (v:=5) (b:=1) (by decide) ?_
  cases n with
  | zero => exact .cons (v:=12) (b:=7) (by decide) last
  | succ n =>
    rw [show n.succ+5=n+5+1 by omega,List.replicate_succ]
    exact .cons (v:=11) (b:=6) (by decide) (more_flats n)

theorem long_flats (n : ℕ) : Reads machine 6 (List.replicate (n+8) 1) 0 := by
  rw [show n+8=n+5+1+1+1 by omega,List.replicate_succ,List.replicate_succ,
    List.replicate_succ]
  refine .cons (v:=7) (b:=1) (by decide) ?_
  refine .cons (v:=8) (b:=2) (by decide) ?_
  refine .cons (v:=9) (b:=1) (by decide) ?_
  cases n with
  | zero => exact .cons (v:=12) (b:=4) (by decide) last
  | succ n =>
    rw [show n.succ+5=n+5+1 by omega,List.replicate_succ]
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
  ∃ t g : ℕ, ((t=3 ∧ 7≤g) ∨ (4≤t ∧ 8≤g)) ∧
    l = List.replicate t 5 ++ List.replicate g 1

theorem read (l : List ℕ) (p : Block l) : Reads machine 0 l 0 := by
  obtain ⟨t,g,v,rfl⟩ := p
  rcases v with ⟨rfl,h⟩ | ⟨a,h⟩
  · rw [show g=g-7+7 by omega]
    exact start.append (three_flats _)
  rw [show t=3+(t-4+1) by omega,show g=g-8+8 by omega,List.replicate_add 3]
  exact (start.append (more_fives _)).append (long_flats _)

variable {x e y f : Seq} {L : List Test}

theorem visitor (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (p : Concatenation Block e) : Available (Good 1) := by
  obtain ⟨q,f,w⟩ := p.run read
  exact valid.entry w hx u factor

theorem no_kept (m : Preferred chain L x e) (memb : chain ∈ L)
    (hy : Marks y f) (u : HasUnboundedOrbit (y 0))
    (j : keep (tests L) e f) (p : Concatenation Block f) : False := by
  obtain ⟨q,g,w⟩ := p.run read
  have t := retained m memb j (valid.entry w hy u factor)
  have a (i : ℕ) : f i=1 ∨ f i=5 := inputs _ _ (w i)
  apply Nat.zero_ne_one (t 0 1 ?_)
  intro n
  dsimp only
  rcases a (0+n) with z|z <;> rcases a (1+n) with v|v <;> rw [z,v] <;> decide

theorem no_tail (m : Preferred chain L x e) (memb : chain ∈ L) (i : ℕ) :
    ¬ Concatenation Block (fun n => e (i+n)) :=
  no_kept m memb (HLScopeCommon.shift m.min.marks i)
    (HLScopeCommon.unb_shift m.min.marks m.min.escapes i) (keep_tail _ _ i)

#print axioms valid
#print axioms inputs
#print axioms factor
#print axioms start
#print axioms last
#print axioms more_flats
#print axioms three_flats
#print axioms long_flats
#print axioms more_fives
#print axioms read
#print axioms visitor
#print axioms no_kept
#print axioms no_tail

end CollatzConjecture.HLRestartLong
