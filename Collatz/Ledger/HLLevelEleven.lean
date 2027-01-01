import Collatz.Ledger.HLFlatLevels

/-!
# Scale 11 with bounded or unbounded pauses

The level is 4 at (4,-5). Long runs reach this level and exit by a
unit input giving an output 2. The certificate uses the same words
and states as HLHighEleven.
-/

namespace CollatzConjecture.HLLevelEleven

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLFlatLevels
open HLHighLanguage (State)
open HLHighEleven (exits loops shorts Opening Block)
open HLRestartMachine (Concatenation)

variable {l t : List ℕ} {x m g e : Seq} {L : List Test} {K : ℕ}

def rank (v : State) : ℕ :=
  if v.2 = -5 then if v.1=4 then 4 else if v.1=5 then 5 else 1
  else if v.2=3 ∧ 5≤v.1 then 6
  else if v.2 ∈ ([15,31,63,127] : List ℤ) then 7
  else if v.2 ∈ ([49,73,153,217,345,441] : List ℤ) then 8
  else if v.2 ∈ ([-9,-11] : List ℤ) then 2
  else if v.2 ∈ ([-15,45] : List ℤ) then 3
  else if v=(2,1) ∨ v.2= -3 ∨ v.2=57 then 1
  else 0

def A : Level := ⟨4,8,rank⟩

abbrev Read := Steps A 11 1 500

local instance (v w : State) (d : ℕ) : Decidable (Edge A 11 1 500 v d w) := by
  unfold Edge HLHighLanguage.Edge HLFlatLevels.Rule
  infer_instance

private def Check (w : State) : State → List ℕ → List State → Prop
  | v, [], [] => v=w
  | v, i::is, u::us => Edge A 11 1 500 v i u ∧ Check w u is us
  | _, _, _ => False

private theorem checked {v w : State} (states : List State) (h : Check w v l states) :
    Read v l w := by
  induction l generalizing v states with
  | nil =>
    cases states with
    | nil =>
      simp only [Check] at h
      rw [h]
      exact .nil _
    | cons => simp [Check] at h
  | cons i l ih =>
    cases states with
    | nil => simp [Check] at h
    | cons u us =>
      rw [Check] at h
      exact .cons h.1 (ih _ h.2)


theorem exits_read (h : l ∈ exits) : Read (5,-5) ([1,1,1]++l) (1,3) := by
  simp only [exits, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked [(7,3),(9,63),(9,345),(1,3)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(5,3),(6,15),(6,49),(5,25),(1,3)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(6,3),(6,31),(6,73),(3,17),(1,3)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(7,63),(7,153),(3,9),(1,3)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(8,63),(9,217),(3,9),(1,3)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(8,3),(9,127),(9,441),(5,57),(1,3)]
    simp only [List.cons_append,List.nil_append,Check]
    decide


theorem loops_read (h : l ∈ loops) : Read (5,-5) ([1,1,1]++l) (4,-5) := by
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked [(7,3),(9,63),(10,345),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(5,3),(6,15),(6,49),(6,25),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(7,63),(7,153),(4,9),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(8,63),(9,217),(4,9),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(9,63),(9,345),(2,3),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(9,63),(10,345),(1,1),(2,-3),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide
  · apply checked [(7,3),(9,63),(10,345),(4,1),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check]
    decide


theorem shorts_read (h : l ∈ shorts) : Read (0,0) l (1,3) := by
  simp only [shorts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked [(1,-5),(2,-3),(7,-1),(7,57),(3,9),(1,3)]
    simp only [Check]
    decide
  · apply checked [(1,-5),(4,-3),(7,-1),(7,57),(3,9),(1,3)]
    simp only [Check]
    decide
  · apply checked [(1,-5),(5,-3),(7,3),(9,63),(9,345),(1,3)]
    simp only [Check]
    decide
  · apply checked [(2,-5),(6,-11),(6,5),(5,17),(3,9),(1,3)]
    simp only [Check]
    decide
  · apply checked [(2,-5),(8,-11),(10,53),(9,293),(9,345),(1,3)]
    simp only [Check]
    decide
  · apply checked [(3,-5),(3,-9),(9,-15),(7,57),(3,9),(1,3)]
    simp only [Check]
    decide
  · apply checked [(3,-5),(7,-9),(7,45),(9,63),(9,345),(1,3)]
    simp only [Check]
    decide

private theorem flat (n : ℕ) : Read (4,-5) (List.replicate (n+1) 1) (5,-5) := by
  rw [List.replicate_add]
  exact (Steps.loop (by decide) n).append
    (.cons (by decide) (.nil _))

private theorem first (n : ℕ) : Read (0,0) (List.replicate (n+1) 1) (5,-5) := by
  rcases n with _|n
  · exact .cons (by decide) (.nil _)
  rw [List.replicate_succ]
  exact .cons (v:=(4,-5)) (by decide) (flat n)

theorem opening (h : Opening t) : Read (0,0) t (5,-5) := by
  induction h with
  | start n => exact first n
  | again _ q n ih => exact (ih.append (loops_read q)).append (flat n)

theorem read (h : Block l) : Read (0,0) l (0,0) := by
  obtain ⟨v,E,q,rfl,u⟩ := h
  have a : Read (0,0) v (1,3) := by
    rcases u with s | ⟨p,t,m,w,rfl⟩
    · exact shorts_read s
    exact (opening m).append (exits_read w)
  refine a.append (.cons (v:=(0,0)) ?_ (.nil _))
  simp [Edge,HLHighLanguage.Edge,HLFlatLevels.Rule,A,rank]
  omega

theorem no_kept (h : Preferred (HLTwosPriority.test K) L m g)
    (mem : HLTwosPriority.test K ∈ L) (le : 2 ≤ K)
    (w : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (flag : ¬ Bounded e ∨ Long e) (c : Concatenation Block e) : False := by
  by_cases b : Bounded e
  · exact no_words (a:=11) (b:=1) h mem w hx u b (flag.resolve_left (not_not.mpr b))
      c (by decide) (by decide) (fun _ => read) (one_dvd _)
  exact (HLTwosPriority.survives h mem le hx u w).eleven b c

theorem no_tail (h : Preferred (HLTwosPriority.test K) L x e)
    (mem : HLTwosPriority.test K ∈ L) (le : 2 ≤ K)
    (i : ℕ) (flag : ¬ Bounded (drop e i) ∨ Long (drop e i)) :
    ¬ Concatenation Block (drop e i) :=
  no_kept h mem le (keep_tail _ _ i) (HLScopeCommon.shift h.min.marks i)
    (HLScopeCommon.unb_shift h.min.marks h.min.escapes i) flag

#print axioms exits_read
#print axioms loops_read
#print axioms shorts_read
#print axioms opening
#print axioms read
#print axioms no_kept
#print axioms no_tail

end CollatzConjecture.HLLevelEleven
