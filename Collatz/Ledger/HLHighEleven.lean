import Collatz.Ledger.HLHighLanguage

/-!
# Scale 11 across independent and unbounded pauses

Each long block has at least four initial ones, an exit such as
[9] or [4,4], then a completely free last pause of length at least 2.
Internal loops and short blocks can be mixed arbitrarily. The
unboundedness assumption is only on the entire stream.
-/

namespace CollatzConjecture.HLHighEleven

open HLScopeFilter HLScopeRange HLPriority HLRestartPrice HLBlockRestart
open HLGridBound HLPrimePacket HLHighLanguage
open HLRestartMachine (Concatenation)

variable {l t : List ℕ} {x m g e : Seq} {L : List Test}

abbrev Read := Steps 11 1 500

private def Check (w : State) : State → List ℕ → List State → Prop
  | v, [], [] => v=w
  | v, i::is, u::us => Edge 11 1 500 v i u ∧ Check w u is us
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

def exits : List (List ℕ) :=
  [[9],[3,5],[4,4],[6,3],[7,3],[5,6]]

theorem exits_read (h : l ∈ exits) : Read (5,-5) ([1,1,1]++l) (1,3) := by
  simp only [exits, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked [(7,3),(9,63),(9,345),(1,3)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(5,3),(6,15),(6,49),(5,25),(1,3)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(6,3),(6,31),(6,73),(3,17),(1,3)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(7,63),(7,153),(3,9),(1,3)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(8,63),(9,217),(3,9),(1,3)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(8,3),(9,127),(9,441),(5,57),(1,3)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide

def loops : List (List ℕ) :=
  [[11,2,1],[3,7,2,1],[6,5,2,1],[7,5,2,1],[9,1,2,1],[11,1,4,1],[11,3,2,1]]

theorem loops_read (h : l ∈ loops) : Read (5,-5) ([1,1,1]++l) (4,-5) := by
  simp only [loops, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked [(7,3),(9,63),(10,345),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(5,3),(6,15),(6,49),(6,25),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(7,63),(7,153),(4,9),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(8,63),(9,217),(4,9),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(9,63),(9,345),(2,3),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(9,63),(10,345),(1,1),(2,-3),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide
  · apply checked [(7,3),(9,63),(10,345),(4,1),(2,1),(2,-1),(4,-5)]
    simp only [List.cons_append,List.nil_append,Check, Edge]
    decide

def shorts : List (List ℕ) :=
  [[1,3,4,1,5,3],[1,3,2,1,5,3],[1,3,2,1,1,9],[1,1,2,2,3,3],[1,1,2,2,2,9],[1,1,1,3,5,3],[1,1,1,2,1,9]]

theorem shorts_read (h : l ∈ shorts) : Read (0,0) l (1,3) := by
  simp only [shorts, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply checked [(1,-5),(2,-3),(7,-1),(7,57),(3,9),(1,3)]
    simp only [Check, Edge]
    decide
  · apply checked [(1,-5),(4,-3),(7,-1),(7,57),(3,9),(1,3)]
    simp only [Check, Edge]
    decide
  · apply checked [(1,-5),(5,-3),(7,3),(9,63),(9,345),(1,3)]
    simp only [Check, Edge]
    decide
  · apply checked [(2,-5),(6,-11),(6,5),(5,17),(3,9),(1,3)]
    simp only [Check, Edge]
    decide
  · apply checked [(2,-5),(8,-11),(10,53),(9,293),(9,345),(1,3)]
    simp only [Check, Edge]
    decide
  · apply checked [(3,-5),(3,-9),(9,-15),(7,57),(3,9),(1,3)]
    simp only [Check, Edge]
    decide
  · apply checked [(3,-5),(7,-9),(7,45),(9,63),(9,345),(1,3)]
    simp only [Check, Edge]
    decide

private theorem flat (n : ℕ) : Read (4,-5) (List.replicate (n+1) 1) (5,-5) := by
  rw [List.replicate_add]
  exact (Steps.loop (by unfold Edge; decide) n).append
    (.cons (by unfold Edge; decide) (.nil _))

private theorem first (n : ℕ) : Read (0,0) (List.replicate (n+1) 1) (5,-5) := by
  rcases n with _|n
  · exact .cons (by unfold Edge; decide) (.nil _)
  rw [List.replicate_succ]
  exact .cons (v:=(4,-5)) (by unfold Edge; decide) (flat n)

/-- Each optional loop can be followed by any positive number of ones. -/
inductive Opening : List ℕ → Prop where
  | start (n : ℕ) : Opening (List.replicate (n+1) 1)
  | again {l u : List ℕ} (p : Opening l) (q : u ∈ loops) (n : ℕ) :
      Opening (l ++ ([1,1,1]++u) ++ List.replicate (n+1) 1)

theorem Opening.read (h : Opening t) : Read (0,0) t (5,-5) := by
  induction h with
  | start n => exact first n
  | again _ q n ih => exact (ih.append (loops_read q)).append (flat n)

def Block (v : List ℕ) : Prop :=
  ∃ l E, 2≤E ∧ v=l++[E] ∧ (l ∈ shorts ∨
    ∃ p t, Opening p ∧ t ∈ exits ∧ l=p++([1,1,1]++t))

theorem basic {E : ℕ} (n : ℕ) (q : t ∈ exits) (h : 2≤E) :
    Block (List.replicate (n+4) 1 ++ t ++ [E]) := by
  refine ⟨_,E,h,rfl,Or.inr ⟨_,t,.start n,q,?_⟩⟩
  rw [show n+4=(n+1)+3 by omega,List.replicate_add,List.append_assoc]
  rfl

theorem read (h : Block l) : Read (0,0) l (0,0) := by
  obtain ⟨v,E,q,rfl,u⟩ := h
  have a : Read (0,0) v (1,3) := by
    rcases u with s | ⟨p,t,m,w,rfl⟩
    · exact shorts_read s
    exact m.read.append (exits_read w)
  refine a.append (.cons (v:=(0,0)) ?_ (.nil _))
  simp [Edge]
  omega

theorem no_kept (m₀ : Preferred HLHighFollow.test L m g) (mem : HLHighFollow.test ∈ L)
    (v : keep (tests L) g e) (hx : Marks x e) (u : HasUnboundedOrbit (x 0))
    (un : ¬Bounded e) (h : Concatenation Block e) : False :=
  HLHighLanguage.no_kept (a:=11) (b:=1) m₀ mem v hx u un h (by decide) (by decide)
    (by decide) (fun _ => read) (one_dvd _)

theorem no_tail (m₀ : Preferred HLHighFollow.test L x e) (mem : HLHighFollow.test ∈ L)
    (i : ℕ) (un : ¬Bounded (drop e i)) (h : Concatenation Block (drop e i)) : False :=
  no_kept m₀ mem (keep_tail _ _ i) (HLScopeCommon.shift m₀.min.marks i)
    (HLScopeCommon.unb_shift m₀.min.marks m₀.min.escapes i) un h

#print axioms basic
#print axioms read
#print axioms no_kept
#print axioms no_tail

end CollatzConjecture.HLHighEleven
