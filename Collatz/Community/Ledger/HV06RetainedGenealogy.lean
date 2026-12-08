import Collatz.Community.Ledger.HV06ActualPackets
import Collatz.Community.Ledger.HV06MixedClockBands

/-!
# Actual retained-run genealogy for HV06

Supporting the existing HV06 parent m-4d5251f32f34. All word coarsening
preserves literal full words. The external rational Subspace Theorem is
an explicit hypothesis of the asymptotic consumer.
-/

namespace CollatzConjecture.HV06RetainedGenealogy

open Finset Filter Function
open scoped Topology
open EqualSlopeSkeleton FirstHitOddWords HV06ActualPackets

set_option maxHeartbeats 2500000

/-- One literal shared run followed by one ordinary paid column (or padding). -/
structure Cell where
  common : List ℕ
  leftPaid : Option ℕ
  rightPaid : Option ℕ
  deriving DecidableEq

def Cell.leftWord (c : Cell) : List ℕ := c.common++c.leftPaid.toList
def Cell.rightWord (c : Cell) : List ℕ := c.common++c.rightPaid.toList
def Cell.empty : Cell := ⟨[],none,none⟩

/-- Coarsened literal words: an arbitrary bridge before every retained run,
plus the actual trailing words. The leading bridge need not have equal slope. -/
inductive Tree where
  | terminal (leftTail rightTail : List ℕ)
  | node (leftBridge rightBridge common : List ℕ) (tail : Tree)
  deriving DecidableEq

namespace Tree

def leftWord : Tree → List ℕ
  | .terminal u _ => u
  | .node u _ w t => u++(w++t.leftWord)

def rightWord : Tree → List ℕ
  | .terminal _ v => v
  | .node _ v w t => v++(w++t.rightWord)

def leftBudget : Tree → ℕ
  | .terminal u _ => u.sum
  | .node u _ _ t => u.sum+t.leftBudget

def rightBudget : Tree → ℕ
  | .terminal _ v => v.sum
  | .node _ v _ t => v.sum+t.rightBudget

def runSum : Tree → ℕ
  | .terminal _ _ => 0
  | .node _ _ w t => w.sum+t.runSum

def runCount : Tree → ℕ
  | .terminal _ _ => 0
  | .node _ _ _ t => 1+t.runCount

def AllRuns (P : List ℕ → Prop) : Tree → Prop
  | .terminal _ _ => True
  | .node _ _ w t => P w ∧ t.AllRuns P

def prepend (u v : List ℕ) : Tree → Tree
  | .terminal a b => .terminal (u++a) (v++b)
  | .node a b w t => .node (u++a) (v++b) w t

@[simp] theorem prepend_left (u v : List ℕ) (t : Tree) :
    (t.prepend u v).leftWord = u++t.leftWord := by
  cases t <;> simp [prepend,leftWord,List.append_assoc]

@[simp] theorem prepend_right (u v : List ℕ) (t : Tree) :
    (t.prepend u v).rightWord = v++t.rightWord := by
  cases t <;> simp [prepend,rightWord,List.append_assoc]

@[simp] theorem prepend_leftBudget (u v : List ℕ) (t : Tree) :
    (t.prepend u v).leftBudget = u.sum+t.leftBudget := by
  cases t <;> simp [prepend,leftBudget,List.sum_append,Nat.add_assoc]

@[simp] theorem prepend_rightBudget (u v : List ℕ) (t : Tree) :
    (t.prepend u v).rightBudget = v.sum+t.rightBudget := by
  cases t <;> simp [prepend,rightBudget,List.sum_append,Nat.add_assoc]

@[simp] theorem prepend_runSum (u v : List ℕ) (t : Tree) :
    (t.prepend u v).runSum = t.runSum := by cases t <;> rfl

@[simp] theorem prepend_runCount (u v : List ℕ) (t : Tree) :
    (t.prepend u v).runCount = t.runCount := by cases t <;> rfl

@[simp] theorem prepend_allRuns (P : List ℕ → Prop) (u v : List ℕ) (t : Tree) :
    (t.prepend u v).AllRuns P ↔ t.AllRuns P := by cases t <;> rfl

theorem left_time (t : Tree) : t.leftWord.sum = t.runSum+t.leftBudget := by
  induction t with
  | terminal u v => simp [leftWord,runSum,leftBudget]
  | node u v w t ih => simp [leftWord,runSum,leftBudget,ih,List.sum_append]; omega

theorem right_time (t : Tree) : t.rightWord.sum = t.runSum+t.rightBudget := by
  induction t with
  | terminal u v => simp [rightWord,runSum,rightBudget]
  | node u v w t ih => simp [rightWord,runSum,rightBudget,ih,List.sum_append]; omega

theorem AllRuns.mono {t : Tree} {P Q : List ℕ → Prop} (h : t.AllRuns P)
    (hPQ : ∀ w, P w → Q w) : t.AllRuns Q := by
  induction t with
  | terminal u v => trivial
  | node u v w t ih => exact ⟨hPQ w h.1,ih h.2⟩

end Tree

/-- Discarded shared runs are merged into the literal surrounding bridge.
Every paid column remains in its original order, including trailing columns. -/
def coarsen : List (Bool × Cell) → Tree
  | [] => .terminal [] []
  | (keep,c)::cs =>
    if keep then .node [] [] c.common
      ((coarsen cs).prepend c.leftPaid.toList c.rightPaid.toList)
    else (coarsen cs).prepend c.leftWord c.rightWord

theorem coarsen_left (cs : List (Bool × Cell)) :
    (coarsen cs).leftWord = cs.flatMap (fun a => a.2.leftWord) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k <;> simp [coarsen,Tree.leftWord,ih,Cell.leftWord,List.append_assoc]

theorem coarsen_right (cs : List (Bool × Cell)) :
    (coarsen cs).rightWord = cs.flatMap (fun a => a.2.rightWord) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k <;> simp [coarsen,Tree.rightWord,ih,Cell.rightWord,List.append_assoc]

theorem coarsen_leftBudget (cs : List (Bool × Cell)) :
    (coarsen cs).leftBudget =
      (cs.map (fun a => (if a.1 then 0 else a.2.common.sum)+a.2.leftPaid.toList.sum)).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k <;> simp [coarsen,Tree.leftBudget,ih,Cell.leftWord,List.sum_append,Nat.add_assoc]

theorem coarsen_rightBudget (cs : List (Bool × Cell)) :
    (coarsen cs).rightBudget =
      (cs.map (fun a => (if a.1 then 0 else a.2.common.sum)+a.2.rightPaid.toList.sum)).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k <;> simp [coarsen,Tree.rightBudget,ih,Cell.rightWord,List.sum_append,Nat.add_assoc]

theorem coarsen_runSum (cs : List (Bool × Cell)) :
    (coarsen cs).runSum = (cs.map (fun a => if a.1 then a.2.common.sum else 0)).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k <;> simp [coarsen,Tree.runSum,ih]

theorem coarsen_runCount (cs : List (Bool × Cell)) :
    (coarsen cs).runCount = (cs.map (fun a => if a.1 then 1 else 0)).sum := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k <;> simp [coarsen,Tree.runCount,ih]

theorem coarsen_allRuns {cs : List (Bool × Cell)} {P : List ℕ → Prop}
    (h : ∀ a ∈ cs, a.1 = true → P a.2.common) : (coarsen cs).AllRuns P := by
  induction cs with
  | nil => trivial
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    have ht := ih (fun a ha => h a (by simp [ha]))
    cases k <;> simp only [coarsen, Bool.false_eq_true, ↓reduceIte,
      Tree.prepend_allRuns, Tree.AllRuns]
    · exact ht
    · exact ⟨h ⟨true,c⟩ (by simp) rfl, ht⟩

def Cell.cost (c : Cell) : ℕ := if c.leftPaid.isSome || c.rightPaid.isSome then 1 else 0
def cellsCost (cs : List Cell) : ℕ := (cs.map Cell.cost).sum

/-- A literal ordinary-edit certificate written as common-word/paid-column
cells. It retains the full words and the exact paid-column budget. -/
structure Splice (u v : List ℕ) where
  cells : List Cell
  left_eq : cells.flatMap Cell.leftWord = u
  right_eq : cells.flatMap Cell.rightWord = v

namespace Splice

def cost {u v : List ℕ} (c : Splice u v) : ℕ := cellsCost c.cells

def empty : Splice [] [] := ⟨[],rfl,rfl⟩

def ofCell (c : Cell) : Splice c.leftWord c.rightWord :=
  ⟨[c],by simp,by simp⟩

def common (w : List ℕ) : Splice w w :=
  ⟨[⟨w,none,none⟩],by simp [Cell.leftWord],by simp [Cell.rightWord]⟩

def paid (c : Cell) : Splice c.leftPaid.toList c.rightPaid.toList :=
  ⟨[⟨[],c.leftPaid,c.rightPaid⟩],by simp [Cell.leftWord],by simp [Cell.rightWord]⟩

def append {u v p q : List ℕ} (c : Splice u v) (d : Splice p q) :
    Splice (u++p) (v++q) :=
  ⟨c.cells++d.cells,by simp [c.left_eq,d.left_eq],by simp [c.right_eq,d.right_eq]⟩

@[simp] theorem empty_cost : empty.cost = 0 := rfl
@[simp] theorem cell_cost (c : Cell) : (ofCell c).cost = c.cost := by simp [cost,cellsCost,ofCell]
@[simp] theorem common_cost (w : List ℕ) : (common w).cost = 0 := rfl
@[simp] theorem paid_cost (c : Cell) : (paid c).cost = c.cost := by simp [cost,cellsCost,paid,Cell.cost]
@[simp] theorem append_cost {u v p q : List ℕ} (c : Splice u v) (d : Splice p q) :
    (c.append d).cost = c.cost+d.cost := by simp [cost,cellsCost,append]

end Splice

namespace Tree

/-- Every coarsened bridge has a literal cost certificate; the sum of all
these costs, including leading and trailing words, stays within K. -/
def Scripted : Tree → ℕ → Prop
  | .terminal u v,K => ∃ c : Splice u v, c.cost ≤ K
  | .node u v _ t,K => ∃ c : Splice u v, ∃ k, c.cost+k ≤ K ∧ t.Scripted k

theorem Scripted.mono {t : Tree} {k K : ℕ} (h : t.Scripted k) (hk : k ≤ K) :
    t.Scripted K := by
  cases t with
  | terminal u v => obtain ⟨c,hc⟩ := h; exact ⟨c,hc.trans hk⟩
  | node u v w t => obtain ⟨c,l,hc,ht⟩ := h; exact ⟨c,l,hc.trans hk,ht⟩

theorem Scripted.certificate {t : Tree} {K : ℕ} (h : t.Scripted K) :
    ∃ c : Splice t.leftWord t.rightWord, c.cost ≤ K := by
  induction t generalizing K with
  | terminal u v => exact h
  | node u v w t ih =>
    change ∃ c : Splice (u++(w++t.leftWord)) (v++(w++t.rightWord)), c.cost ≤ K
    obtain ⟨c,k,hc,ht⟩ := h
    obtain ⟨d,hd⟩ := ih ht
    refine ⟨c.append ((Splice.common w).append d),?_⟩
    simp only [Splice.append_cost,Splice.common_cost,zero_add]
    omega

theorem Scripted.prepend {t : Tree} {K : ℕ} (h : t.Scripted K)
    {u v : List ℕ} (c : Splice u v) : (t.prepend u v).Scripted (c.cost+K) := by
  cases t with
  | terminal a b =>
    obtain ⟨d,hd⟩ := h
    exact ⟨c.append d,by simp only [Splice.append_cost]; omega⟩
  | node a b w t =>
    obtain ⟨d,k,hd,ht⟩ := h
    exact ⟨c.append d,k,by simp only [Splice.append_cost]; omega,ht⟩

end Tree

theorem coarsen_scripted (cs : List (Bool × Cell)) :
    (coarsen cs).Scripted (cellsCost (cs.map Prod.snd)) := by
  induction cs with
  | nil => exact ⟨Splice.empty,by simp [cellsCost]⟩
  | cons a cs ih =>
    rcases a with ⟨k,c⟩
    cases k with
    | false =>
      simpa only [coarsen, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        cellsCost,List.map_cons,List.sum_cons,Splice.cell_cost] using
        ih.prepend (Splice.ofCell c)
    | true =>
      refine ⟨Splice.empty,c.cost+cellsCost (cs.map Prod.snd),?_,?_⟩
      · simp [cellsCost]
      · simpa only [Splice.paid_cost] using ih.prepend (Splice.paid c)

/-- The excluded event is an ACTUAL five-piece witness with literal cost
certificates. Arbitrary decompositions without those certificates are not excluded. -/
def NoShortWitness (K : ℕ) (H : ℝ) (u v : List ℕ) : Prop :=
  ∀ (p p' A U V B t t' : List ℕ)
    (cp : Splice p p') (cU : Splice U V) (ct : Splice t t'),
    cp.cost+cU.cost+ct.cost ≤ K →
    u = p++A++U++B++t → v = p'++A++V++B++t' →
    100*H ≤ (A.sum:ℝ) → 100*H ≤ (B.sum:ℝ) → (U.sum:ℝ) ≤ B.sum/10 →
    U.sum=V.sum ∧ U.length=V.length

theorem NoShortWitness.suffix {K k : ℕ} {H : ℝ} {p p' u v : List ℕ}
    (h : NoShortWitness K H (p++u) (p'++v))
    (c : Splice p p') (hc : c.cost+k ≤ K) : NoShortWitness k H u v := by
  intro a a' A U V B t t' ca cU ct hcost hl hr hA hB hshort
  apply h (p++a) (p'++a') A U V B t t' (c.append ca) cU ct
  · simp only [Splice.append_cost]; omega
  · simp only [hl,List.append_assoc]
  · simp only [hr,List.append_assoc]
  · exact hA
  · exact hB
  · exact hshort

/-- The segment between the first and last retained runs. Its leading and
trailing discarded words have been trimmed, but every internal bridge is literal. -/
inductive Segment where
  | last (common : List ℕ)
  | step (common leftBridge rightBridge : List ℕ) (tail : Segment)

namespace Segment

def leftWord : Segment → List ℕ
  | .last w => w
  | .step w u _ t => w++u++t.leftWord
def rightWord : Segment → List ℕ
  | .last w => w
  | .step w _ v t => w++v++t.rightWord
def finalWord : Segment → List ℕ
  | .last w => w
  | .step _ _ _ t => t.finalWord
def beforeLeft : Segment → List ℕ
  | .last _ => []
  | .step w u _ t => w++u++t.beforeLeft
def beforeRight : Segment → List ℕ
  | .last _ => []
  | .step w _ v t => w++v++t.beforeRight
def core : Segment → List Block
  | .last _ => []
  | .step w u v t => .shared w.sum w.length :: .bridge u v :: t.core
def runSum : Segment → ℕ
  | .last w => w.sum
  | .step w _ _ t => w.sum+t.runSum
def bridgeTime : Segment → ℕ
  | .last _ => 0
  | .step _ u _ t => u.sum+t.bridgeTime
def bridges : Segment → ℕ
  | .last _ => 0
  | .step _ _ _ t => 1+t.bridges
def EqualSlopes : Segment → Prop
  | .last _ => True
  | .step _ u v t => (u.sum=v.sum ∧ u.length=v.length) ∧ t.EqualSlopes
def AllRuns (P : List ℕ → Prop) : Segment → Prop
  | .last w => P w
  | .step w _ _ t => P w ∧ t.AllRuns P

theorem left_split (t : Segment) : t.leftWord = t.beforeLeft++t.finalWord := by
  induction t with
  | last w => rfl
  | step w u v t ih => simp only [leftWord,beforeLeft,finalWord,ih,List.append_assoc]

theorem right_split (t : Segment) : t.rightWord = t.beforeRight++t.finalWord := by
  induction t with
  | last w => rfl
  | step w u v t ih => simp only [rightWord,beforeRight,finalWord,ih,List.append_assoc]

theorem left_time (t : Segment) : t.leftWord.sum = t.runSum+t.bridgeTime := by
  induction t with
  | last w => simp [leftWord,runSum,bridgeTime]
  | step w u v t ih => simp [leftWord,runSum,bridgeTime,ih,List.sum_append]; omega

theorem core_bridgeTime (t : Segment) : bridgeClock t.core = t.bridgeTime := by
  induction t with
  | last w => rfl
  | step w u v t ih => simp [core,bridgeClock,blockBridgeClock,bridgeTime] at *; omega

theorem core_bridgeCount (t : Segment) : bridgeCount t.core = t.bridges := by
  induction t with
  | last w => rfl
  | step w u v t ih => simp [core,bridgeCount,blockBridgeCount,bridges] at *; omega

theorem final_mem {t : Segment} {P : List ℕ → Prop} (h : t.AllRuns P) : P t.finalWord := by
  induction t with
  | last w => exact h
  | step w u v t ih => exact ih h.2

theorem core_fits {t : Segment} (h : t.EqualSlopes) :
    EqualSlopeSkeleton.Fits t.core t.beforeLeft t.beforeRight := by
  induction t with
  | last w => exact .nil
  | step w u v t ih =>
    simpa only [core,beforeLeft,beforeRight,List.append_assoc] using
      EqualSlopeSkeleton.Fits.cons (Block.Fits.shared w)
        (EqualSlopeSkeleton.Fits.cons (Block.Fits.bridge u v h.1.1 h.1.2) (ih h.2))

/-- Prefix construction from the actual trimmed words. No monomial identity,
height estimate, or nonzero boundary difference is supplied. -/
def toPrefix {x y : ℕ} (t : Segment) (h : t.EqualSlopes) (tailL tailR : List ℕ)
    (hl : FirstHitWord 13 x (t.leftWord++tailL))
    (hr : FirstHitWord 53 y (t.rightWord++tailR)) : Prefix x y where
  core := t.core
  shared := t.finalWord
  left := t.beforeLeft
  right := t.beforeRight
  leftTail := tailL
  rightTail := tailR
  fits := t.core_fits h
  leftHit := by simpa only [← t.left_split] using hl
  rightHit := by simpa only [← t.right_split] using hr

theorem toPrefix_clock {x y : ℕ} (t : Segment) (h : t.EqualSlopes) (tl tr : List ℕ)
    (hl : FirstHitWord 13 x (t.leftWord++tl))
    (hr : FirstHitWord 53 y (t.rightWord++tr)) :
    duration (t.toPrefix h tl tr hl hr).blocks = t.leftWord.sum := by
  have hf := (t.toPrefix h tl tr hl hr).fits_blocks.invariants.1
  simpa only [toPrefix,Prefix.leftWord,← t.left_split] using hf.symm

end Segment

namespace Tree

def trailingLeft : Tree → List ℕ
  | .terminal u _ => u
  | .node _ _ _ t => t.trailingLeft
def trailingRight : Tree → List ℕ
  | .terminal _ v => v
  | .node _ _ _ t => t.trailingRight

def after (w : List ℕ) : Tree → Segment
  | .terminal _ _ => .last w
  | .node u v w' t => .step w u v (t.after w')

theorem after_left (t : Tree) (w : List ℕ) :
    w++t.leftWord = (t.after w).leftWord++t.trailingLeft := by
  induction t generalizing w with
  | terminal u v => rfl
  | node u v w' t ih =>
    simp only [after,Segment.leftWord,leftWord,trailingLeft,List.append_assoc]
    rw [ih]

theorem after_right (t : Tree) (w : List ℕ) :
    w++t.rightWord = (t.after w).rightWord++t.trailingRight := by
  induction t generalizing w with
  | terminal u v => rfl
  | node u v w' t ih =>
    simp only [after,Segment.rightWord,rightWord,trailingRight,List.append_assoc]
    rw [ih]

theorem after_runSum (t : Tree) (w : List ℕ) : (t.after w).runSum = w.sum+t.runSum := by
  induction t generalizing w with
  | terminal u v => simp [after,Segment.runSum,runSum]
  | node u v w' t ih => simp [after,Segment.runSum,runSum,ih]

theorem after_bridgeTime (t : Tree) (w : List ℕ) :
    (t.after w).bridgeTime ≤ t.leftBudget := by
  induction t generalizing w with
  | terminal u v => simp [after,Segment.bridgeTime,leftBudget]
  | node u v w' t ih => exact Nat.add_le_add_left (ih w') u.sum

theorem after_bridges (t : Tree) (w : List ℕ) : (t.after w).bridges = t.runCount := by
  induction t generalizing w with
  | terminal u v => rfl
  | node u v w' t ih => simp [after,Segment.bridges,runCount,ih]

theorem after_allRuns {t : Tree} {w : List ℕ} {P : List ℕ → Prop}
    (hw : P w) (h : t.AllRuns P) : (t.after w).AllRuns P := by
  induction t generalizing w with
  | terminal u v => exact hw
  | node u v w' t ih => exact ⟨hw,ih h.1 h.2⟩

/-- Every actual intervening bridge has equal slope once its two retained
flanks are long and the entire omitted budget is relatively short. The
cost certificates are propagated through every recursive witness. -/
theorem good_after {t : Tree} {w : List ℕ} {K B : ℕ} {H : ℝ}
    (hn : NoShortWitness K H (w++t.leftWord) (w++t.rightWord))
    (hs : t.Scripted K) (hw : 100*H ≤ (w.sum:ℝ))
    (ht : t.AllRuns (fun a => 100*H ≤ (a.sum:ℝ) ∧ 10*(B:ℝ) ≤ a.sum))
    (hb : t.leftBudget ≤ B) : (t.after w).EqualSlopes := by
  induction t generalizing w K with
  | terminal u v => trivial
  | node u v w' t ih =>
    obtain ⟨c,k,hc,hs'⟩ := hs
    obtain ⟨ct,hct⟩ := hs'.certificate
    have hu : (u.sum:ℝ) ≤ B := by exact_mod_cast (show u.sum ≤ B by
      change u.sum+t.leftBudget ≤ B at hb
      omega)
    have heq : u.sum=v.sum ∧ u.length=v.length := by
      apply hn [] [] w u v w' t.leftWord t.rightWord Splice.empty c ct
      · simp only [Splice.empty_cost,zero_add]; omega
      · simp [leftWord,List.append_assoc]
      · simp [rightWord,List.append_assoc]
      · exact hw
      · exact ht.1.1
      · linarith [ht.1.2]
    have hn' : NoShortWitness K H ((w++u)++(w'++t.leftWord))
        ((w++v)++(w'++t.rightWord)) := by
      simpa only [leftWord,rightWord,List.append_assoc] using hn
    have hnext := hn'.suffix ((Splice.common w).append c)
      (by simpa only [Splice.append_cost,Splice.common_cost,zero_add] using hc)
    refine ⟨heq,ih hnext hs' ht.1.1 ht.2 ?_⟩
    change u.sum+t.leftBudget ≤ B at hb
    omega

end Tree

theorem shortcut_le_twice (x : ℕ) : shortcutStep x ≤ 2*x := by
  by_cases hx : Even x
  · simp only [shortcutStep,ite_eq_left hx]
    omega
  · rw [shortcutStep,ite_eq_right hx]
    rw [Nat.even_iff] at hx
    omega

theorem iterate_le_pow (t x : ℕ) : shortcutStep^[t] x ≤ 2^t*x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply']
    exact (shortcut_le_twice _).trans (by rw [pow_succ]; nlinarith)

/-- The finite actual genealogy supplied by trimming a literal coarsened tree. -/
structure ActualTrimmed (t : Tree) (x y : ℕ) where
  sourceLeft : ℕ
  sourceRight : ℕ
  packet : Prefix sourceLeft sourceRight
  source_left_le : sourceLeft ≤ 2^t.leftBudget*x
  source_right_le : sourceRight ≤ 2^t.rightBudget*y
  clock_ge : t.runSum ≤ duration packet.blocks
  clock_le : duration packet.blocks ≤ t.leftWord.sum
  bridge_clock : bridgeClock packet.blocks ≤ t.leftBudget
  bridge_count : bridgeCount packet.blocks ≤ t.runCount
  final_run : ∀ R : List ℕ → Prop, t.AllRuns R → R packet.shared

theorem ActualTrimmed.input_bound {t : Tree} {x y O : ℕ} (a : ActualTrimmed t x y)
    {H e E : ℝ} (hx : (x:ℝ) ≤ Real.exp (H+e)) (hy : (y:ℝ) ≤ Real.exp (H+e))
    (hL : t.leftBudget ≤ O) (hR : t.rightBudget ≤ O)
    (hE : e+(O:ℝ)*Real.log 2 ≤ E) :
    |(((a.sourceLeft:ℤ)-a.sourceRight:ℤ):ℝ)| ≤ Real.exp (H+E) := by
  have hpow : (2:ℝ)^O = Real.exp ((O:ℝ)*Real.log 2) := by
    simpa only [Nat.cast_ofNat] using HV06Subspace.pow_eq_exp 2 O (by decide)
  have hl : (a.sourceLeft:ℝ) ≤ Real.exp (H+E) := by
    calc
      _ ≤ (2:ℝ)^t.leftBudget*x := by exact_mod_cast a.source_left_le
      _ ≤ (2:ℝ)^O*Real.exp (H+e) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hL) hx (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp ((O:ℝ)*Real.log 2+(H+e)) := by rw [hpow,← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hr : (a.sourceRight:ℝ) ≤ Real.exp (H+E) := by
    calc
      _ ≤ (2:ℝ)^t.rightBudget*y := by exact_mod_cast a.source_right_le
      _ ≤ (2:ℝ)^O*Real.exp (H+e) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hR) hy (Nat.cast_nonneg _) (by positivity)
      _ = Real.exp ((O:ℝ)*Real.log 2+(H+e)) := by rw [hpow,← Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  simp only [Int.cast_sub,Int.cast_natCast]
  have h0L : (0:ℝ) ≤ a.sourceLeft := Nat.cast_nonneg _
  have h0R : (0:ℝ) ≤ a.sourceRight := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Actual first-hit paths and absence of an affordable qualifying unequal
witness construct the trimmed packet. No raw packet identities are inputs. -/
noncomputable def Tree.actualTrimmed (t : Tree) {x y K B : ℕ} {H : ℝ}
    (nonempty : 0 < t.runCount) (scripted : t.Scripted K)
    (noWitness : NoShortWitness K H t.leftWord t.rightWord)
    (long : t.AllRuns (fun a => 100*H ≤ (a.sum:ℝ) ∧ 10*(B:ℝ) ≤ a.sum))
    (budget : t.leftBudget ≤ B) (futureL futureR : List ℕ)
    (leftHit : FirstHitWord 13 x (t.leftWord++futureL))
    (rightHit : FirstHitWord 53 y (t.rightWord++futureR)) : ActualTrimmed t x y := by
  cases t with
  | terminal u v => simp [Tree.runCount] at nonempty
  | node p p' w t =>
    have hg : (t.after w).EqualSlopes := by
      obtain ⟨c,k,hc,hs⟩ := scripted
      have hn := noWitness.suffix c hc
      have hb : t.leftBudget ≤ B := by change p.sum+t.leftBudget ≤ B at budget; omega
      exact Tree.good_after hn hs long.1.1 long.2 hb
    let a := t.after w
    have hl : FirstHitWord 13 (endpoint p x) (a.leftWord++(t.trailingLeft++futureL)) := by
      have hh := firstHit_suffix (u:=p) (v:=(w++t.leftWord)++futureL)
        (by simpa only [Tree.leftWord,List.append_assoc] using leftHit)
      simpa only [a,← List.append_assoc,← t.after_left w] using hh
    have hr : FirstHitWord 53 (endpoint p' y) (a.rightWord++(t.trailingRight++futureR)) := by
      have hh := firstHit_suffix (u:=p') (v:=(w++t.rightWord)++futureR)
        (by simpa only [Tree.rightWord,List.append_assoc] using rightHit)
      simpa only [a,← List.append_assoc,← t.after_right w] using hh
    let P := a.toPrefix hg (t.trailingLeft++futureL) (t.trailingRight++futureR) hl hr
    have hclock : duration P.blocks = a.leftWord.sum :=
      a.toPrefix_clock hg _ _ hl hr
    have hbridge : bridgeClock P.blocks = a.bridgeTime := by
      change bridgeClock (a.core++[.shared a.finalWord.sum a.finalWord.length]) = a.bridgeTime
      simpa only [bridgeClock,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,blockBridgeClock,add_zero] using a.core_bridgeTime
    have hcount : bridgeCount P.blocks = a.bridges := by
      change bridgeCount (a.core++[.shared a.finalWord.sum a.finalWord.length]) = a.bridges
      simpa only [bridgeCount,List.map_append,List.sum_append,List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,blockBridgeCount,add_zero] using a.core_bridgeCount
    refine {
      sourceLeft := endpoint p x
      sourceRight := endpoint p' y
      packet := P
      source_left_le := ?_
      source_right_le := ?_
      clock_ge := ?_
      clock_le := ?_
      bridge_clock := ?_
      bridge_count := ?_
      final_run := ?_
    }
    · exact (iterate_le_pow p.sum x).trans (Nat.mul_le_mul_right x
        (Nat.pow_le_pow_right (by decide) (by simp [Tree.leftBudget])))
    · exact (iterate_le_pow p'.sum y).trans (Nat.mul_le_mul_right y
        (Nat.pow_le_pow_right (by decide) (by simp [Tree.rightBudget])))
    · rw [hclock,a.left_time,Tree.runSum,show a.runSum = w.sum+t.runSum from t.after_runSum w]
      omega
    · rw [hclock]
      have he := congrArg List.sum (t.after_left w)
      simp only [List.sum_append] at he
      simp only [Tree.leftWord,List.sum_append]
      dsimp only [a]
      omega
    · rw [hbridge]
      exact (t.after_bridgeTime w).trans (by simp [Tree.leftBudget])
    · rw [hcount]
      simp only [a,Tree.after_bridges,Tree.runCount]
      omega
    · intro R hR
      exact Segment.final_mem (Tree.after_allRuns hR.1 hR.2)

/-- Direct last-retained-run consumer. All raw packet equations and
coefficient/height bounds come from actual prefixes; the Subspace Theorem
is the only Diophantine hypothesis. -/
theorem actual_prefix_clock_bound (hST : HV06Subspace.RationalSubspaceInput)
    {d : ℕ} {x y : ℕ → ℕ} (P : (n : ℕ) → Prefix (x n) (y n))
    (H E : ℕ → ℝ) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ)
    (hgrow : Tendsto H atTop atTop)
    (hsmall : ∀ z : ℝ, 0 < z → ∀ᶠ n in atTop, E n ≤ z*H n)
    (hE : ∀ᶠ n in atTop, 0 ≤ E n)
    (hinput : ∀ᶠ n in atTop, |(((x n:ℤ)-y n:ℤ):ℝ)| ≤ Real.exp (H n+E n))
    (hB : ∀ᶠ n in atTop, (bridgeClock (P n).blocks:ℝ)*Real.log 6 ≤ E n)
    (hcount : ∀ n, bridgeCount (P n).blocks ≤ d)
    (hT : ∀ᶠ n in atTop, (duration (P n).blocks:ℝ) ≤ A*H n)
    (hlast : ∀ᶠ n in atTop, δ*H n ≤ ((P n).shared.sum:ℝ)*Real.log 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (duration (P n).blocks:ℝ)*Real.log 2 < (1+ε)*H n := by
  have hH : ∀ᶠ n in atTop, 0 ≤ H n := (hgrow.eventually_ge_atTop 0)
  have hd : ∀ᶠ n in atTop, Real.log (d+2:ℕ) ≤ H n := hgrow.eventually_ge_atTop _
  have hK : 0 < A*Real.log 6+3 := by
    have := mul_nonneg hA (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 6))
    linarith
  apply HV06Subspace.monomial_clock_bound hST (range (d+1))
    (fun n => (P n).point) (fun n => (x n:ℤ)-y n) (fun n => (P n).output)
    (fun n => odds (P n).blocks) (fun n => duration (P n).blocks)
    (fun n i => (padded (P n).blocks (i-1)).prefixClock)
    (fun n i => (padded (P n).blocks (i-1)).suffixOdds)
    (fun n i => (padded (P n).blocks (i-1)).coeff) H E hδ hK
  · intro n; exact (P n).output_ne
  · intro n; simp [Prefix.point]
  · intro n i _ hi; simp [Prefix.point,hi,WeightedDefect.value]
  · intro n; exact (P n).closes (hcount n)
  · exact hgrow
  · exact hsmall
  · exact hE
  · exact hinput
  · filter_upwards [hB] with n hn i _ _
    exact (P n).real_coefficient_bound hn (i-1)
  · filter_upwards [hlast] with n hn i _ _ hi
    have hc := (P n).chronological (i-1) hi
    have hc' : ((padded (P n).blocks (i-1)).prefixClock:ℝ)+(P n).shared.sum ≤
        (duration (P n).blocks:ℝ) := by exact_mod_cast hc
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right hc' hlog]
  · filter_upwards [hH,hd,hsmall 1 (by norm_num),hB,hT,hinput] with n hn hdn hen hbn htn hin
    exact (P n).height_bound hn (by simpa using hen) hdn
      hin hbn htn

theorem sum_mask {q : ℕ} (s : Finset (Fin q)) (f : Fin q → ℕ) :
    (∑ i, if i ∈ s then f i else 0) = ∑ i ∈ s, f i := by
  classical
  have he : (∑ i ∈ s, if i ∈ s then f i else 0) =
      ∑ i, if i ∈ s then f i else 0 :=
    sum_subset (subset_univ s) (fun i _ hi => by simp [hi])
  rw [← he]
  exact sum_congr rfl (fun i hi => by simp [hi])

theorem sum_not_mask {q : ℕ} (s : Finset (Fin q)) (f : Fin q → ℕ) :
    (∑ i, if i ∈ s then 0 else f i) = ∑ i ∈ sᶜ, f i := by
  simpa only [mem_compl,ite_not] using sum_mask sᶜ f

def tagged {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) : List (Bool × Cell) :=
  List.ofFn (fun i => (decide (i ∈ s),c i))

def marked {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) : Tree := coarsen (tagged c s)

theorem tagged_cells {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (tagged c s).map Prod.snd = List.ofFn c := by
  simp [tagged,List.map_ofFn,Function.comp_def]

theorem marked_left {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).leftWord = (List.ofFn c).flatMap Cell.leftWord := by
  rw [marked,coarsen_left,← List.flatMap_map,tagged_cells]

theorem marked_right {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).rightWord = (List.ofFn c).flatMap Cell.rightWord := by
  rw [marked,coarsen_right,← List.flatMap_map,tagged_cells]

theorem marked_runSum {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).runSum = ∑ i ∈ s, (c i).common.sum := by
  simp [marked,tagged,coarsen_runSum,List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem marked_runCount {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).runCount = s.card := by
  simp [marked,tagged,coarsen_runCount,List.map_ofFn,Function.comp_def,List.sum_ofFn]

theorem marked_leftBudget {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).leftBudget =
      (∑ i ∈ sᶜ, (c i).common.sum)+(∑ i, (c i).leftPaid.toList.sum) := by
  simp [marked,tagged,coarsen_leftBudget,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    sum_add_distrib,sum_not_mask]

theorem marked_rightBudget {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).rightBudget =
      (∑ i ∈ sᶜ, (c i).common.sum)+(∑ i, (c i).rightPaid.toList.sum) := by
  simp [marked,tagged,coarsen_rightBudget,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    sum_add_distrib,sum_not_mask]

theorem marked_scripted {q : ℕ} (c : Fin q → Cell) (s : Finset (Fin q)) :
    (marked c s).Scripted (cellsCost (List.ofFn c)) := by
  simpa only [marked,tagged_cells] using coarsen_scripted (tagged c s)

theorem marked_allRuns {q : ℕ} {c : Fin q → Cell} {s : Finset (Fin q)}
    {R : List ℕ → Prop} (h : ∀ i ∈ s, R (c i).common) : (marked c s).AllRuns R := by
  apply coarsen_allRuns
  intro a ha hk
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact h i (of_decide_eq_true hk)

/-- A literal sparse band in actual first-hit paths. Only original words,
states and optional paid symbols are data; no retained packet is assumed. -/
structure Band (q : ℕ) where
  cells : Fin q → Cell
  sourceLeft : ℕ
  sourceRight : ℕ
  futureLeft : List ℕ
  futureRight : List ℕ
  leftHit : FirstHitWord 13 sourceLeft
    (((List.ofFn cells).flatMap Cell.leftWord)++futureLeft)
  rightHit : FirstHitWord 53 sourceRight
    (((List.ofFn cells).flatMap Cell.rightWord)++futureRight)

namespace Band

variable {q : ℕ} (D : Band q)

def leftWord : List ℕ := (List.ofFn D.cells).flatMap Cell.leftWord
def rightWord : List ℕ := (List.ofFn D.cells).flatMap Cell.rightWord
def cost : ℕ := cellsCost (List.ofFn D.cells)
def paidLeft : ℕ := ∑ i, (D.cells i).leftPaid.toList.sum
def paidRight : ℕ := ∑ i, (D.cells i).rightPaid.toList.sum
def paid : ℕ := D.paidLeft+D.paidRight

theorem full_time : D.leftWord.sum = (∑ i, (D.cells i).common.sum)+D.paidLeft := by
  have h := (marked D.cells univ).left_time
  simpa only [marked_left,marked_runSum,marked_leftBudget,compl_univ,sum_empty,
    zero_add,paidLeft,leftWord] using h

theorem common_le_time (i : Fin q) : (D.cells i).common.sum ≤ D.leftWord.sum := by
  rw [D.full_time]
  have h : (D.cells i).common.sum ≤ ∑ j, (D.cells j).common.sum :=
    single_le_sum (f:=fun j : Fin q => (D.cells j).common.sum)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

def omitted (s : Finset (Fin q)) : ℕ :=
  (marked D.cells s).leftBudget+(marked D.cells s).rightBudget

theorem run_div (s : Finset (Fin q)) (b : ℝ) :
    ((marked D.cells s).runSum:ℝ)/b = ∑ i ∈ s, ((D.cells i).common.sum:ℝ)/b := by
  rw [marked_runSum]
  push_cast
  exact sum_div s _ b

theorem omitted_div (s : Finset (Fin q)) (b : ℝ) :
    (D.omitted s:ℝ)/b =
      2*(∑ i ∈ sᶜ, ((D.cells i).common.sum:ℝ)/b)+(D.paid:ℝ)/b := by
  simp only [omitted,marked_leftBudget,marked_rightBudget,paid,paidLeft,paidRight]
  push_cast
  rw [← sum_div]
  ring

theorem common_lower_of_time {b : ℝ}
    (hl : (22/10:ℝ)*b ≤ D.leftWord.sum) (hp : (D.paid:ℝ) ≤ b/10) :
    (21/10:ℝ)*b ≤ ∑ i, ((D.cells i).common.sum:ℝ) := by
  have ht : (D.leftWord.sum:ℝ) = (∑ i, ((D.cells i).common.sum:ℝ))+D.paidLeft := by
    exact_mod_cast D.full_time
  have hpaid : (D.paidLeft:ℝ) ≤ D.paid := by
    exact_mod_cast (show D.paidLeft ≤ D.paid by simp [paid])
  linarith

end Band

/-- Uniform finite-slot compactness on ACTUAL bands. The same retained
indices work on one cofinal subsequence; both coarsened bridge budgets
are o(b), and the whole retained duration is still greater than 2b. -/
theorem extract_actual_trees {q : ℕ} (D : ℕ → Band q) (b : ℕ → ℝ)
    (hb : ∀ n, 0 < b n)
    (hupper : ∀ n, ((D n).leftWord.sum:ℝ) ≤ 3*b n)
    (hcommon : ∀ n, (21/10:ℝ)*b n ≤ ∑ i, (((D n).cells i).common.sum:ℝ))
    (hpaid : Tendsto (fun n => ((D n).paid:ℝ)/b n) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (s : Finset (Fin q)) (δ : ℝ),
      StrictMono φ ∧ s.Nonempty ∧ 0 < δ ∧
      Tendsto (fun n => ((D (φ n)).omitted s:ℝ)/b (φ n)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        2*b (φ n) < ((marked (D (φ n)).cells s).runSum:ℝ) ∧
        (marked (D (φ n)).cells s).AllRuns (fun w =>
          δ*b (φ n) ≤ (w.sum:ℝ) ∧ 10*((D (φ n)).omitted s:ℝ) ≤ w.sum) := by
  classical
  let x : ℕ → Fin q → ℝ := fun n i => (((D n).cells i).common.sum:ℝ)/b n
  let p : ℕ → ℝ := fun n => ((D n).paid:ℝ)/b n
  have hx : ∀ n i, 0 ≤ x n i ∧ x n i ≤ 3 := by
    intro n i
    refine ⟨div_nonneg (Nat.cast_nonneg _) (hb n).le,?_⟩
    apply (div_le_iff₀ (hb n)).mpr
    exact (by exact_mod_cast (D n).common_le_time i :
      (((D n).cells i).common.sum:ℝ) ≤ (D n).leftWord.sum).trans (hupper n)
  have hsum : ∀ n, (21/10:ℝ) ≤ ∑ i, x n i := by
    intro n
    unfold x
    rw [← sum_div]
    exact (le_div_iff₀ (hb n)).mpr (hcommon n)
  obtain ⟨φ,s,δ,hφ,hs,hδ,ho,he⟩ :=
    MixedBandWitness.extract_relative_witness_band x p hx
      (boundary:=2) (c:=21/10) (ratio:=1/100)
      (by norm_num) (by norm_num) hsum hpaid (by norm_num)
  have hdom (n : ℕ) : ((D (φ n)).omitted s:ℝ)/b (φ n) ≤
      2*MixedBandWitness.omitted x p s (φ n) := by
    rw [(D (φ n)).omitted_div]
    have hp : 0 ≤ p (φ n) := div_nonneg (Nat.cast_nonneg _) (hb _).le
    dsimp [MixedBandWitness.omitted,x,p] at *
    linarith
  refine ⟨φ,s,δ,hφ,hs,hδ,?_,?_⟩
  · apply squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (hb _).le) hdom
    simpa using ho.const_mul 2
  · filter_upwards [he] with n hn
    refine ⟨?_,marked_allRuns (fun i hi => ?_)⟩
    · have hret : 2 < ((marked (D (φ n)).cells s).runSum:ℝ)/b (φ n) := by
        rw [(D (φ n)).run_div]
        exact hn.1
      exact (lt_div_iff₀ (hb _)).mp hret
    · have hi' := hn.2 i hi
      have hlength := (le_div_iff₀ (hb _)).mp hi'.1
      refine ⟨hlength,?_⟩
      have hshort : ((D (φ n)).omitted s:ℝ)/b (φ n) <
          ((1/50:ℝ)*(((D (φ n)).cells i).common.sum:ℝ))/b (φ n) := by
        rw [mul_div_assoc]
        have hd := hdom n
        change _ < (1/50:ℝ)*x (φ n) i
        linarith [hi'.2]
      have hraw := (div_lt_div_iff_of_pos_right (hb _)).mp hshort
      have hc0 : 0 ≤ (((D (φ n)).cells i).common.sum:ℝ) := Nat.cast_nonneg _
      linarith

private structure PacketPoint where
  sourceLeft : ℕ
  sourceRight : ℕ
  packet : Prefix sourceLeft sourceRight

/-- There is no cofinal sequence of the actual retained configurations
constructed above. The entire family dimension is fixed before invoking
the rational Subspace Theorem; no TypicalityInput is assumed. -/
theorem no_retained_sequence (hST : HV06Subspace.RationalSubspaceInput)
    {q : ℕ} (D : ℕ → Band q) (b e cutoff : ℕ → ℝ)
    (s : Finset (Fin q)) (hs : s.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, 0 < b n) (hgrow : Tendsto b atTop atTop)
    (he0 : ∀ n, 0 ≤ e n)
    (he : Tendsto (fun n => e n/b n) atTop (𝓝 0))
    (hcut : Tendsto (fun n => cutoff n/b n) atTop (𝓝 0))
    (ho : Tendsto (fun n => ((D n).omitted s:ℝ)/b n) atTop (𝓝 0))
    (hupper : ∀ n, ((D n).leftWord.sum:ℝ) ≤ 3*b n)
    (hleft : ∀ n, ((D n).sourceLeft:ℝ) ≤ Real.exp (b n*Real.log 2+e n))
    (hright : ∀ n, ((D n).sourceRight:ℝ) ≤ Real.exp (b n*Real.log 2+e n))
    (hno : ∀ n, NoShortWitness (D n).cost (cutoff n) (D n).leftWord (D n).rightWord)
    (hret : ∀ᶠ n in atTop,
      2*b n < ((marked (D n).cells s).runSum:ℝ) ∧
      (marked (D n).cells s).AllRuns (fun w =>
        δ*b n ≤ (w.sum:ℝ) ∧ 10*((D n).omitted s:ℝ) ≤ w.sum)) : False := by
  classical
  let O : ℕ → ℕ := fun n => (D n).omitted s
  let tree : ℕ → Tree := fun n => marked (D n).cells s
  let height : ℕ → ℝ := fun n => b n*Real.log 2
  let E : ℕ → ℝ := fun n => e n+(O n:ℝ)*Real.log 6+1
  let valid : ℕ → Prop := fun n => (tree n).AllRuns
    (fun w => 100*cutoff n ≤ (w.sum:ℝ) ∧ 10*(O n:ℝ) ≤ w.sum)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hcutbound : ∀ᶠ n in atTop, 100*cutoff n ≤ δ*b n := by
    filter_upwards [hcut.eventually_lt_const (show 0 < δ/100 by positivity)] with n hn
    have ht := (div_lt_iff₀ (hb n)).mp hn
    linarith
  have hv : ∀ᶠ n in atTop, valid n := by
    filter_upwards [hret,hcutbound] with n hn hc
    exact hn.2.mono (fun w hw => ⟨hc.trans hw.1,hw.2⟩)
  have hnonempty (n : ℕ) : 0 < (tree n).runCount := by
    change 0 < (marked (D n).cells s).runCount
    rw [marked_runCount]
    exact card_pos.mpr hs
  have hNo (n : ℕ) : NoShortWitness (D n).cost (cutoff n)
      (tree n).leftWord (tree n).rightWord := by
    simpa only [tree,marked_left,marked_right,Band.leftWord,Band.rightWord] using hno n
  let get (n : ℕ) (hn : valid n) :
      ActualTrimmed (tree n) (D n).sourceLeft (D n).sourceRight :=
    (tree n).actualTrimmed (hnonempty n) (marked_scripted (D n).cells s)
      (hNo n) hn (by simp [tree,O,Band.omitted]) (D n).futureLeft (D n).futureRight
      (by simpa only [tree,marked_left] using (D n).leftHit)
      (by simpa only [tree,marked_right] using (D n).rightHit)
  let point : ℕ → PacketPoint := fun n =>
    if hn : valid n then
      {sourceLeft := (get n hn).sourceLeft,sourceRight := (get n hn).sourceRight,
        packet := (get n hn).packet}
    else {sourceLeft := 110029,sourceRight := 457393,packet := certifiedPrefix}
  have hspec : ∀ᶠ n in atTop, ∃ a : ActualTrimmed (tree n) (D n).sourceLeft (D n).sourceRight,
      point n = ⟨a.sourceLeft,a.sourceRight,a.packet⟩ := by
    filter_upwards [hv] with n hn
    exact ⟨get n hn,by simp [point,hn]⟩
  have hcount : ∀ n, bridgeCount (point n).packet.blocks ≤ q+1 := by
    intro n
    by_cases hn : valid n
    · have hp : point n = ⟨(get n hn).sourceLeft,(get n hn).sourceRight,(get n hn).packet⟩ := by
        simp [point,hn]
      rw [hp]
      apply (get n hn).bridge_count.trans
      change (marked (D n).cells s).runCount ≤ q+1
      rw [marked_runCount]
      have hc : s.card ≤ q := by simpa using card_le_univ s
      omega
    · have hp : point n = ⟨110029,457393,certifiedPrefix⟩ := by simp [point,hn]
      rw [hp]
      have hc : bridgeCount certifiedPrefix.blocks = 1 := by decide
      rw [hc]
      omega
  have hhgrow : Tendsto height atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hgrow.eventually_ge_atTop (M/Real.log 2)] with n hn
    exact (div_le_iff₀ hlog2).mp hn
  have hEratio : Tendsto (fun n => E n/height n) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n => (b n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hgrow
    have hR : Tendsto (fun n =>
        ((e n/b n+((O n:ℝ)/b n)*Real.log 6)+(b n)⁻¹)/Real.log 2) atTop (𝓝 0) := by
      simpa using ((he.add (ho.mul_const (Real.log 6))).add hInv).div_const (Real.log 2)
    apply hR.congr' (Eventually.of_forall fun n => ?_)
    dsimp [E,height]
    field_simp [(hb n).ne',hlog2.ne']
  have hsmall : ∀ z : ℝ, 0 < z → ∀ᶠ n in atTop, E n ≤ z*height n := by
    intro z hz
    filter_upwards [hEratio.eventually_lt_const hz] with n hn
    exact (div_le_iff₀ (mul_pos (hb n) hlog2)).mp hn.le
  have hEn : ∀ᶠ n in atTop, 0 ≤ E n := Eventually.of_forall fun n => by
    have hen := he0 n
    dsimp [E]
    positivity
  have hinput : ∀ᶠ n in atTop,
      |((((point n).sourceLeft:ℤ)-(point n).sourceRight:ℤ):ℝ)| ≤ Real.exp (height n+E n) := by
    filter_upwards [hspec] with n hn
    obtain ⟨a,ha⟩ := hn
    rw [ha]
    apply a.input_bound (O:=O n) (hleft n) (hright n) (by simp [tree,O,Band.omitted])
      (by simp [tree,O,Band.omitted])
    have hl : Real.log 2 ≤ Real.log 6 := Real.log_le_log (by norm_num) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (O n) : (0:ℝ) ≤ O n)
    dsimp [E]
    linarith
  have hB : ∀ᶠ n in atTop,
      (bridgeClock (point n).packet.blocks:ℝ)*Real.log 6 ≤ E n := by
    filter_upwards [hspec] with n hn
    obtain ⟨a,ha⟩ := hn
    rw [ha]
    have hc : (bridgeClock a.packet.blocks:ℝ) ≤ O n := by
      exact_mod_cast a.bridge_clock.trans (show (tree n).leftBudget ≤ O n by
        simp [tree,O,Band.omitted])
    have hm := mul_le_mul_of_nonneg_right hc hlog6
    dsimp [E]
    linarith [he0 n]
  have hT : ∀ᶠ n in atTop,
      (duration (point n).packet.blocks:ℝ) ≤ (3/Real.log 2)*height n := by
    filter_upwards [hspec] with n hn
    obtain ⟨a,ha⟩ := hn
    rw [ha]
    have hc : (duration a.packet.blocks:ℝ) ≤ (D n).leftWord.sum := by
      have hh := a.clock_le
      have hh' : duration a.packet.blocks ≤ (D n).leftWord.sum := by
        simpa only [tree,marked_left,Band.leftWord] using hh
      exact_mod_cast hh'
    have heq : (3/Real.log 2)*height n = 3*b n := by
      dsimp [height]
      field_simp [hlog2.ne']
    rw [heq]
    exact hc.trans (hupper n)
  have hlast : ∀ᶠ n in atTop,
      δ*height n ≤ ((point n).packet.shared.sum:ℝ)*Real.log 2 := by
    filter_upwards [hspec,hret] with n hn hr
    obtain ⟨a,ha⟩ := hn
    rw [ha]
    have hrun : δ*b n ≤ (a.packet.shared.sum:ℝ) :=
      a.final_run _ (hr.2.mono (fun w hw => hw.1))
    dsimp [height]
    nlinarith [mul_le_mul_of_nonneg_right hrun hlog2.le]
  have hc := actual_prefix_clock_bound hST (fun n => (point n).packet) height E
    (A:=3/Real.log 2) (by positivity) hδ hhgrow hsmall hEn hinput hB hcount hT hlast
    (1/2) (by norm_num)
  obtain ⟨n,hcn,hsn,hrn⟩ := (hc.and (hspec.and hret)).exists
  obtain ⟨a,ha⟩ := hsn
  rw [ha] at hcn
  have hlo : 2*b n < (duration a.packet.blocks:ℝ) :=
    hrn.1.trans_le (by exact_mod_cast a.clock_ge)
  dsimp [height] at hcn
  nlinarith [mul_lt_mul_of_pos_right hlo hlog2, mul_pos (hb n) hlog2]

/-- The retained schedule and all actual packet inputs are derived from
the original sparse bands. Only finite trajectory/word budgets and absence
of affordable unequal witnesses remain hypotheses. -/
theorem no_sparse_sequence (hST : HV06Subspace.RationalSubspaceInput)
    {q : ℕ} (D : ℕ → Band q) (b e cutoff : ℕ → ℝ)
    (hb : ∀ n, 0 < b n) (hgrow : Tendsto b atTop atTop)
    (he0 : ∀ n, 0 ≤ e n)
    (he : Tendsto (fun n => e n/b n) atTop (𝓝 0))
    (hcut : Tendsto (fun n => cutoff n/b n) atTop (𝓝 0))
    (hpaid : Tendsto (fun n => ((D n).paid:ℝ)/b n) atTop (𝓝 0))
    (hupper : ∀ n, ((D n).leftWord.sum:ℝ) ≤ 3*b n)
    (hcommon : ∀ n, (21/10:ℝ)*b n ≤ ∑ i, (((D n).cells i).common.sum:ℝ))
    (hleft : ∀ n, ((D n).sourceLeft:ℝ) ≤ Real.exp (b n*Real.log 2+e n))
    (hright : ∀ n, ((D n).sourceRight:ℝ) ≤ Real.exp (b n*Real.log 2+e n))
    (hno : ∀ n, NoShortWitness (D n).cost (cutoff n) (D n).leftWord (D n).rightWord) :
    False := by
  obtain ⟨φ,s,δ,hφ,hs,hδ,ho,hret⟩ := extract_actual_trees D b hb hupper hcommon hpaid
  exact no_retained_sequence hST (fun n => D (φ n)) (fun n => b (φ n))
    (fun n => e (φ n)) (fun n => cutoff (φ n)) s hs hδ
    (fun n => hb (φ n)) (hgrow.comp hφ.tendsto_atTop) (fun n => he0 (φ n))
    (he.comp hφ.tendsto_atTop) (hcut.comp hφ.tendsto_atTop) ho
    (fun n => hupper (φ n)) (fun n => hleft (φ n)) (fun n => hright (φ n))
    (fun n => hno (φ n)) hret

/-- All fields are direct finite conditions on actual first-hit paths and
their literal sparse-band cells. There is no retained model in the fields. -/
structure SparseBand (q : ℕ) where
  band : Band q
  scale : ℝ
  error : ℝ
  threshold : ℝ
  scale_pos : 0 < scale
  error_nonneg : 0 ≤ error
  threshold_nonneg : 0 ≤ threshold
  duration_lower : (22/10:ℝ)*scale ≤ band.leftWord.sum
  duration_upper : (27/10:ℝ)*scale ≥ band.leftWord.sum
  source_left : (band.sourceLeft:ℝ) ≤ Real.exp (scale*Real.log 2+error)
  source_right : (band.sourceRight:ℝ) ≤ Real.exp (scale*Real.log 2+error)
  noWitness : NoShortWitness band.cost threshold band.leftWord band.rightWord

/-- Uniform retained-band exclusion at fixed edit dimension. For all
sufficiently high bands with small relative paid clock, entrance error
and witness threshold, the actual first-hit configuration is impossible.
The constants depend on q and the explicitly displayed Subspace input,
not on a selected source pair or on its alignment. -/
theorem uniform_sparse_band_exclusion (hST : HV06Subspace.RationalSubspaceInput) (q : ℕ) :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ Z : SparseBand q,
      B ≤ Z.scale → Z.error ≤ η*Z.scale → Z.threshold ≤ η*Z.scale →
      (Z.band.paid:ℝ) ≤ η*Z.scale → False := by
  classical
  by_contra h
  have hbad (n : ℕ) : ∃ Z : SparseBand q,
      (n:ℝ)+1 ≤ Z.scale ∧
      Z.error ≤ (1/(10*((n:ℝ)+1)))*Z.scale ∧
      Z.threshold ≤ (1/(10*((n:ℝ)+1)))*Z.scale ∧
      (Z.band.paid:ℝ) ≤ (1/(10*((n:ℝ)+1)))*Z.scale := by
    by_contra hn
    apply h
    refine ⟨(n:ℝ)+1,1/(10*((n:ℝ)+1)),by positivity,by positivity,?_⟩
    intro Z hb he hc hp
    exact hn ⟨Z,hb,he,hc,hp⟩
  let Z : ℕ → SparseBand q := fun n => Classical.choose (hbad n)
  have hz (n : ℕ) : (n:ℝ)+1 ≤ (Z n).scale ∧
      (Z n).error ≤ (1/(10*((n:ℝ)+1)))*(Z n).scale ∧
      (Z n).threshold ≤ (1/(10*((n:ℝ)+1)))*(Z n).scale ∧
      ((Z n).band.paid:ℝ) ≤ (1/(10*((n:ℝ)+1)))*(Z n).scale :=
    Classical.choose_spec (hbad n)
  have hg : Tendsto (fun n => (Z n).scale) atTop atTop := by
    apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith [(hz n).1]
  have hv : Tendsto (fun n : ℕ => 1/(10*((n:ℝ)+1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => 10*((n:ℝ)+1)) atTop atTop := by
      apply tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
      have : (0:ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp ht
  have he : Tendsto (fun n => (Z n).error/(Z n).scale) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (Z n).error_nonneg (Z n).scale_pos.le)
      (fun n => (div_le_iff₀ (Z n).scale_pos).mpr (hz n).2.1) hv
  have hc : Tendsto (fun n => (Z n).threshold/(Z n).scale) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (Z n).threshold_nonneg (Z n).scale_pos.le)
      (fun n => (div_le_iff₀ (Z n).scale_pos).mpr (hz n).2.2.1) hv
  have hp : Tendsto (fun n => ((Z n).band.paid:ℝ)/(Z n).scale) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Z n).scale_pos.le)
      (fun n => (div_le_iff₀ (Z n).scale_pos).mpr (hz n).2.2.2) hv
  have hcommon (n : ℕ) : (21/10:ℝ)*(Z n).scale ≤
      ∑ i, (((Z n).band.cells i).common.sum:ℝ) := by
    apply (Z n).band.common_lower_of_time (Z n).duration_lower
    have hvsmall : (1/(10*((n:ℝ)+1))) ≤ (1/10:ℝ) := by
      apply (div_le_iff₀ (show (0:ℝ) < 10*((n:ℝ)+1) by positivity)).mpr
      have : (0:ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hvsmall (Z n).scale_pos.le
    linarith [(hz n).2.2.2]
  exact no_sparse_sequence hST (fun n => (Z n).band) (fun n => (Z n).scale)
    (fun n => (Z n).error) (fun n => (Z n).threshold)
    (fun n => (Z n).scale_pos) hg (fun n => (Z n).error_nonneg) he hc hp
    (fun n => by linarith [(Z n).duration_upper,(Z n).scale_pos]) hcommon
    (fun n => (Z n).source_left) (fun n => (Z n).source_right) (fun n => (Z n).noWitness)

end CollatzConjecture.HV06RetainedGenealogy
