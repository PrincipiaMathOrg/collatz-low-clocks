import Mathlib

/-!
Abstract prune-at-push DFS equivalence and the cap-threshold correction
`q ≥ 5` (not `q ≥ 6`), for part `lean-3a88ffde9b1c`.

The DFS model is a finite rooted tree/forest.  Prune-at-pop checks the
prune predicate when a node is visited; prune-at-push filters pruned
children before they are pushed (the root check is retained).  The
expanded-node list and the pruned-node counter are identical; only
stack diagnostics (which nodes ever sat on the stack) can differ, and
those are not modelled here.

Connection to Collatz: this certifies the capped-census exactness step
feeding the finite `alpha_f ≤ 1` check in the StepOnS chain toward
`noDivergentOrbit`; `alpha_f`, StepOnS, Q(B), ChartAsk and both Row314
callbacks remain open.  Collatz is not proved or claimed close.
-/

namespace PruneAtPushCapThreshold

/-- A finite rooted tree; children are visited left-to-right (DFS order). -/
inductive Tree (α : Type) where
  | node : α → List (Tree α) → Tree α

namespace Tree

def val {α : Type} : Tree α → α
  | .node x _ => x

/-- Number of nodes, used as the strong-induction measure. -/
def size {α : Type} : Tree α → ℕ
  | .node _ cs => 1 + (cs.map size).sum

theorem size_lt_of_mem {α : Type} {x : α} {s : Tree α} {cs : List (Tree α)}
    (hs : s ∈ cs) : s.size < (Tree.node x cs).size := by
  have hle : s.size ≤ (cs.map size).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) s.size (List.mem_map_of_mem hs)
  simp only [size]
  omega

/-- Prune-at-pop: a pruned node is visited, counted, and not expanded. -/
def expandedPop {α : Type} (P : α → Bool) : Tree α → List α
  | .node x cs => if P x then [] else x :: cs.flatMap (expandedPop P)

/-- Prune-at-push: pruned children are filtered out before pushing. -/
def expandedPush {α : Type} (P : α → Bool) : Tree α → List α
  | .node x cs => if P x then []
      else x :: (cs.filter fun t => !(P t.val)).flatMap (expandedPush P)

/-- Number of pruned nodes encountered, prune-at-pop. -/
def prunedPop {α : Type} (P : α → Bool) : Tree α → ℕ
  | .node x cs => if P x then 1 else (cs.map (prunedPop P)).sum

/-- Number of pruned nodes counted at push time (filtered children). -/
def prunedPush {α : Type} (P : α → Bool) : Tree α → ℕ
  | .node x cs => if P x then 1
      else ((cs.filter fun t => !(P t.val)).map (prunedPush P)).sum
        + (cs.filter fun t => P t.val).length

theorem expandedPop_of_pruned {α : Type} (P : α → Bool) {t : Tree α}
    (h : P t.val) : expandedPop P t = [] := by
  cases t with
  | node x cs => simp [expandedPop, val] at h ⊢; simp [h]

theorem prunedPop_of_pruned {α : Type} (P : α → Bool) {t : Tree α}
    (h : P t.val) : prunedPop P t = 1 := by
  cases t with
  | node x cs => simp [prunedPop, val] at h ⊢; simp [h]

theorem expanded_aux {α : Type} (P : α → Bool) (cs : List (Tree α))
    (ih : ∀ t ∈ cs, expandedPush P t = expandedPop P t) :
    (cs.filter fun t => !(P t.val)).flatMap (expandedPush P)
      = cs.flatMap (expandedPop P) := by
  induction cs with
  | nil => simp
  | cons t ts ihcs =>
    by_cases h : P t.val
    · simp [h, expandedPop_of_pruned P h,
        ihcs (fun s hs => ih s (List.mem_cons_of_mem t hs))]
    · simp [h, ih t (by simp),
        ihcs (fun s hs => ih s (List.mem_cons_of_mem t hs))]

/-- The expanded-node list (hence the expanded set and its count) is
unchanged by pruning at push instead of at pop. -/
theorem expanded_eq {α : Type} (P : α → Bool) (t : Tree α) :
    expandedPush P t = expandedPop P t := by
  induction h : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | node x cs =>
      by_cases hx : P x
      · simp [expandedPush, expandedPop, hx]
      · simp only [expandedPush, expandedPop, hx, Bool.false_eq_true, ite_false]
        congr 1
        apply expanded_aux
        intro s hs
        exact ih s.size (by rw [← h]; exact size_lt_of_mem hs) s rfl

theorem expanded_length_eq {α : Type} (P : α → Bool) (t : Tree α) :
    (expandedPush P t).length = (expandedPop P t).length := by
  rw [expanded_eq]

theorem pruned_aux {α : Type} (P : α → Bool) (cs : List (Tree α))
    (ih : ∀ t ∈ cs, prunedPush P t = prunedPop P t) :
    ((cs.filter fun t => !(P t.val)).map (prunedPush P)).sum
        + (cs.filter fun t => P t.val).length
      = (cs.map (prunedPop P)).sum := by
  induction cs with
  | nil => simp
  | cons t ts ihcs =>
    have ih' := ihcs (fun s hs => ih s (List.mem_cons_of_mem t hs))
    by_cases h : P t.val
    · simp [h, prunedPop_of_pruned P h]
      omega
    · simp [h, ih t (by simp)]
      omega

/-- The pruned-node counter is unchanged by pruning at push. -/
theorem pruned_eq {α : Type} (P : α → Bool) (t : Tree α) :
    prunedPush P t = prunedPop P t := by
  induction h : t.size using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | node x cs =>
      by_cases hx : P x
      · simp [prunedPush, prunedPop, hx]
      · simp only [prunedPush, prunedPop, hx, Bool.false_eq_true, ite_false]
        apply pruned_aux
        intro s hs
        exact ih s.size (by rw [← h]; exact size_lt_of_mem hs) s rfl

end Tree

/-- Cap threshold, corrected form: with `L = log₂ 3 - 1 ∈ (0.5849, 0.5850)`
(as explicit hypotheses), `e > 17.755`, `d = 1` and `e + d - L * q < 16`
for a natural `q`, one gets `q ≥ 5`. -/
theorem cap_threshold_q_ge_five {L e : ℝ} {q : ℕ}
    (hL0 : 0.5849 < L) (hL : L < 0.5850) (he : 17.755 < e) (h : e + 1 - L * q < 16) :
    5 ≤ q := by
  by_contra hq
  push Not at hq
  have hq4 : (q : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hq
  have hLpos : (0 : ℝ) < L := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hq4 hLpos.le]

/-- The stronger conclusion `q ≥ 6` is false: `L = 0.58495`,
`e = 17.8`, `d = 1`, `q = 5` gives `e + d - L * q = 15.87525 < 16`. -/
theorem cap_threshold_q_ge_six_false :
    ¬ ∀ (L e : ℝ) (q : ℕ), 0.5849 < L → L < 0.5850 → 17.755 < e →
      e + 1 - L * q < 16 → 6 ≤ q := by
  intro hcon
  have h := hcon 0.58495 17.8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  omega

/-- General `d ∈ {1,2,3,4}` form: `e + d - L * q < 16` forces
`L * q > e + d - 16 > 1.755 + d`. -/
theorem cap_threshold_general {L e d : ℝ} {q : ℕ}
    (he : 17.755 < e) (h : e + d - L * q < 16) :
    1.755 + d < L * q := by
  linarith

end PruneAtPushCapThreshold
