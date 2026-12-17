import Mathlib
import Collatz.Community.Ledger.FiniteTreeHCap

/-!
# Finite-tree pruning lemma: merger removal domination (H-id3)
# (delegate `lean-bc4332ed68fc`)

Source: thinking-b note `n-95bf6a0253` §3/§6, extending landed
`FiniteTreeHCap` (delegate `lean-9b51a8aaf0b2`), whose statement is
not duplicated: that file has no exit/merger/alive partition and no
true-stopped (merger-pruned) frontier. This file adds exactly that
partition layer.

Model. Nodes are paths `w : List ℕ` from the root `[]`;
`children w : Finset ℕ` is the finite child set. `U : List ℕ → ℝ`
is the node weight (`U ≥ 0`). Each node is labelled by two booleans,
`isExit` and `isMerger` (alive = neither; the two may overlap in the
abstract statement, exit taking precedence, which only strengthens
the bounds). `marked` labels differ nodes for the stopping time
`tau_K` = step of the `K`-th marked node inclusive, truncated at
horizon `L` (any depth; `L ≤ 4` in the application), exactly as in
`FiniteTreeHCap.retained`.

The only per-node hypothesis is H-step over non-exit children,
`∑ c ∈ children w, (if isExit (w ++ [c]) then 0 else U (w ++ [c])) ≤ U w`.

Definitions (remaining horizon `r`, node `w`, `k` marked nodes still
allowed; a marked child consumes one unit of `k`):
* `stopped r w k`: stopped frontier weight over non-exit paths.
  Exit nodes contribute `0` and are not expanded; merger nodes are
  treated like alive nodes (this is the unpruned comparison tree).
* `trueStopped r w k`: the true frontier, where a merger node
  reached strictly before the stopping node is pruned (removal:
  contributes `0`, not expanded). A merger exactly at the stopping
  node (`r = 0` or `k = 0`) still contributes `U w`, matching
  "pruned before `tau`" in the delegate.
* `firstMerger r w k`: sum of `U` over first-merger nodes reached
  strictly before the stopping node (the recursion stops expanding
  at the first merger on each path, so each path contributes at most
  once, and mergers at/after `tau` contribute `0`).
* `aliveFull r w`: alive-leaf weight at full depth `r` (exit and
  merger subtrees contribute `0`).

Proved in full:
(a) `aliveFull_le_trueStopped`, `trueStopped_le_stopped`,
    `stopped_le`: for every horizon `L` and cap `K`,
    `aliveFull L [] ≤ trueStopped L [] K ≤ stopped L [] K ≤ U []`,
    all terms `≥ 0` (`aliveFull_nonneg`, `trueStopped_nonneg`,
    `stopped_nonneg`, `firstMerger_nonneg`). Hence the ratio
    corollaries (c): `stopped_ratio_mem`, `trueStopped_ratio_mem`:
    both ratios to `U []` lie in `[0,1]` when `U [] > 0`.
(b) `stopped_sub_trueStopped_le_firstMerger`:
    `stopped L [] K - trueStopped L [] K ≤ firstMerger L [] K`,
    i.e. pruning mergers before `tau` removes at most the total
    weight of the first-merger nodes before `tau`. (In fact the
    proof gives the pointwise recursion bound at every node.)
Guard (note §4): merger is removal. `dedup_le_of_preimage` states
the only sanctioned identification form: if an identified weight
is `≤` the sum of its preimage weights (explicit hypothesis
H-id3'), then replacing the preimages by the identified node does
not increase total weight. No recomputed-weight identification is
asserted; `recomputed_identification_counterexample` records that
without H-id3' identification can increase weight
(preimages `1, 1`, recomputed weight `3 > 1 + 1`).

Not claimed: any Sigma instantiation (H-id1/2/5, absorbing-zero
convention), H-step for the actual Sigma+ child ratios, a scalar
floor, census values, S cover / StepOnS, pointwise `Q(B)`,
callbacks, ChartAsk.
-/

namespace CollatzConjecture.FiniteTreePruning

/-- Stopped frontier weight over non-exit paths (mergers kept). -/
def stopped (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ)
    (isExit marked : List ℕ → Bool) : ℕ → List ℕ → ℕ → ℝ
  | 0, w, _ => if isExit w then 0 else U w
  | _ + 1, w, 0 => if isExit w then 0 else U w
  | r + 1, w, k + 1 =>
      if isExit w then 0
      else ∑ c ∈ children w,
        stopped U children isExit marked r (w ++ [c])
          (if marked (w ++ [c]) then k else k + 1)

/-- True stopped frontier weight: merger nodes reached strictly
before the stopping node are pruned (removal). -/
def trueStopped (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ)
    (isExit isMerger marked : List ℕ → Bool) : ℕ → List ℕ → ℕ → ℝ
  | 0, w, _ => if isExit w then 0 else U w
  | _ + 1, w, 0 => if isExit w then 0 else U w
  | r + 1, w, k + 1 =>
      if isExit w ∨ isMerger w then 0
      else ∑ c ∈ children w,
        trueStopped U children isExit isMerger marked r (w ++ [c])
          (if marked (w ++ [c]) then k else k + 1)

/-- Sum of `U` over first-merger nodes reached strictly before the
stopping node. -/
def firstMerger (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ)
    (isExit isMerger marked : List ℕ → Bool) : ℕ → List ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | r + 1, w, k + 1 =>
      if isExit w then 0
      else if isMerger w then U w
      else ∑ c ∈ children w,
        firstMerger U children isExit isMerger marked r (w ++ [c])
          (if marked (w ++ [c]) then k else k + 1)

/-- Alive-leaf weight at full depth `r` (exit/merger subtrees
contribute `0`). -/
def aliveFull (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ)
    (isExit isMerger : List ℕ → Bool) : ℕ → List ℕ → ℝ
  | 0, w => if isExit w ∨ isMerger w then 0 else U w
  | r + 1, w =>
      if isExit w ∨ isMerger w then 0
      else ∑ c ∈ children w,
        aliveFull U children isExit isMerger r (w ++ [c])

variable {U : List ℕ → ℝ} {children : List ℕ → Finset ℕ}
  {isExit isMerger marked : List ℕ → Bool}

/-- H-step over non-exit children, as a named hypothesis shape. -/
def HStep (U : List ℕ → ℝ) (children : List ℕ → Finset ℕ)
    (isExit : List ℕ → Bool) : Prop :=
  ∀ w, ∑ c ∈ children w,
    (if isExit (w ++ [c]) then 0 else U (w ++ [c])) ≤ U w

theorem stopped_nonneg (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      0 ≤ stopped U children isExit marked r w k := by
  intro r
  induction r with
  | zero =>
      intro w k
      simp only [stopped]
      split <;> simp [hUnn w]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [stopped]
          split <;> simp [hUnn w]
      | succ k =>
          simp only [stopped]
          split
          · exact le_refl 0
          · exact Finset.sum_nonneg fun c _ => ih _ _

theorem trueStopped_nonneg (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      0 ≤ trueStopped U children isExit isMerger marked r w k := by
  intro r
  induction r with
  | zero =>
      intro w k
      simp only [trueStopped]
      split <;> simp [hUnn w]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [trueStopped]
          split <;> simp [hUnn w]
      | succ k =>
          simp only [trueStopped]
          split
          · exact le_refl 0
          · exact Finset.sum_nonneg fun c _ => ih _ _

theorem firstMerger_nonneg (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      0 ≤ firstMerger U children isExit isMerger marked r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [firstMerger]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [firstMerger]
      | succ k =>
          simp only [firstMerger]
          split
          · exact le_refl 0
          · split
            · exact hUnn w
            · exact Finset.sum_nonneg fun c _ => ih _ _

theorem aliveFull_nonneg (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ),
      0 ≤ aliveFull U children isExit isMerger r w := by
  intro r
  induction r with
  | zero =>
      intro w
      simp only [aliveFull]
      split <;> simp [hUnn w]
  | succ r ih =>
      intro w
      simp only [aliveFull]
      split
      · exact le_refl 0
      · exact Finset.sum_nonneg fun c _ => ih _

/-- (a), top bound: stopped weight over non-exit paths never
exceeds the node weight, for every horizon and cap. -/
theorem stopped_le (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      stopped U children isExit marked r w k ≤ U w := by
  intro r
  induction r with
  | zero =>
      intro w k
      simp only [stopped]
      split
      · exact hUnn w
      · exact le_refl _
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          simp only [stopped]
          split
          · exact hUnn w
          · exact le_refl _
      | succ k =>
          simp only [stopped]
          split
          · exact hUnn w
          · refine le_trans (Finset.sum_le_sum fun c _ => ?_) (hstep w)
            by_cases hc : isExit (w ++ [c])
            · have h0 : stopped U children isExit marked r (w ++ [c])
                  (if marked (w ++ [c]) then k else k + 1) = 0 := by
                cases r with
                | zero => simp [stopped, hc]
                | succ r =>
                    cases hkk : (if marked (w ++ [c]) then k else k + 1) with
                    | zero => simp [stopped, hc]
                    | succ k' => simp [stopped, hc]
              rw [h0, if_pos hc]
            · rw [if_neg hc]
              exact ih _ _

/-- (a), middle bound: pruning mergers before `tau` can only
decrease the stopped frontier weight. -/
theorem trueStopped_le_stopped (hUnn : ∀ w, 0 ≤ U w) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      trueStopped U children isExit isMerger marked r w k
        ≤ stopped U children isExit marked r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [trueStopped, stopped]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [trueStopped, stopped]
      | succ k =>
          simp only [trueStopped, stopped]
          by_cases hw : isExit w
          · rw [if_pos (Or.inl hw), if_pos hw]
          · rw [if_neg hw]
            by_cases hm : isMerger w
            · rw [if_pos (Or.inr hm)]
              exact Finset.sum_nonneg fun c _ =>
                stopped_nonneg hUnn _ _ _
            · rw [if_neg (by simp [hw, hm])]
              exact Finset.sum_le_sum fun c _ => ih _ _

/-- (a), bottom bound: alive-leaf weight at full depth is at most
the true stopped frontier weight at every cap. -/
theorem aliveFull_le_trueStopped (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      aliveFull U children isExit isMerger r w
        ≤ trueStopped U children isExit isMerger marked r w k := by
  intro r
  induction r with
  | zero =>
      intro w k
      simp only [aliveFull, trueStopped]
      by_cases hw : isExit w ∨ isMerger w
      · rw [if_pos hw]
        split <;> simp [hUnn w]
      · rw [if_neg hw]
        have he : ¬ isExit w := fun h => hw (Or.inl h)
        rw [if_neg he]
  | succ r ih =>
      intro w k
      cases k with
      | zero =>
          -- Stopping node: trueStopped = U w (or 0 if exit);
          -- aliveFull ≤ U w by the same one-step bound as stopped.
          simp only [trueStopped]
          by_cases hw : isExit w ∨ isMerger w
          · have he : isExit w ∨ isMerger w := hw
            simp only [aliveFull]
            rw [if_pos he]
            split <;> simp [hUnn w]
          · have he : ¬ isExit w := fun h => hw (Or.inl h)
            rw [if_neg he]
            simp only [aliveFull]
            rw [if_neg hw]
            refine le_trans (Finset.sum_le_sum fun c _ => ?_) (hstep w)
            by_cases hc : isExit (w ++ [c]) ∨ isMerger (w ++ [c])
            · have h0 : aliveFull U children isExit isMerger r
                  (w ++ [c]) = 0 := by
                cases r with
                | zero => simp [aliveFull, hc]
                | succ r => simp [aliveFull, hc]
              rw [h0]
              split <;> simp [hUnn]
            · have hce : ¬ isExit (w ++ [c]) := fun h => hc (Or.inl h)
              rw [if_neg hce]
              exact le_trans (ih _ 0)
                (by
                  have := stopped_le (children := children)
                    (isExit := isExit) (marked := marked) hUnn hstep
                    r (w ++ [c]) 0
                  have hts : trueStopped U children isExit isMerger
                      marked r (w ++ [c]) 0
                      = stopped U children isExit marked r (w ++ [c]) 0 := by
                    cases r with
                    | zero => rfl
                    | succ r => rfl
                  rw [hts]
                  exact this)
      | succ k =>
          simp only [aliveFull, trueStopped]
          by_cases hw : isExit w ∨ isMerger w
          · rw [if_pos hw, if_pos hw]
          · rw [if_neg hw, if_neg hw]
            exact Finset.sum_le_sum fun c _ => ih _ _

/-- (b) Pruning loss bound: stopped minus true-stopped is at most
the total weight of first-merger nodes before `tau`. -/
theorem stopped_sub_trueStopped_le_firstMerger
    (hUnn : ∀ w, 0 ≤ U w) (hstep : HStep U children isExit) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      stopped U children isExit marked r w k
        - trueStopped U children isExit isMerger marked r w k
        ≤ firstMerger U children isExit isMerger marked r w k := by
  intro r
  induction r with
  | zero => intro w k; simp [stopped, trueStopped, firstMerger]
  | succ r ih =>
      intro w k
      cases k with
      | zero => simp [stopped, trueStopped, firstMerger]
      | succ k =>
          simp only [stopped, trueStopped, firstMerger]
          by_cases hw : isExit w
          · rw [if_pos hw, if_pos (Or.inl hw), if_pos hw]
            simp
          · rw [if_neg hw, if_neg hw]
            by_cases hm : isMerger w
            · rw [if_pos (Or.inr hm), if_pos hm]
              simp only [sub_zero]
              -- stopped at a merger node ≤ U w by stopped_le.
              have h := stopped_le (children := children)
                (isExit := isExit) (marked := marked) hUnn hstep
                (r + 1) w (k + 1)
              simp only [stopped] at h
              rw [if_neg hw] at h
              exact h
            · rw [if_neg (by simp [hw, hm]), if_neg hm,
                ← Finset.sum_sub_distrib]
              exact Finset.sum_le_sum fun c _ => ih _ _

/-- (c) Ratio form: stopped ratio lies in `[0,1]`. -/
theorem stopped_ratio_mem (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) {L K : ℕ}
    (hroot : 0 < U ([] : List ℕ)) :
    stopped U children isExit marked L [] K / U [] ∈ Set.Icc 0 1 := by
  constructor
  · exact div_nonneg (stopped_nonneg hUnn _ _ _) hroot.le
  · rw [div_le_one hroot]
    exact stopped_le hUnn hstep _ _ _

/-- (c) Ratio form: true-stopped ratio lies in `[0,1]`. -/
theorem trueStopped_ratio_mem (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) {L K : ℕ}
    (hroot : 0 < U ([] : List ℕ)) :
    trueStopped U children isExit isMerger marked L [] K / U []
      ∈ Set.Icc 0 1 := by
  constructor
  · exact div_nonneg (trueStopped_nonneg hUnn _ _ _) hroot.le
  · rw [div_le_one hroot]
    exact le_trans (trueStopped_le_stopped hUnn _ _ _)
      (stopped_le hUnn hstep _ _ _)

/-- Guard H-id3': identification is sanctioned only when the
identified weight is at most the sum of preimage weights
(explicit hypothesis); then it does not increase total weight. -/
theorem dedup_le_of_preimage {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (pre : ι → ℝ) (identified rest : ℝ)
    (hpre : ∀ i ∈ s, 0 ≤ pre i)
    (hid : identified ≤ ∑ i ∈ s, pre i) :
    identified + rest ≤ (∑ i ∈ s, pre i) + rest := by
  linarith

/-- Without H-id3', recomputed-weight identification can increase
weight: preimages `1, 1`, recomputed weight `3`. -/
theorem recomputed_identification_counterexample :
    ¬ (3 : ℝ) ≤ 1 + 1 := by norm_num

#print axioms stopped_le
#print axioms trueStopped_le_stopped
#print axioms aliveFull_le_trueStopped
#print axioms stopped_sub_trueStopped_le_firstMerger
#print axioms stopped_ratio_mem
#print axioms trueStopped_ratio_mem
#print axioms dedup_le_of_preimage

end CollatzConjecture.FiniteTreePruning
