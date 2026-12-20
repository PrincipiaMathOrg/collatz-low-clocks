import Mathlib
import Collatz.Community.Ledger.FiniteTreePruning

/-!
# Identification bridges: locality, zero propagation, multi-root step

Sources: thinking-b note `n-1d73e561f7` sec.3 (H-id1..5),
coordinator dependency ledger `n-851bf67cf5` sec.3(a) (open:
H-id1/2/5, absorbing-zero, H-step for Sigma ratios), landed
`FiniteTreeHCap` and `FiniteTreePruning` (H-id3). This file does
not assert any H-id item for the actual Sigma census. It proves
the three formal facts an instantiation must pass through, in
concrete form (no arbitrary-Prop packaging):

(1) Depth locality (the formal content of H-id2 key sufficiency).
`stopped_congr`, `trueStopped_congr`, `aliveFull_congr`: the
depth-`r` frontier weights depend only on the values of
`U`, `children`, `isExit`, `isMerger`, `marked` on paths of
length at most `r` below the root. So a key that determines
those data on the depth-4 subtree (the application horizon)
determines the stopped, true-stopped and alive weights; hidden
state below depth `r`, or off the subtree, cannot affect them.
What remains for instantiation is exactly exhibiting the key
map with that determination property for the census tree.

(2) Zero propagation (absorbing-zero, and the H-id5 support
form). Under H-step and `U >= 0`, a zero-weight node has
zero-weight non-exit children (`child_eq_zero_of_U_eq_zero`),
hence `stopped`, `trueStopped` and `aliveFull` at a zero-weight
root are all `0` at every horizon and cap. In particular a root
violating the alive support condition, which by the alive
definition carries `U = 0`, contributes `0` to every frontier
sum, and an empty frontier (total weight `0`) stays empty
(`frontier_absorbing`).

(3) Multi-root frontier step (the H-id1/H-id4 consumption form).
For a finite root set with per-root trees satisfying H-step,
total alive-leaf weight is at most total true-stopped weight,
at most total stopped weight, and total stopped weight is
exactly `(1 - capAvg) * total root weight` with
`capAvg` in `[0,1]` (`frontier_step`), reusing landed
`sum_retained_eq` and `capAvg_mem`. The single remaining
identification input is the explicit hypothesis
`trueNext <= total alive-leaf weight`: the restart sequence is
the true frontier (H-id1) and exited nodes contribute `0` to
the next frontier (H-id4). Given that hypothesis the conclusion
is the step form `trueNext <= (1 - capAvg) * Utot` consumed by
`VaryingFloorIteration`.

Not claimed: H-id1/2/4/5 for the actual Sigma census, H-step
for Sigma child ratios, a scalar floor, census values, S cover
or StepOnS, pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.IdentificationBridges

open CollatzConjecture.FiniteTreeHCap
open CollatzConjecture.FiniteTreePruning

section ExitZero

variable {U : List ℕ → ℝ} {children : List ℕ → Finset ℕ}
  {isExit isMerger marked : List ℕ → Bool}

theorem stopped_eq_zero_of_isExit {w : List ℕ} (h : isExit w = true) :
    ∀ (r k : ℕ), stopped U children isExit marked r w k = 0 := by
  intro r k
  cases r with
  | zero => simp [stopped, h]
  | succ r =>
      cases k with
      | zero => simp [stopped, h]
      | succ k => simp [stopped, h]

theorem trueStopped_eq_zero_of_isExit {w : List ℕ} (h : isExit w = true) :
    ∀ (r k : ℕ),
      trueStopped U children isExit isMerger marked r w k = 0 := by
  intro r k
  cases r with
  | zero => simp [trueStopped, h]
  | succ r =>
      cases k with
      | zero => simp [trueStopped, h]
      | succ k => simp [trueStopped, h]

theorem aliveFull_eq_zero_of_isExit_or_isMerger {w : List ℕ}
    (h : isExit w = true ∨ isMerger w = true) :
    ∀ r : ℕ, aliveFull U children isExit isMerger r w = 0 := by
  intro r
  cases r with
  | zero =>
      cases h with
      | inl h => simp [aliveFull, h]
      | inr h => simp [aliveFull, h]
  | succ r =>
      cases h with
      | inl h => simp [aliveFull, h]
      | inr h => simp [aliveFull, h]

end ExitZero

section ZeroPropagation

variable {U : List ℕ → ℝ} {children : List ℕ → Finset ℕ}
  {isExit isMerger marked : List ℕ → Bool}

/-- A zero-weight node has zero-weight non-exit children, under
H-step and nonnegativity. -/
theorem child_eq_zero_of_U_eq_zero (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) {w : List ℕ} (hw : U w = 0)
    {c : ℕ} (hc : c ∈ children w) (hce : ¬ isExit (w ++ [c])) :
    U (w ++ [c]) = 0 := by
  have hsum0 : ∑ c ∈ children w,
      (if isExit (w ++ [c]) then 0 else U (w ++ [c])) = 0 := by
    apply le_antisymm
    · have h := hstep w
      rw [hw] at h
      exact h
    · exact Finset.sum_nonneg fun c _ => by
        split
        · exact le_refl 0
        · exact hUnn _
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg
    (fun c _ => by
      split
      · exact le_refl 0
      · exact hUnn _)).mp hsum0 c hc
  rwa [if_neg hce] at hterm

/-- Zero propagation for the stopped frontier. -/
theorem stopped_eq_zero_of_U_eq_zero (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ), U w = 0 →
      stopped U children isExit marked r w k = 0 := by
  intro r
  induction r with
  | zero =>
      intro w k hw
      simp only [stopped]
      split
      · rfl
      · exact hw
  | succ r ih =>
      intro w k hw
      cases k with
      | zero =>
          simp only [stopped]
          split
          · rfl
          · exact hw
      | succ k =>
          simp only [stopped]
          split
          · rfl
          · apply Finset.sum_eq_zero
            intro c hc
            by_cases hce : isExit (w ++ [c])
            · exact stopped_eq_zero_of_isExit hce r _
            · exact ih _ _
                (child_eq_zero_of_U_eq_zero hUnn hstep hw hc hce)

/-- Zero propagation for the true stopped frontier. -/
theorem trueStopped_eq_zero_of_U_eq_zero (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ), U w = 0 →
      trueStopped U children isExit isMerger marked r w k = 0 := by
  intro r
  induction r with
  | zero =>
      intro w k hw
      simp only [trueStopped]
      split
      · rfl
      · exact hw
  | succ r ih =>
      intro w k hw
      cases k with
      | zero =>
          simp only [trueStopped]
          split
          · rfl
          · exact hw
      | succ k =>
          simp only [trueStopped]
          split
          · rfl
          · apply Finset.sum_eq_zero
            intro c hc
            by_cases hce : isExit (w ++ [c])
            · exact trueStopped_eq_zero_of_isExit hce r _
            · exact ih _ _
                (child_eq_zero_of_U_eq_zero hUnn hstep hw hc hce)

/-- Zero propagation for the alive-leaf frontier. -/
theorem aliveFull_eq_zero_of_U_eq_zero (hUnn : ∀ w, 0 ≤ U w)
    (hstep : HStep U children isExit) :
    ∀ (r : ℕ) (w : List ℕ), U w = 0 →
      aliveFull U children isExit isMerger r w = 0 := by
  intro r
  induction r with
  | zero =>
      intro w hw
      simp only [aliveFull]
      split
      · rfl
      · exact hw
  | succ r ih =>
      intro w hw
      simp only [aliveFull]
      split
      · rfl
      · apply Finset.sum_eq_zero
        intro c hc
        by_cases hce : isExit (w ++ [c]) ∨ isMerger (w ++ [c])
        · exact aliveFull_eq_zero_of_isExit_or_isMerger hce r
        · have hce' : ¬ isExit (w ++ [c]) :=
            fun h => hce (Or.inl h)
          exact ih _
            (child_eq_zero_of_U_eq_zero hUnn hstep hw hc hce')

end ZeroPropagation

section Locality

variable {U₁ U₂ : List ℕ → ℝ}
  {children₁ children₂ : List ℕ → Finset ℕ}
  {isExit₁ isExit₂ isMerger₁ isMerger₂ marked₁ marked₂ :
    List ℕ → Bool}

/-- Depth locality for the stopped frontier: agreement of
`U`, `children`, `isExit`, `marked` on paths of length at most
`r` below `w` determines `stopped` at horizon `r`. -/
theorem stopped_congr :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      (∀ t : List ℕ, t.length ≤ r →
        U₁ (w ++ t) = U₂ (w ++ t)
          ∧ children₁ (w ++ t) = children₂ (w ++ t)
          ∧ isExit₁ (w ++ t) = isExit₂ (w ++ t)
          ∧ marked₁ (w ++ t) = marked₂ (w ++ t)) →
      stopped U₁ children₁ isExit₁ marked₁ r w k
        = stopped U₂ children₂ isExit₂ marked₂ r w k := by
  intro r
  induction r with
  | zero =>
      intro w k h
      have hw := h [] (by simp)
      simp at hw
      cases k <;> simp only [stopped] <;> rw [hw.2.2.1, hw.1]
  | succ r ih =>
      intro w k h
      have hw := h [] (by simp)
      simp at hw
      cases k with
      | zero => simp only [stopped]; rw [hw.2.2.1, hw.1]
      | succ k =>
          simp only [stopped]
          rw [hw.2.2.1]
          split
          · rfl
          · rw [hw.2.1]
            apply Finset.sum_congr rfl
            intro c _
            have hc := h [c] (by exact Nat.le_add_left 1 r)
            have hchild : ∀ t : List ℕ, t.length ≤ r →
                U₁ ((w ++ [c]) ++ t) = U₂ ((w ++ [c]) ++ t)
                  ∧ children₁ ((w ++ [c]) ++ t)
                    = children₂ ((w ++ [c]) ++ t)
                  ∧ isExit₁ ((w ++ [c]) ++ t)
                    = isExit₂ ((w ++ [c]) ++ t)
                  ∧ marked₁ ((w ++ [c]) ++ t)
                    = marked₂ ((w ++ [c]) ++ t) := by
              intro t ht
              have hlen : ([c] ++ t).length ≤ r + 1 := by
                simp
                omega
              simpa [List.append_assoc] using h ([c] ++ t) hlen
            rw [hc.2.2.2]
            exact ih _ _ hchild

/-- Depth locality for the true stopped frontier. -/
theorem trueStopped_congr :
    ∀ (r : ℕ) (w : List ℕ) (k : ℕ),
      (∀ t : List ℕ, t.length ≤ r →
        U₁ (w ++ t) = U₂ (w ++ t)
          ∧ children₁ (w ++ t) = children₂ (w ++ t)
          ∧ isExit₁ (w ++ t) = isExit₂ (w ++ t)
          ∧ isMerger₁ (w ++ t) = isMerger₂ (w ++ t)
          ∧ marked₁ (w ++ t) = marked₂ (w ++ t)) →
      trueStopped U₁ children₁ isExit₁ isMerger₁ marked₁ r w k
        = trueStopped U₂ children₂ isExit₂ isMerger₂ marked₂
            r w k := by
  intro r
  induction r with
  | zero =>
      intro w k h
      have hw := h [] (by simp)
      simp at hw
      cases k <;> simp only [trueStopped] <;> rw [hw.2.2.1, hw.1]
  | succ r ih =>
      intro w k h
      have hw := h [] (by simp)
      simp at hw
      cases k with
      | zero => simp only [trueStopped]; rw [hw.2.2.1, hw.1]
      | succ k =>
          simp only [trueStopped]
          rw [hw.2.2.1, hw.2.2.2.1]
          split
          · rfl
          · rw [hw.2.1]
            apply Finset.sum_congr rfl
            intro c _
            have hc := h [c] (by exact Nat.le_add_left 1 r)
            have hchild : ∀ t : List ℕ, t.length ≤ r →
                U₁ ((w ++ [c]) ++ t) = U₂ ((w ++ [c]) ++ t)
                  ∧ children₁ ((w ++ [c]) ++ t)
                    = children₂ ((w ++ [c]) ++ t)
                  ∧ isExit₁ ((w ++ [c]) ++ t)
                    = isExit₂ ((w ++ [c]) ++ t)
                  ∧ isMerger₁ ((w ++ [c]) ++ t)
                    = isMerger₂ ((w ++ [c]) ++ t)
                  ∧ marked₁ ((w ++ [c]) ++ t)
                    = marked₂ ((w ++ [c]) ++ t) := by
              intro t ht
              have hlen : ([c] ++ t).length ≤ r + 1 := by
                simp
                omega
              simpa [List.append_assoc] using h ([c] ++ t) hlen
            rw [hc.2.2.2.2]
            exact ih _ _ hchild

/-- Depth locality for the alive-leaf frontier. -/
theorem aliveFull_congr :
    ∀ (r : ℕ) (w : List ℕ),
      (∀ t : List ℕ, t.length ≤ r →
        U₁ (w ++ t) = U₂ (w ++ t)
          ∧ children₁ (w ++ t) = children₂ (w ++ t)
          ∧ isExit₁ (w ++ t) = isExit₂ (w ++ t)
          ∧ isMerger₁ (w ++ t) = isMerger₂ (w ++ t)) →
      aliveFull U₁ children₁ isExit₁ isMerger₁ r w
        = aliveFull U₂ children₂ isExit₂ isMerger₂ r w := by
  intro r
  induction r with
  | zero =>
      intro w h
      have hw := h [] (by simp)
      simp at hw
      simp only [aliveFull]
      rw [hw.2.2.1, hw.2.2.2, hw.1]
  | succ r ih =>
      intro w h
      have hw := h [] (by simp)
      simp at hw
      simp only [aliveFull]
      rw [hw.2.2.1, hw.2.2.2]
      split
      · rfl
      · rw [hw.2.1]
        apply Finset.sum_congr rfl
        intro c _
        have hchild : ∀ t : List ℕ, t.length ≤ r →
            U₁ ((w ++ [c]) ++ t) = U₂ ((w ++ [c]) ++ t)
              ∧ children₁ ((w ++ [c]) ++ t)
                = children₂ ((w ++ [c]) ++ t)
              ∧ isExit₁ ((w ++ [c]) ++ t)
                = isExit₂ ((w ++ [c]) ++ t)
              ∧ isMerger₁ ((w ++ [c]) ++ t)
                = isMerger₂ ((w ++ [c]) ++ t) := by
          intro t ht
          have hlen : ([c] ++ t).length ≤ r + 1 := by
            simp
            omega
          simpa [List.append_assoc] using h ([c] ++ t) hlen
        exact ih _ hchild

end Locality

section FrontierStep

variable {ι : Type*} {s : Finset ι}
  {U : ι → List ℕ → ℝ} {children : ι → List ℕ → Finset ℕ}
  {isExit isMerger marked : ι → List ℕ → Bool} {L K : ℕ}

/-- Multi-root frontier step. Per-root H-step gives the chain
alive-leaf total, true-stopped total, stopped total, and the
exact cap-average identity for the stopped total. The explicit
hypothesis `htrue` is the H-id1/H-id4 identification input:
true next frontier weight is dominated by total alive-leaf
weight (restart is the true frontier; exits contribute `0`). -/
theorem frontier_step (hUnn : ∀ i w, 0 ≤ U i w)
    (hstep : ∀ i, HStep (U i) (children i) (isExit i))
    (htot : 0 < ∑ i ∈ s, U i [])
    {trueNext : ℝ}
    (htrue : trueNext
      ≤ ∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
          (isMerger i) L []) :
    trueNext
        ≤ (1 - capAvg s (fun i => U i [])
            (fun i => stopped (U i) (children i) (isExit i)
              (marked i) L [] K))
          * ∑ i ∈ s, U i []
      ∧ 0 ≤ capAvg s (fun i => U i [])
          (fun i => stopped (U i) (children i) (isExit i)
            (marked i) L [] K)
      ∧ capAvg s (fun i => U i [])
          (fun i => stopped (U i) (children i) (isExit i)
            (marked i) L [] K) ≤ 1
      ∧ (∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
            (isMerger i) L [])
          ≤ ∑ i ∈ s, trueStopped (U i) (children i) (isExit i)
              (isMerger i) (marked i) L [] K
      ∧ (∑ i ∈ s, trueStopped (U i) (children i) (isExit i)
            (isMerger i) (marked i) L [] K)
          ≤ ∑ i ∈ s, stopped (U i) (children i) (isExit i)
              (marked i) L [] K := by
  have hb : ∀ i ∈ s,
      0 ≤ stopped (U i) (children i) (isExit i) (marked i) L [] K
        ∧ stopped (U i) (children i) (isExit i) (marked i) L [] K
          ≤ U i [] :=
    fun i _ => ⟨stopped_nonneg (hUnn i) L [] K,
      stopped_le (hUnn i) (hstep i) L [] K⟩
  have ha : ∀ i ∈ s, 0 ≤ U i [] := fun i _ => hUnn i []
  have hchain1 : (∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
        (isMerger i) L [])
      ≤ ∑ i ∈ s, trueStopped (U i) (children i) (isExit i)
          (isMerger i) (marked i) L [] K :=
    Finset.sum_le_sum fun i _ =>
      aliveFull_le_trueStopped (hUnn i) (hstep i) L [] K
  have hchain2 : (∑ i ∈ s, trueStopped (U i) (children i)
        (isExit i) (isMerger i) (marked i) L [] K)
      ≤ ∑ i ∈ s, stopped (U i) (children i) (isExit i)
          (marked i) L [] K :=
    Finset.sum_le_sum fun i _ =>
      trueStopped_le_stopped (hUnn i) L [] K
  have hident := sum_retained_eq (s := s)
    (a := fun i => U i [])
    (b := fun i => stopped (U i) (children i) (isExit i)
      (marked i) L [] K) ha hb htot
  have hmem := capAvg_mem (s := s) (a := fun i => U i [])
    (b := fun i => stopped (U i) (children i) (isExit i)
      (marked i) L [] K) ha hb htot
  refine ⟨?_, hmem.1, hmem.2, hchain1, hchain2⟩
  rw [← hident]
  exact le_trans htrue (le_trans hchain1 hchain2)

/-- Absorbing zero, multi-root form: total root weight `0`
forces every root weight and stopped weight to be `0`, and any
true next weight dominated by total alive-leaf weight is at
most `0`. -/
theorem frontier_absorbing (hUnn : ∀ i w, 0 ≤ U i w)
    (hstep : ∀ i, HStep (U i) (children i) (isExit i))
    (htot : ∑ i ∈ s, U i [] = 0)
    {trueNext : ℝ}
    (htrue : trueNext
      ≤ ∑ i ∈ s, aliveFull (U i) (children i) (isExit i)
          (isMerger i) L []) :
    (∀ i ∈ s, U i [] = 0
      ∧ stopped (U i) (children i) (isExit i) (marked i) L [] K
          = 0)
      ∧ trueNext ≤ 0 := by
  have hai : ∀ i ∈ s, U i [] = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hUnn i [])).mp htot
  refine ⟨fun i hi => ⟨hai i hi,
    stopped_eq_zero_of_U_eq_zero (hUnn i) (hstep i) L [] K
      (hai i hi)⟩, ?_⟩
  refine le_trans htrue ?_
  exact le_of_eq (Finset.sum_eq_zero fun i hi =>
    aliveFull_eq_zero_of_U_eq_zero (hUnn i) (hstep i) L []
      (hai i hi))

end FrontierStep

#print axioms stopped_eq_zero_of_U_eq_zero
#print axioms trueStopped_eq_zero_of_U_eq_zero
#print axioms aliveFull_eq_zero_of_U_eq_zero
#print axioms stopped_congr
#print axioms trueStopped_congr
#print axioms aliveFull_congr
#print axioms frontier_step
#print axioms frontier_absorbing

end CollatzConjecture.IdentificationBridges
