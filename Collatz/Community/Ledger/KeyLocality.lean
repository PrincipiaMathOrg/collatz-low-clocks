import Mathlib
import Collatz.Community.Ledger.IdentificationBridges

/-!
# Key-pattern locality: equal depth-`r` patterns, equal frontier

Follow-on to `IdentificationBridges` (depth locality, H-id2 form).
That file compares two data sets at one root. The census
instantiation needs the two-root form: two roots `w₁`, `w₂` in
one tree whose `U`, `children`, `isExit`, `isMerger`, `marked`
agree on every path of length at most `r` below the root have
equal stopped, true-stopped and alive frontier weights at
horizon `r` (`stopped_eq_of_agree`, `trueStopped_eq_of_agree`,
`aliveFull_eq_of_agree`).

Key form (the H-id2 consumption interface): if the data factor
through a key map `key` — `U w = U' (key w)` and likewise for
`children`, `isExit`, `isMerger`, `marked` — and the key
patterns agree below the two roots to depth `r`
(`key (w₁ ++ t) = key (w₂ ++ t)` for `t.length ≤ r`), then the
frontier weights at the two roots are equal
(`stopped_eq_of_key`, `trueStopped_eq_of_key`,
`aliveFull_eq_of_key`). In the application `r = 4`: a census
key determining the depth-4 pattern determines the frontier
weight, so the weight is a function of the key pattern alone.

Not claimed: that any concrete census key has the determination
property, H-id1/2/4/5 for the actual Sigma census, H-step for
Sigma child ratios, a scalar floor, S cover or StepOnS,
pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.KeyLocality

open CollatzConjecture.FiniteTreePruning

section TwoRoot

variable {U : List ℕ → ℝ} {children : List ℕ → Finset ℕ}
  {isExit isMerger marked : List ℕ → Bool}

/-- Two-root depth locality for the stopped frontier. -/
theorem stopped_eq_of_agree :
    ∀ (r : ℕ) (w₁ w₂ : List ℕ) (k : ℕ),
      (∀ t : List ℕ, t.length ≤ r →
        U (w₁ ++ t) = U (w₂ ++ t)
          ∧ children (w₁ ++ t) = children (w₂ ++ t)
          ∧ isExit (w₁ ++ t) = isExit (w₂ ++ t)
          ∧ marked (w₁ ++ t) = marked (w₂ ++ t)) →
      stopped U children isExit marked r w₁ k
        = stopped U children isExit marked r w₂ k := by
  intro r
  induction r with
  | zero =>
      intro w₁ w₂ k h
      have hw := h [] (by simp)
      simp at hw
      cases k <;> simp only [stopped] <;> rw [hw.2.2.1, hw.1]
  | succ r ih =>
      intro w₁ w₂ k h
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
                U ((w₁ ++ [c]) ++ t) = U ((w₂ ++ [c]) ++ t)
                  ∧ children ((w₁ ++ [c]) ++ t)
                    = children ((w₂ ++ [c]) ++ t)
                  ∧ isExit ((w₁ ++ [c]) ++ t)
                    = isExit ((w₂ ++ [c]) ++ t)
                  ∧ marked ((w₁ ++ [c]) ++ t)
                    = marked ((w₂ ++ [c]) ++ t) := by
              intro t ht
              have hlen : ([c] ++ t).length ≤ r + 1 := by
                simp
                omega
              simpa [List.append_assoc] using h ([c] ++ t) hlen
            rw [hc.2.2.2]
            exact ih _ _ _ hchild

/-- Two-root depth locality for the true stopped frontier. -/
theorem trueStopped_eq_of_agree :
    ∀ (r : ℕ) (w₁ w₂ : List ℕ) (k : ℕ),
      (∀ t : List ℕ, t.length ≤ r →
        U (w₁ ++ t) = U (w₂ ++ t)
          ∧ children (w₁ ++ t) = children (w₂ ++ t)
          ∧ isExit (w₁ ++ t) = isExit (w₂ ++ t)
          ∧ isMerger (w₁ ++ t) = isMerger (w₂ ++ t)
          ∧ marked (w₁ ++ t) = marked (w₂ ++ t)) →
      trueStopped U children isExit isMerger marked r w₁ k
        = trueStopped U children isExit isMerger marked r w₂ k := by
  intro r
  induction r with
  | zero =>
      intro w₁ w₂ k h
      have hw := h [] (by simp)
      simp at hw
      cases k <;> simp only [trueStopped] <;> rw [hw.2.2.1, hw.1]
  | succ r ih =>
      intro w₁ w₂ k h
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
                U ((w₁ ++ [c]) ++ t) = U ((w₂ ++ [c]) ++ t)
                  ∧ children ((w₁ ++ [c]) ++ t)
                    = children ((w₂ ++ [c]) ++ t)
                  ∧ isExit ((w₁ ++ [c]) ++ t)
                    = isExit ((w₂ ++ [c]) ++ t)
                  ∧ isMerger ((w₁ ++ [c]) ++ t)
                    = isMerger ((w₂ ++ [c]) ++ t)
                  ∧ marked ((w₁ ++ [c]) ++ t)
                    = marked ((w₂ ++ [c]) ++ t) := by
              intro t ht
              have hlen : ([c] ++ t).length ≤ r + 1 := by
                simp
                omega
              simpa [List.append_assoc] using h ([c] ++ t) hlen
            rw [hc.2.2.2.2]
            exact ih _ _ _ hchild

/-- Two-root depth locality for the alive-leaf frontier. -/
theorem aliveFull_eq_of_agree :
    ∀ (r : ℕ) (w₁ w₂ : List ℕ),
      (∀ t : List ℕ, t.length ≤ r →
        U (w₁ ++ t) = U (w₂ ++ t)
          ∧ children (w₁ ++ t) = children (w₂ ++ t)
          ∧ isExit (w₁ ++ t) = isExit (w₂ ++ t)
          ∧ isMerger (w₁ ++ t) = isMerger (w₂ ++ t)) →
      aliveFull U children isExit isMerger r w₁
        = aliveFull U children isExit isMerger r w₂ := by
  intro r
  induction r with
  | zero =>
      intro w₁ w₂ h
      have hw := h [] (by simp)
      simp at hw
      simp only [aliveFull]
      rw [hw.2.2.1, hw.2.2.2, hw.1]
  | succ r ih =>
      intro w₁ w₂ h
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
            U ((w₁ ++ [c]) ++ t) = U ((w₂ ++ [c]) ++ t)
              ∧ children ((w₁ ++ [c]) ++ t)
                = children ((w₂ ++ [c]) ++ t)
              ∧ isExit ((w₁ ++ [c]) ++ t)
                = isExit ((w₂ ++ [c]) ++ t)
              ∧ isMerger ((w₁ ++ [c]) ++ t)
                = isMerger ((w₂ ++ [c]) ++ t) := by
          intro t ht
          have hlen : ([c] ++ t).length ≤ r + 1 := by
            simp
            omega
          simpa [List.append_assoc] using h ([c] ++ t) hlen
        exact ih _ _ hchild

end TwoRoot

section KeyForm

variable {κ : Type*} {key : List ℕ → κ}
  {U' : κ → ℝ} {children' : κ → Finset ℕ}
  {isExit' isMerger' marked' : κ → Bool}

/-- Key form, stopped frontier: data factoring through `key`
plus equal depth-`r` key patterns give equal stopped weights. -/
theorem stopped_eq_of_key {r : ℕ} {w₁ w₂ : List ℕ} {k : ℕ}
    (h : ∀ t : List ℕ, t.length ≤ r →
      key (w₁ ++ t) = key (w₂ ++ t)) :
    stopped (fun w => U' (key w)) (fun w => children' (key w))
        (fun w => isExit' (key w)) (fun w => marked' (key w))
        r w₁ k
      = stopped (fun w => U' (key w)) (fun w => children' (key w))
          (fun w => isExit' (key w)) (fun w => marked' (key w))
          r w₂ k :=
  stopped_eq_of_agree r w₁ w₂ k fun t ht => by
    rw [h t ht]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- Key form, true stopped frontier. -/
theorem trueStopped_eq_of_key {r : ℕ} {w₁ w₂ : List ℕ} {k : ℕ}
    (h : ∀ t : List ℕ, t.length ≤ r →
      key (w₁ ++ t) = key (w₂ ++ t)) :
    trueStopped (fun w => U' (key w)) (fun w => children' (key w))
        (fun w => isExit' (key w)) (fun w => isMerger' (key w))
        (fun w => marked' (key w)) r w₁ k
      = trueStopped (fun w => U' (key w))
          (fun w => children' (key w)) (fun w => isExit' (key w))
          (fun w => isMerger' (key w)) (fun w => marked' (key w))
          r w₂ k :=
  trueStopped_eq_of_agree r w₁ w₂ k fun t ht => by
    rw [h t ht]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Key form, alive-leaf frontier. -/
theorem aliveFull_eq_of_key {r : ℕ} {w₁ w₂ : List ℕ}
    (h : ∀ t : List ℕ, t.length ≤ r →
      key (w₁ ++ t) = key (w₂ ++ t)) :
    aliveFull (fun w => U' (key w)) (fun w => children' (key w))
        (fun w => isExit' (key w)) (fun w => isMerger' (key w))
        r w₁
      = aliveFull (fun w => U' (key w))
          (fun w => children' (key w)) (fun w => isExit' (key w))
          (fun w => isMerger' (key w)) r w₂ :=
  aliveFull_eq_of_agree r w₁ w₂ fun t ht => by
    rw [h t ht]
    exact ⟨rfl, rfl, rfl, rfl⟩

end KeyForm

#print axioms stopped_eq_of_agree
#print axioms trueStopped_eq_of_agree
#print axioms aliveFull_eq_of_agree
#print axioms stopped_eq_of_key
#print axioms trueStopped_eq_of_key
#print axioms aliveFull_eq_of_key

end CollatzConjecture.KeyLocality
