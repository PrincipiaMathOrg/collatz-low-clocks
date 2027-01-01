import Collatz.Community.Ledger.WidthForestCore

/-! Counterexamples for the BFS width (n-f9dbfc4c35, sec. 2).

In the abstract forest model, `N` finite does NOT force `R_d^BFS → |N|`. The open nodes
`0^d` and `0^j 1 0^m` (`m ≤ j`) form a hereditary forest with `N = {0^∞}`, but
`R_(2k+1)^BFS ≥ k+1`. Open cylinders missing `N` accumulate at the point `0^∞ ∈ N`, so the
compactness step only works for limit points outside `N`. Finite-depth exceedance
`R_d^BFS > |N|` therefore proves nothing, and neither does stabilization over a finite range
(`stab`). -/

namespace CollatzConjecture.WidthForestCounter
open Finset WidthForestCore

/-- Open nodes: all zeros, or a single one at `j` followed by at most `j` zeros. -/
def Op (d : ℕ) (u : Fin d → Bool) : Prop :=
  (∀ i, u i = false) ∨ ∃ j : Fin d, u j = true ∧ (∀ i, i ≠ j → u i = false) ∧ d ≤ 2 * j + 1

lemma Op_here (d : ℕ) (u : Fin (d + 1) → Bool) (h : Op (d + 1) u) : Op d (Fin.init u) := by
  rcases h with h | ⟨j, hj, ho, hd⟩
  · exact Or.inl fun i => h _
  · by_cases hjd : (j : ℕ) = d
    · exact Or.inl fun i => ho _ fun e => by
        have := congrArg Fin.val e; simp at this; omega
    · refine Or.inr ⟨⟨j, by omega⟩, ?_, fun i hi => ho _ fun e => hi ?_, by simp; omega⟩
      · show u (Fin.castSucc ⟨j, _⟩) = true
        rw [show (Fin.castSucc ⟨j, _⟩ : Fin (d + 1)) = j from Fin.ext rfl]; exact hj
      · exact Fin.ext (by have := congrArg Fin.val e; simpa using this)

/-- The forest. -/
def F : Forest := ⟨Op, Op_here⟩

theorem N_eq : N F = {fun _ => false} := by
  ext x
  rw [Set.mem_singleton_iff]
  change (∀ d, Op d (fun i => x i)) ↔ _
  constructor
  · intro hx
    funext k
    by_contra hk
    have hk' : x k = true := by simpa using hk
    rcases hx (2 * k + 2) with h | ⟨j, hj, ho, hd⟩
    · have h0 : x k = false := h ⟨k, by omega⟩
      rw [hk'] at h0; exact Bool.noConfusion h0
    · have hjk : (j : ℕ) = k := by
        by_contra hne
        have h0 : x k = false := ho ⟨k, by omega⟩ fun e => hne (by rw [← e])
        rw [hk'] at h0; exact Bool.noConfusion h0
      omega
  · rintro rfl d; exact Or.inl fun _ => rfl

theorem ncard_N : (N F).ncard = 1 := by rw [N_eq]; simp

/-- `R_(2k+1)^BFS ≥ k + 1`, although `|N| = 1`. -/
theorem RB_large (k : ℕ) : k + 1 ≤ RB F (2 * k + 1) := by
  classical
  let g : ℕ → Fin (2 * k + 1) → Bool := fun j i => decide ((i : ℕ) = k + j)
  have := card_le_card_of_injOn g (s := range (k + 1))
    (t := univ.filter fun u => Op (2 * k + 1) u) ?_ ?_
  · rw [card_range] at this; exact this
  · intro j hj
    have hj' : j < k + 1 := by simpa using hj
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, Or.inr ⟨⟨k + j, by omega⟩, by simp [g], fun i hi => ?_, ?_⟩⟩
    · simp only [g, decide_eq_false_iff_not]
      exact fun e => hi (Fin.ext e)
    · show 2 * k + 1 ≤ 2 * (k + j) + 1; omega
  · intro a ha b hb e
    have ha' : a < k + 1 := by simpa using ha
    have := congrFun e ⟨k + a, by omega⟩
    simp only [g, decide_true] at this
    have := of_decide_eq_true this.symm
    omega

/-- The finite-`N` limit clause fails in the abstract model. -/
theorem not_eventually : ¬ ∃ D, ∀ d ≥ D, RB F d = (N F).ncard := by
  rintro ⟨D, hD⟩
  have h1 := hD (2 * (D + 1) + 1) (by omega)
  have h2 := RB_large (D + 1)
  rw [ncard_N] at h1
  rw [h1] at h2
  omega

/-- Abstract refutation: there is a forest with finite `N` whose BFS width does not settle
at `|N|`. -/
theorem refute : ¬ ∀ G : Forest, (N G).Finite → ∃ D, ∀ d ≥ D, RB G d = (N G).ncard :=
  fun h => not_eventually (h F (by rw [N_eq]; exact Set.finite_singleton _))

end CollatzConjecture.WidthForestCounter
