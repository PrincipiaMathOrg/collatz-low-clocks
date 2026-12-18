import Collatz.Community.Ledger.WidthForestCore

/-! Stabilization of the BFS width over a finite range does not decide `N`
(n-f9dbfc4c35, sec. 2). For every `D` there is a forest with `R_d^BFS = 1` for all `d ≤ D`
but `|N| = 2`: the second point `0^D 1 0^∞` separates only below depth `D`. -/

namespace CollatzConjecture.WidthForestStab
open Finset WidthForestCore

/-- The point `0^D 1 0^∞`. -/
def e (D : ℕ) : ℕ → Bool := fun n => decide (n = D)

/-- Open nodes: prefixes of `0^∞` or of `e D`. -/
def Op (D d : ℕ) (u : Fin d → Bool) : Prop :=
  (∀ i, u i = false) ∨ ∀ i, u i = e D i

/-- The forest. -/
def G (D : ℕ) : Forest :=
  ⟨Op D, fun _ _u h => h.elim (fun h => Or.inl fun _ => h _) (fun h => Or.inr fun _ => h _)⟩

theorem N_eq (D : ℕ) : N (G D) = {fun _ => false, e D} := by
  ext x
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  change (∀ d, Op D d (fun i => x i)) ↔ _
  constructor
  · intro hx
    by_contra hne
    push Not at hne
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne.1
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne.2
    rcases hx (a + b + 1) with h | h
    · exact ha (h ⟨a, by omega⟩)
    · exact hb (h ⟨b, by omega⟩)
  · rintro (rfl | rfl) d
    · exact Or.inl fun _ => rfl
    · exact Or.inr fun _ => rfl

theorem ncard_N (D : ℕ) : (N (G D)).ncard = 2 := by
  rw [N_eq]
  apply Set.ncard_pair
  intro h
  have := congrFun h D
  simp [e] at this

theorem RB_small (D d : ℕ) (hd : d ≤ D) : RB (G D) d = 1 := by
  classical
  show (univ.filter fun u : Fin d → Bool => Op D d u).card = 1
  rw [card_eq_one]
  refine ⟨fun _ => false, ?_⟩
  ext u
  rw [mem_filter, mem_singleton]
  simp only [mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact funext h
    · funext i
      rw [h i]
      have := i.isLt
      simp only [e, decide_eq_false_iff_not]
      omega
  · rintro rfl; exact Or.inl fun _ => rfl

/-- For every `D`: `R_d^BFS = 1` for all `d ≤ D`, yet `|N| = 2`. -/
theorem stab (D : ℕ) : ∃ H : Forest, (∀ d ≤ D, RB H d = 1) ∧ (N H).ncard = 2 :=
  ⟨G D, fun d hd => RB_small D d hd, ncard_N D⟩

end CollatzConjecture.WidthForestStab
