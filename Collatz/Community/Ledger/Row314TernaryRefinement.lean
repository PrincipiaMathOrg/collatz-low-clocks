import Collatz.Community.Ledger.HeightOneTernaryRefinement
import Collatz.Community.Ledger.Row314OriginalPriceWindow

namespace CollatzConjecture.Row314TernaryRefinement
open Row314CriticalOriginal (old)
open HeightOneTernaryRefinement
open private price_floor from Collatz.Community.Ledger.Row314OriginalPriceWindow

private theorem labels {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (n x : ℕ) :
    P x ↔ P (shortcutStep^[n] x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply];exact (inv x).trans (ih _)

private theorem port {X n : ℕ} (t : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below old P (82+576*t)) (hit : IncomingAt 1029 n (82+576*t) X) :
    P X ↔ P 1 := by
  obtain ⟨A,p,cash,path⟩ := hit.input
  have label := labels inv n A
  rw [path] at label
  exact label.symm.trans (Row314SignBudget.small inv below p (cash.trans (price_floor t)))

theorem payment (t : ℕ) {l u : ℕ} {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : Row314CommonRank.Below old P (82+576*t))
    (lo : IncomingAt 1029 l (82+576*t) (82+576*t))
    (hi : IncomingAt 1029 u (82+576*t) (9*(82+576*t)-1)) :
    (P (82+576*t) ↔ P 1) ∧ (P (9*(82+576*t)-1) ↔ P 1) :=
  ⟨port t inv below lo,port t inv below hi⟩

/-- Both original Three Rows intervals on a common pure ternary refinement. -/
theorem every_progression (v d : ℕ) (pd : 0<d) :
    ∃ h r, r<3^h ∧ ∃ l u, ∀ j,
      let B := 82+576*(v+d*(r+3^h*j))
      IncomingAt 1029 l B B ∧ IncomingAt 1029 u B (9*B-1) ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        Row314CommonRank.Below old P B → ThreeLowPairRank.Q P B := by
  obtain ⟨s,g,eqn,ug⟩ := factor_stride d pd
  have ud : (64*g)%3≠0 := by simpa [Nat.mul_mod] using ug
  obtain ⟨r,hr,l,u,all⟩ := both_ports (82+576*v) (64*g) (s+2) 1029 (by omega) (by omega) ud
  refine ⟨width (s+2) 1029,r,hr,l,u,?_⟩
  intro j
  let z := r+3^width (s+2) 1029*j
  have id : 82+576*(v+d*z) = 82+576*v+3^(s+2)*(64*g)*z := by rw [eqn,pow_add];ring
  obtain ⟨lo,hi⟩ := all j
  have left : IncomingAt 1029 l (82+576*(v+d*z)) (82+576*(v+d*z)) := by rw [id];exact lo
  have right : IncomingAt 1029 u (82+576*(v+d*z)) (9*(82+576*(v+d*z))-1) := by rw [id];exact hi
  refine ⟨left,right,?_⟩
  intro P inv below
  exact (port _ inv below left).trans (port _ inv below right).symm

#print axioms payment
#print axioms every_progression
end CollatzConjecture.Row314TernaryRefinement
