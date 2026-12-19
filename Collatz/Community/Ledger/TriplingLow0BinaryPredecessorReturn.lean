import Collatz.Community.Ledger.PhysicalBinaryRank

/-! # A predecessor return in the capped binary-window induction

At every index `u = 3173 + 4608*j`, three earlier edges and the existing
label bound recover the physical comparison at `2*u`. The canonical window
induction can therefore omit these indices from its remaining unit tests.
-/

namespace CollatzConjecture.TriplingLow0BinaryPredecessorReturn

open private fill_units from Collatz.Community.Ledger.PhysicalBinaryRank

private theorem physical_paths (j : ℕ) :
    let B := 6346+9216*j
    let t := 595+864*j
    shortcutStep^[5] B=t ∧ shortcutStep^[5] (9*B-1)=81*t-5 := by
  have lo := shortcutIterate_add_pow 5 10 (198+288*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (1784+2592*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  dsimp only
  constructor
  · rw [show 6346+9216*j=10+2^5*(198+288*j) by omega, lo]
    omega
  · rw [show 9*(6346+9216*j)-1=25+2^5*(1784+2592*j) by omega, hi]
    omega

private theorem physical_return {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (earlier : SparseBinaryDiagonal.Earlier P (3173+4608*j)) :
    P (6346+9216*j) ↔ P (9*(6346+9216*j)-1) := by
  let u := 3173+4608*j
  let t := 595+864*j
  let b := 502+729*j
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  have e2 := earlier (2*b) (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  have e6 := earlier (6*b) (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e2 e6
  simp only [← Nat.mul_assoc] at e2 e6
  have pos : 0<b := by dsimp [b]; omega
  have bridge : shortcutStep (16*b-1) = 24*b-1 := by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega
  have step := inv (16*b-1)
  rw [bridge] at step
  have chain : P (4*b-1) ↔ P (48*b-1) := eb.trans (e2.trans (step.trans e6))
  have half : shortcutStep (81*t-5) = 48*b-1 := by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [t,b]
    omega
  have top := inv (81*t-5)
  rw [half] at top
  have margin : 8*((4*b-1)+1)<9*u := by dsimp [b,u]; omega
  have bank : PhysicalBinaryWindow.Window P 9 (8*((4*b-1)+1)) :=
    fun z zp price => earlier z zp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv (4*b-1) bank
  have common : P t ↔ P (4*b-1) :=
    (paid t (by dsimp [t]; omega) (by dsimp [t,b]; omega)).trans
      (paid (4*b-1) (by omega) le_rfl).symm
  obtain ⟨lo,hi⟩ := physical_paths j
  have left := TrivialCycleLadder.label_iterate inv 5 (6346+9216*j)
  have right := TrivialCycleLadder.label_iterate inv 5 (9*(6346+9216*j)-1)
  rw [lo] at left
  rw [hi] at right
  exact left.trans (common.trans (chain.trans (top.symm.trans right.symm)))

private theorem edge_return {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (earlier : SparseBinaryDiagonal.Earlier P (3173+4608*j)) :
    PhysicalBinaryWindow.Edge P (3173+4608*j) := by
  apply (PhysicalBinaryRank.physical_substitution inv (by omega : (3173+4608*j)%72=5) earlier).mp
  change P (2*(3173+4608*j)) ↔ P (9*(2*(3173+4608*j))-1)
  rw [show 2*(3173+4608*j)=6346+9216*j by omega]
  exact physical_return inv j earlier

/-- The original recovery function and the reduced hard-unit test fill the same
window at every denominator and cap. All other uncovered hard indices retain their test. -/
theorem window_of_predecessor_returns
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨ ∃ j : ℕ, u = 3173 + 4608 * j)) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply fill_units inv _ test
  intro u positive price branch earlier
  rcases branch with old | ⟨j, rfl⟩
  · exact recover u positive price old earlier
  · exact edge_return inv j earlier

#print axioms window_of_predecessor_returns

end CollatzConjecture.TriplingLow0BinaryPredecessorReturn
