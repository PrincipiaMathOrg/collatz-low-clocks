import Collatz.Community.Ledger.TriplingLow0PredecessorUnion

/-! # The binary predecessor return at indices 869 + 18432j

The physical upper arm reaches 24b−1 with b = 275 + 5832j. Two earlier edges
lead back to 4b−1, and the ordinary word OOHOH sends it to 928 + 19683j.
The same earlier-label bound pays this endpoint and the lower physical arm.
-/

namespace CollatzConjecture.TriplingLow0PredecessorSix

private theorem ordinary_paths (j : ℕ) :
    let B := 1738+36864*j
    let t := 163+3456*j
    let b := 275+5832*j
    shortcutStep^[5] B = t ∧ shortcutStep^[5] (9*B-1) = 81*t-5 ∧
      shortcutStep^[5] (4*b-1) = 928+19683*j := by
  have lo := shortcutIterate_add_pow 5 10 (54+1152*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (488+10368*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  have last := shortcutIterate_add_pow 5 11 (34+729*j)
  rw [show shortcutStep^[5] 11=10 by decide, show shortcutSlope 5 11=27 by decide] at last
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1738+36864*j=10+2^5*(54+1152*j) by omega, lo]
    omega
  · rw [show 9*(1738+36864*j)-1=25+2^5*(488+10368*j) by omega, hi]
    omega
  · rw [show 4*(275+5832*j)-1=11+2^5*(34+729*j) by omega, last]
    omega

private theorem edge_on_six {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (earlier : SparseBinaryDiagonal.Earlier P (869+18432*j)) :
    PhysicalBinaryWindow.Edge P (869+18432*j) := by
  let u := 869+18432*j
  let t := 163+3456*j
  let b := 275+5832*j
  let N := 928+19683*j
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e3
  simp only [← Nat.mul_assoc] at e3
  have positive : 0 < b := by dsimp [b]; omega
  have middle := inv (8*b-1)
  rw [show shortcutStep (8*b-1)=12*b-1 by
    rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
    omega] at middle
  have upper := inv (81*t-5)
  rw [show shortcutStep (81*t-5)=24*b-1 by
    rw [TowerJumpIsCollatz.ss_even _ (by dsimp [t]; omega)]
    dsimp [b,t]
    omega] at upper
  have chain : P (4*b-1) ↔ P (81*t-5) :=
    eb.trans (middle.trans (e3.trans upper.symm))
  have margin : 8*(N+1)<9*u := by dsimp [N,u]; omega
  have bank : PhysicalBinaryWindow.Window P 9 (8*(N+1)) :=
    fun z zp price => earlier z zp (by omega)
  have paid := PhysicalBinaryWindow.labels_through inv N bank
  have common : P t ↔ P N :=
    (paid t (by dsimp [t]; omega) (by dsimp [t,N]; omega)).trans
      (paid N (by dsimp [N]; omega) le_rfl).symm
  obtain ⟨lo, hi, last⟩ := ordinary_paths j
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (1738+36864*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(1738+36864*j)-1)
  have last_label := TrivialCycleLadder.label_iterate inv 5 (4*(275+5832*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  rw [last] at last_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u]; omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=1738+36864*j by dsimp [u]; omega]
  exact lower_label.trans (common.trans (last_label.symm.trans (chain.trans upper_label.symm)))

/-- The existing two-family window recovery also admits every index on the
third progression, for arbitrary denominator, cap and original covered predicate. -/
theorem window_of_predecessor_six
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨
        (∃ j : ℕ, u = 3173 + 4608 * j) ∨
        (∃ j : ℕ, u = 5477 + 9216 * j) ∨
        (∃ j : ℕ, u = 869 + 18432 * j))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorUnion.window_of_predecessor_union hp d cap
    (fun u => covered u ∨ ∃ j : ℕ, u = 869+18432*j)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,rfl⟩
    · exact recover u positive price old earlier
    · exact edge_on_six inv j earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second | six
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr second)
    · exact Or.inl (Or.inr six)

#print axioms window_of_predecessor_six

end CollatzConjecture.TriplingLow0PredecessorSix
