import Collatz.Community.Ledger.TriplingLow0BinaryPredecessorReturn

/-! # Two predecessor returns in the capped binary window

At `u = 5477 + 9216*j`, the earlier edges at `b = 1733 + 2916*j` and
`3*b` lead to a four-step ordinary return. Both physical labels then fall
under the existing bound at the same `u`. The previous window theorem
supplies the return at every index on its own progression.
-/

namespace CollatzConjecture.TriplingLow0PredecessorUnion

private theorem ordinary_paths (j : ℕ) :
    let B := 10954+18432*j
    let t := 1027+1728*j
    let b := 1733+2916*j
    shortcutStep^[5] B = t ∧ shortcutStep^[5] (9*B-1) = 81*t-5 ∧
      shortcutStep^[4] (4*b-1) = 3899+6561*j := by
  have lo := shortcutIterate_add_pow 5 10 (342+576*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (3080+5184*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  have last := shortcutIterate_add_pow 4 3 (433+729*j)
  rw [show shortcutStep^[4] 3=2 by decide, show shortcutSlope 4 3=9 by decide] at last
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show 10954+18432*j=10+2^5*(342+576*j) by omega, lo]
    omega
  · rw [show 9*(10954+18432*j)-1=25+2^5*(3080+5184*j) by omega, hi]
    omega
  · rw [show 4*(1733+2916*j)-1=3+2^4*(433+729*j) by omega, last]
    omega

private theorem edge_on_second_progression {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (earlier : SparseBinaryDiagonal.Earlier P (5477+9216*j)) :
    PhysicalBinaryWindow.Edge P (5477+9216*j) := by
  let u := 5477+9216*j
  let t := 1027+1728*j
  let b := 1733+2916*j
  let N := 3899+6561*j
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
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (10954+18432*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(10954+18432*j)-1)
  have last_label := TrivialCycleLadder.label_iterate inv 4 (4*(1733+2916*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  rw [last] at last_label
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u]; omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=10954+18432*j by dsimp [u]; omega]
  exact lower_label.trans (common.trans (last_label.symm.trans (chain.trans upper_label.symm)))

/-- The two proven index progressions can be omitted from the hard-unit tests
at every denominator and cap, with the original recovery on all covered indices. -/
theorem window_of_predecessor_union
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨
        (∃ j : ℕ, u = 3173 + 4608 * j) ∨
        (∃ j : ℕ, u = 5477 + 9216 * j))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0BinaryPredecessorReturn.window_of_predecessor_returns hp d cap
    (fun u => covered u ∨ ∃ j : ℕ, u = 5477+9216*j)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,rfl⟩
    · exact recover u positive price old earlier
    · exact edge_on_second_progression inv j earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second
    · exact Or.inl (Or.inl old)
    · exact Or.inr first
    · exact Or.inl (Or.inr second)

#print axioms window_of_predecessor_union

end CollatzConjecture.TriplingLow0PredecessorUnion
