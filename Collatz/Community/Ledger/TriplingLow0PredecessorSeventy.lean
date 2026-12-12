import Collatz.Community.Ledger.TriplingLow0PredecessorSix

/-! # The binary predecessor return at indices 10085 + 36864j

Two earlier edges reduce the physical upper arm to 4b-1. The ordinary word
OOH reaches 8v-1, and the third earlier edge reaches 4v-1. The original
earlier-label bank pays both this endpoint and the lower physical arm.
-/

namespace CollatzConjecture.TriplingLow0PredecessorSeventy

private theorem ordinary_paths (j : ℕ) :
    let B := 20170+73728*j
    let t := 1891+6912*j
    let b := 3191+11664*j
    let v := 1795+6561*j
    shortcutStep^[5] B = t ∧ shortcutStep^[5] (9*B-1) = 81*t-5 ∧
      shortcutStep^[3] (4*b-1) = 8*v-1 := by
  have lo := shortcutIterate_add_pow 5 10 (630+2304*j)
  rw [show shortcutStep^[5] 10=1 by decide, show shortcutSlope 5 10=3 by decide] at lo
  have hi := shortcutIterate_add_pow 5 25 (5672+20736*j)
  rw [show shortcutStep^[5] 25=22 by decide, show shortcutSlope 5 25=27 by decide] at hi
  have last := shortcutIterate_add_pow 3 3 (1595+5832*j)
  rw [show shortcutStep^[3] 3=4 by decide, show shortcutSlope 3 3=9 by decide] at last
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [show 20170+73728*j=10+2^5*(630+2304*j) by omega, lo]
    omega
  · rw [show 9*(20170+73728*j)-1=25+2^5*(5672+20736*j) by omega, hi]
    omega
  · rw [show 4*(3191+11664*j)-1=3+2^3*(1595+5832*j) by omega, last]
    omega

private theorem edge_on_seventy {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j : ℕ) (earlier : SparseBinaryDiagonal.Earlier P (10085+36864*j)) :
    PhysicalBinaryWindow.Edge P (10085+36864*j) := by
  let u := 10085+36864*j
  let t := 1891+6912*j
  let b := 3191+11664*j
  let v := 1795+6561*j
  let N := 7179+26244*j
  change SparseBinaryDiagonal.Earlier P u at earlier
  have eb := earlier b (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  have e3 := earlier (3*b) (by dsimp [b]; omega) (by dsimp [b,u]; omega)
  have ev := earlier v (by dsimp [v]; omega) (by dsimp [v,u]; omega)
  unfold PhysicalBinaryWindow.Edge at eb e3 ev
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
  have lower_label := TrivialCycleLadder.label_iterate inv 5 (20170+73728*j)
  have upper_label := TrivialCycleLadder.label_iterate inv 5 (9*(20170+73728*j)-1)
  have last_label := TrivialCycleLadder.label_iterate inv 3 (4*(3191+11664*j)-1)
  rw [lo] at lower_label
  rw [hi] at upper_label
  rw [last] at last_label
  have final_label : P (4*b-1) ↔ P N := by
    rw [show N=4*v-1 by dsimp [N,v]; omega]
    exact last_label.trans ev.symm
  apply (PhysicalBinaryRank.physical_substitution inv (by dsimp [u]; omega : u%72=5) earlier).mp
  change P (2*u) ↔ P (9*(2*u)-1)
  rw [show 2*u=20170+73728*j by dsimp [u]; omega]
  exact lower_label.trans (common.trans (final_label.symm.trans (chain.trans upper_label.symm)))

/-- Add the complete k=70 mod 256 predecessor family to the inherited window
recovery, preserving the caller's denominator, cap and covered predicate. -/
theorem window_of_predecessor_seventy
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (d cap : ℕ) (covered : ℕ → Prop)
    (recover : ∀ u : ℕ, 0 < u → d * u ≤ cap → covered u →
      SparseBinaryDiagonal.Earlier P u → PhysicalBinaryWindow.Edge P u)
    (test : PhysicalBinaryRank.UnitWindow P d cap
      (fun u => covered u ∨
        (∃ j : ℕ, u = 3173 + 4608 * j) ∨
        (∃ j : ℕ, u = 5477 + 9216 * j) ∨
        (∃ j : ℕ, u = 869 + 18432 * j) ∨
        (∃ j : ℕ, u = 10085 + 36864 * j))) :
    PhysicalBinaryWindow.Window P d cap := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  apply TriplingLow0PredecessorSix.window_of_predecessor_six hp d cap
    (fun u => covered u ∨ ∃ j : ℕ, u = 10085+36864*j)
  · intro u positive price branch earlier
    rcases branch with old | ⟨j,rfl⟩
    · exact recover u positive price old earlier
    · exact edge_on_seventy inv j earlier
  · intro s w odd unit crest price uncovered
    apply test s w odd unit crest price
    intro branch
    apply uncovered
    rcases branch with old | first | second | six | seventy
    · exact Or.inl (Or.inl old)
    · exact Or.inr (Or.inl first)
    · exact Or.inr (Or.inr (Or.inl second))
    · exact Or.inr (Or.inr (Or.inr six))
    · exact Or.inl (Or.inr seventy)

#print axioms window_of_predecessor_seventy

end CollatzConjecture.TriplingLow0PredecessorSeventy
