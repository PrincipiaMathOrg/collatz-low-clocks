import Collatz.Community.Ledger.TriplingLow0SmallerOrdinaryMeet

/-! # The physical tensor frontier in the binary-edge induction

At every index u = 31397+36864j, three strictly earlier binary edges connect
q = 32w−1 to t = 256w−1, where w = 23+27j. The ordinary upper meet then
gives the physical comparison at the original parent 2u.

The coordinating root identified the physical progression and the paired
review supplied the three earlier indices. The earlier-edge hypothesis is
the explicit induction hypothesis for this complete family.
-/

namespace CollatzConjecture.TriplingLow0TensorFrontier

private theorem iterate_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (a x : ℕ) : P x ↔ P (shortcutStep^[a] x) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

/-- HOHHH and OHOOH, respectively, at the two physical inputs. -/
private theorem physical_words (j : ℕ) :
    let B := 62794+73728*j
    let t := 256*(23+27*j)-1
    shortcutStep^[5] B = t ∧ shortcutStep^[5] (9*B-1) = 81*t-5 := by
  have lower := shortcutIterate_add_pow 5 10 (1962+2304*j)
  rw [show shortcutStep^[5] 10=1 by decide +kernel,
      show shortcutSlope 5 10=3 by decide +kernel] at lower
  have upper := shortcutIterate_add_pow 5 25 (17660+20736*j)
  rw [show shortcutStep^[5] 25=22 by decide +kernel,
      show shortcutSlope 5 25=27 by decide +kernel] at upper
  dsimp only
  constructor
  · rw [show 62794+73728*j=10+2^5*(1962+2304*j) by omega, lower]
    omega
  · rw [show 9*(62794+73728*j)-1=25+2^5*(17660+20736*j) by omega, upper]
    omega

/-- The full frontier is paid by the earlier-edge hypothesis at the original binary index. -/
theorem tensor_frontier_of_earlier {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (j : ℕ)
    (earlier : ∀ z : ℕ, 0 < z → z < 31397 + 36864 * j →
      (P (4 * z - 1) ↔ P (8 * z - 1))) :
    P (62794 + 73728 * j) ↔ P (9 * (62794 + 73728 * j) - 1) := by
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) := by
    by_cases zero : n=0
    · subst n
      simp [shortcutStep]
    · exact hp n (Nat.pos_of_ne_zero zero)
  let w := 23+27*j
  let t := 256*w-1
  let q := 32*w-1
  let B := 62794+73728*j
  have hw : 0<w := by dsimp [w]; omega
  have e8 := earlier (8*w) (by omega) (by dsimp [w]; omega)
  have e16 := earlier (16*w) (by omega) (by dsimp [w]; omega)
  have e32 := earlier (32*w) (by omega) (by dsimp [w]; omega)
  simp only [← Nat.mul_assoc] at e8 e16 e32
  have chain : P q ↔ P t := e8.trans (e16.trans e32)
  have meet := (TriplingLow0SmallerOrdinaryMeet.smaller_ordinary_meet w hw).2.1
  change shortcutStep^[8] (81*t-5) = shortcutStep^[5] q at meet
  have top := iterate_label inv 8 (81*t-5)
  rw [meet] at top
  have top_q : P (81*t-5) ↔ P q := top.trans (iterate_label inv 5 q).symm
  obtain ⟨lo,hi⟩ := physical_words j
  change shortcutStep^[5] B=t at lo
  change shortcutStep^[5] (9*B-1)=81*t-5 at hi
  have left := iterate_label inv 5 B
  have right := iterate_label inv 5 (9*B-1)
  rw [lo] at left
  rw [hi] at right
  exact left.trans (chain.symm.trans (top_q.symm.trans right.symm))

#print axioms tensor_frontier_of_earlier

end CollatzConjecture.TriplingLow0TensorFrontier
