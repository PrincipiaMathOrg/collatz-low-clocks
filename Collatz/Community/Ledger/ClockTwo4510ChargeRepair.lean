import Collatz.Community.Ledger.TriplingInitialInterval38
namespace CollatzConjecture.ClockTwo4510ChargeRepair
open Function

private theorem orbit4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem row4 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a h p b s t : ℕ) (e : shortcutStep^[h] a=b) (f : shortcutSlope h a=p) :
    P (a+2^h*(s*t)) ↔ P (b+p*(s*t)) := by
  have ht := orbit4 hp h (a+2^h*(s*t))
  rwa [shortcutIterate_add_pow,e,f] at ht

theorem clockTwo4510EvenK128TThreeModEightyOneChargeRepair {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (u : ℕ) (below : TriplingAgreementBelowWith W P (3543454+95551488*u)) :
    P (3543454+95551488*u) ↔ P (9*(3543454+95551488*u)-1) := by
  have r0 : P (3543454+95551488*u) ↔ P (4789070+129140163*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 3543454 17 177147 4789070 729 u (by decide) (by decide)
  have r1 : P (31891085+859963392*u) ↔ P (177373+4782969*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 31891085 17 729 177373 6561 u (by decide) (by decide)
  have r2 : P (885862+23887872*u) ↔ P (59125+1594323*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 885862 15 2187 59125 729 u (by decide) (by decide)
  have r3 : P (7972757+214990848*u) ↔ P (177373+4782969*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 7972757 15 729 177373 6561 u (by decide) (by decide)
  have r4 : P (3149758+84934656*u) ↔ P (1596368+43046721*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 3149758 20 531441 1596368 81 u (by decide) (by decide)
  have r5 : P (28347821+764411904*u) ↔ P (59125+1594323*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 28347821 20 2187 59125 729 u (by decide) (by decide)
  have r6 : P (131239+3538944*u) ↔ P (1596374+43046721*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 131239 17 1594323 1596374 27 u (by decide) (by decide)
  have r7 : P (1181150+31850496*u) ↔ P (4789070+129140163*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 1181150 17 531441 4789070 243 u (by decide) (by decide)
  have r8 : P (2657611+71663616*u) ↔ P (1596374+43046721*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 2657611 15 19683 1596374 2187 u (by decide) (by decide)
  have r9 : P (23918498+644972544*u) ↔ P (1596368+43046721*u) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 23918498 15 2187 1596368 19683 u (by decide) (by decide)
  have g0 : P (885862+23887872*u) ↔ P (7972757+214990848*u) := by
    have ext : extendedTriplingWeight (885862+23887872*u)=885862+23887872*u := by
      simp only [extendedTriplingWeight]; split_ifs <;> omega
    have light := hw.2.2 (885862+23887872*u) ext (Or.inl (by omega)) (by omega)
    rw [show 7972757+214990848*u=9*(885862+23887872*u)-1 by omega]
    exact below _ (by omega) (by omega) (lt_of_le_of_lt light
      (lt_of_lt_of_le (by omega : 885862+23887872*u<3543454+95551488*u) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have g1 : P (3149758+84934656*u) ↔ P (28347821+764411904*u) := by
    have ext : extendedTriplingWeight (3149758+84934656*u)=3149758+84934656*u := by
      simp only [extendedTriplingWeight]; split_ifs <;> omega
    have light := hw.2.2 (3149758+84934656*u) ext (Or.inl (by omega)) (by omega)
    rw [show 28347821+764411904*u=9*(3149758+84934656*u)-1 by omega]
    exact below _ (by omega) (by omega) (lt_of_le_of_lt light
      (lt_of_lt_of_le (by omega : 3149758+84934656*u<3543454+95551488*u) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have g2 : P (131239+3538944*u) ↔ P (1181150+31850496*u) := by
    have ext : extendedTriplingWeight (131239+3538944*u)=131239+3538944*u := by
      simp only [extendedTriplingWeight]; split_ifs <;> omega
    have light := hw.2.2 (131239+3538944*u) ext (Or.inl (by omega)) (by omega)
    rw [show 1181150+31850496*u=9*(131239+3538944*u)-1 by omega]
    exact below _ (by omega) (by omega) (lt_of_le_of_lt light
      (lt_of_lt_of_le (by omega : 131239+3538944*u<3543454+95551488*u) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have g3 : P (2657611+71663616*u) ↔ P (23918498+644972544*u) := by
    have ext : extendedTriplingWeight (2657611+71663616*u)=2657611+71663616*u := by
      simp only [extendedTriplingWeight]; split_ifs <;> omega
    have light := hw.2.2 (2657611+71663616*u) ext (Or.inl (by omega)) (by omega)
    rw [show 23918498+644972544*u=9*(2657611+71663616*u)-1 by omega]
    exact below _ (by omega) (by omega) (lt_of_le_of_lt light
      (lt_of_lt_of_le (by omega : 2657611+71663616*u<3543454+95551488*u) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  rw [show 9*(3543454+95551488*u)-1=31891085+859963392*u by omega]
  exact (r0.trans (r7.symm.trans (g2.symm.trans (r6.trans (r8.symm.trans (g3.trans r9)))))).trans
    (r1.trans (r3.symm.trans (g0.symm.trans (r2.trans (r5.symm.trans (g1.symm.trans r4)))))).symm

#print axioms clockTwo4510EvenK128TThreeModEightyOneChargeRepair
end CollatzConjecture.ClockTwo4510ChargeRepair
