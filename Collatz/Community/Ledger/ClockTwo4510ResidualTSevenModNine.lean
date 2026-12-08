import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.ClockTwo4510ResidualTSevenModNine
open Function

private theorem orbitLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem wordLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a h p b s t : ℕ) (e : shortcutStep^[h] a=b) (f : shortcutSlope h a=p) :
    P (a+2^h*(s*t)) ↔ P (b+p*(s*t)) := by
  have ht := orbitLabel hp h (a+2^h*(s*t))
  rwa [shortcutIterate_add_pow,e,f] at ht

private theorem recoverParameter (t r : ℕ) (hit : (2003+524288*t)%4782969=r) :
    t%4782969=(1497515*r+4181987)%4782969 := by
  have div := Nat.mod_add_div (2003+524288*t) 4782969
  have eq : t+4782969*(628+164151*t) =
      (1497515*r+4181987)+4782969*(1497515*((2003+524288*t)/4782969)) := by omega
  calc
    t%4782969 = (t+4782969*(628+164151*t))%4782969 := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = ((1497515*r+4181987)+4782969*(1497515*((2003+524288*t)/4782969)))%4782969 :=
      congrArg (fun n : ℕ => n%4782969) eq
    _ = _ := Nat.add_mul_mod_self_left _ _ _

/-- At the original parent price, with both exceptional parameter classes retained. -/
theorem clockTwo4510ResidualTSevenModNineTwoGateTransfer {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : t%9=7) (hOne : t%4782969≠896533) (hNeg : t%4782969≠2639077)
    (below : TriplingAgreementBelowWith W P (4510+1179648*t)) :
    P (4510+1179648*t) ↔ P (9*(4510+1179648*t)-1) := by
  have exc1 : (2003+524288*t)%4782969≠1 := fun h => hOne (recoverParameter t 1 h)
  have exc2 : (2003+524288*t)%4782969≠4782952 := fun h => hNeg (recoverParameter t 4782952 h)
  have lo : P (4510+1179648*t) ↔ P (6101+1594323*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using
      wordLabel hp 4510 17 177147 6101 9 t (by decide) (by decide)
  have hi : P (40589+10616832*t) ↔ P (226+59049*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using
      wordLabel hp 40589 17 729 226 81 t (by decide) (by decide)
  have al : P (2003+524288*t) ↔ P (6101+1594323*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using
      wordLabel hp 2003 19 1594323 6101 1 t (by decide) (by decide)
  have au : P (18026+4718592*t) ↔ P (76+19683*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using
      wordLabel hp 18026 19 2187 76 9 t (by decide) (by decide)
  have dl : P (1126+294912*t) ↔ P (76+19683*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using
      wordLabel hp 1126 15 2187 76 9 t (by decide) (by decide)
  have du : P (10133+2654208*t) ↔ P (226+59049*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using
      wordLabel hp 10133 15 729 226 81 t (by decide) (by decide)
  have agate : P (2003+524288*t) ↔ P (18026+4718592*t) := by
    have plain : extendedTriplingWeight (2003+524288*t)=2003+524288*t := by
      simp only [extendedTriplingWeight]; split_ifs <;> omega
    have light := hw.2.2 (2003+524288*t) plain (Or.inl (by omega)) (by omega)
    rw [show 18026+4718592*t=9*(2003+524288*t)-1 by omega]
    exact below _ (by omega) (by omega) (lt_of_le_of_lt light
      (lt_of_lt_of_le (by omega : 2003+524288*t<4510+1179648*t) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have dgate : P (1126+294912*t) ↔ P (10133+2654208*t) := by
    have plain : extendedTriplingWeight (1126+294912*t)=1126+294912*t := by
      simp only [extendedTriplingWeight]; split_ifs <;> omega
    have light := hw.2.2 (1126+294912*t) plain (Or.inl (by omega)) (by omega)
    rw [show 10133+2654208*t=9*(1126+294912*t)-1 by omega]
    exact below _ (by omega) (by omega) (lt_of_le_of_lt light
      (lt_of_lt_of_le (by omega : 1126+294912*t<4510+1179648*t) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  rw [show 9*(4510+1179648*t)-1=40589+10616832*t by omega]
  exact lo.trans (al.symm.trans (agate.trans (au.trans (dl.symm.trans (dgate.trans (du.trans hi.symm))))))
#print axioms clockTwo4510ResidualTSevenModNineTwoGateTransfer
end CollatzConjecture.ClockTwo4510ResidualTSevenModNine
