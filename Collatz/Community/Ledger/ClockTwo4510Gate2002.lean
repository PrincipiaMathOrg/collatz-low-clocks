import Collatz.Community.Ledger.TriplingInitialInterval38
namespace CollatzConjecture.ClockTwo4510Gate2002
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

theorem clockTwo4510EvenK128TernaryGate2002 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (t : ℕ) (adm : t%9=3)
    (h₁ : (2002+524288*t)%4782969≠1) (h₂ : (2002+524288*t)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (4510+1179648*t)) :
    P (4510+1179648*t) ↔ P (9*(4510+1179648*t)-1) := by
  have lo : P (4510+1179648*t) ↔ P (6101+1594323*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 4510 17 177147 6101 9 t (by decide) (by decide)
  have hi : P (40589+10616832*t) ↔ P (226+59049*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 40589 17 729 226 81 t (by decide) (by decide)
  have la : P (2002+524288*t) ↔ P (6101+1594323*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 2002 19 1594323 6101 1 t (by decide) (by decide)
  have ha : P (18017+4718592*t) ↔ P (226+59049*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 18017 19 6561 226 9 t (by decide) (by decide)
  have ext : extendedTriplingWeight (2002+524288*t)=2002+524288*t := by
    simp only [extendedTriplingWeight]; split_ifs <;> omega
  have light := hw.2.2 (2002+524288*t) ext (Or.inl (by omega)) (by omega)
  have gate := below (2002+524288*t) (by omega) (by omega) (lt_of_le_of_lt light
    (lt_of_lt_of_le (by omega : 2002+524288*t<4510+1179648*t) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  rw [show 9*(2002+524288*t)-1=18017+4718592*t by omega] at gate
  rw [show 9*(4510+1179648*t)-1=40589+10616832*t by omega]
  exact lo.trans (la.symm.trans (gate.trans (ha.trans hi.symm)))
#print axioms clockTwo4510EvenK128TernaryGate2002
end CollatzConjecture.ClockTwo4510Gate2002
