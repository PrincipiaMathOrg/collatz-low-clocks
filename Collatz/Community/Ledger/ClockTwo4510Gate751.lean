import Collatz.Community.Ledger.TriplingInitialInterval38
namespace CollatzConjecture.ClockTwo4510Gate751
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

theorem clockTwo4510EvenK128TernaryGate751 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (t : ℕ) (adm : t%3=2)
    (h₁ : (751+196608*t)%4782969≠1) (h₂ : (751+196608*t)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (4510+1179648*t)) :
    P (4510+1179648*t) ↔ P (9*(4510+1179648*t)-1) := by
  have lo : P (4510+1179648*t) ↔ P (6101+1594323*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 4510 17 177147 6101 9 t (by decide) (by decide)
  have hi : P (40589+10616832*t) ↔ P (226+59049*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 40589 17 729 226 81 t (by decide) (by decide)
  have la : P (751+196608*t) ↔ P (6101+1594323*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 751 16 531441 6101 3 t (by decide) (by decide)
  have ha : P (6758+1769472*t) ↔ P (226+59049*t) := by
    simpa only [← Nat.mul_assoc,Nat.reduceMul,Nat.reducePow] using row4 hp 6758 16 2187 226 27 t (by decide) (by decide)
  have ext : extendedTriplingWeight (751+196608*t)=751+196608*t := by
    simp only [extendedTriplingWeight]; split_ifs <;> omega
  have light := hw.2.2 (751+196608*t) ext (Or.inl (by omega)) (by omega)
  have gate := below (751+196608*t) (by omega) (by omega) (lt_of_le_of_lt light
    (lt_of_lt_of_le (by omega : 751+196608*t<4510+1179648*t) ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  rw [show 9*(751+196608*t)-1=6758+1769472*t by omega] at gate
  rw [show 9*(4510+1179648*t)-1=40589+10616832*t by omega]
  exact lo.trans (la.symm.trans (gate.trans (ha.trans hi.symm)))
#print axioms clockTwo4510EvenK128TernaryGate751
end CollatzConjecture.ClockTwo4510Gate751
