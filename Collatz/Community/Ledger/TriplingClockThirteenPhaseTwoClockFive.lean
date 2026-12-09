import Collatz.Community.Ledger.TriplingCrossClockSignedFold

/-! The two arms of a clock-five parent reach consecutive integers after
five simultaneous shortcuts. For two physically admitted ternary bands the
clock-thirteen signed donor gives exactly this pair at the original budget. -/
namespace CollatzConjecture.TriplingClockThirteenPhaseTwoClockFive
open Function

private theorem label {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y r : ℕ} (h : shortcutStep^[r] x=y) : P x ↔ P y := by
  subst y
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The clock-floor identity and both ordinary arms of the affine helper.
The floor is exact whenever the common lower endpoint is even. -/
theorem clockFiveSteps (j : ℕ) :
    (27*(32*j+19)=1+2^5*(27*j+16)) ∧
    shortcutStep^[5] (32*j+19)=27*j+17 ∧
    shortcutStep^[5] (9*(32*j+19)-1)=27*j+16 ∧
    shortcutStep^[6] (2*(32*j+19))=27*j+17 ∧
    shortcutStep^[6] (9*(2*(32*j+19))-1)=27*j+16 := by
  have l : 32*j+19=19+2^5*j := by omega
  have u : 9*(32*j+19)-1=170+2^5*(9*j) := by omega
  have l' : 2*(32*j+19)=38+2^6*j := by omega
  have u' : 9*(2*(32*j+19))-1=341+2^6*(9*j) := by omega
  refine ⟨by omega,?_,?_,?_,?_⟩
  · rw [l,shortcutIterate_add_pow,show shortcutStep^[5] 19=17 by decide,
      show shortcutSlope 5 19=27 by decide];omega
  · rw [u,shortcutIterate_add_pow,show shortcutStep^[5] 170=16 by decide,
      show shortcutSlope 5 170=3 by decide];omega
  · rw [l',shortcutIterate_add_pow,show shortcutStep^[6] 38=17 by decide,
      show shortcutSlope 6 38=27 by decide];omega
  · rw [u',shortcutIterate_add_pow,show shortcutStep^[6] 341=16 by decide,
      show shortcutSlope 6 341=3 by decide];omega

/-- Evenness of the lower endpoint makes the displayed cofactor odd,
so both candidate helpers have exact clock five. -/
theorem exactClockFive (j : ℕ) (even : (27*j+17)%2=0) :
    Odd (32*j+19) ∧ Odd (27*j+16) ∧ 3^3*(32*j+19)=1+2^5*(27*j+16) := by
  refine ⟨Nat.odd_iff.mpr (by omega),Nat.odd_iff.mpr (by omega),by omega⟩

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {C : ℕ}
    (binary : C%16=3 ∨ C%16=6)
    (one : C%4782969≠1) (minus : C%4782969≠4782952) : W C≤C := by
  have h4 : C%4≠1 := by clear * - binary;omega
  have h16 : C%16≠1 := by clear * - binary;omega
  have h8 : C%8192≠2031 := by clear * - binary;omega
  have h18 : C%262144≠194543 := by clear * - binary;omega
  have h1 : C%1099511627776≠1099511627775 := by clear * - binary;omega
  have h2 : C%1099511627776≠1099511627768 := by clear * - binary;omega
  have h3 : C%1099511627776≠1099511627759 := by clear * - binary;omega
  have top : C%1099511627776≠0 := by clear * - binary;omega
  apply hw.2.2 C _ (.inl h4) h18
  simp [extendedTriplingWeight,h8,h16,h1,h2,h3,top,one,minus]

private theorem strip {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (r u : ℕ) : P (2^r*u) ↔ P u := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- Original-parent descent on B=136 or 163 modulo 243. Multiplying the
parent by four or eight gives the listed two ternary surcharge exceptions. -/
theorem phaseTwoClockFiveBands {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d u v : ℕ} (depth : 3≤d)
    (base : B=2^d*u) (physical : 3^(d+2)*u=1+2^13*v) (odd : Odd v)
    (band : (B%243=136 ∧ (4*B)%129140163≠58 ∧ (4*B)%129140163≠129139735) ∨
            (B%243=163 ∧ (8*B)%129140163≠89 ∧ (8*B)%129140163≠129139766))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  let h := d-3
  let Z := 2^h*u
  have form : B=8*Z := by
    rw [base,show d=3+h by dsimp [h];omega,pow_add]
    dsimp only [Z]
    ring
  have ternary : B%27=1 := by clear * - band;omega
  let j := B/216
  have brep : B=136+216*j := by dsimp only [j];clear * - form ternary;omega
  have zrep : Z=27*j+17 := by clear * - brep form;omega
  have hu : 0<u := by by_contra! n; simp [Nat.eq_zero_of_le_zero n] at physical <;> omega
  have near := TriplingCrossClockSignedFold.signedSite hp TriplingCrossClockSignedFold.clock13 hu odd
    (show 3^(h+5)*u=1+2^13*v by rwa [show h+5=d+2 by dsimp [h];omega])
  change P (Z-1) ↔ P v at near
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) (Or.inl rfl) physical
  rw [←base] at upper
  have lower : P B ↔ P Z := by
    rw [form]
    exact strip hp 3 Z
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have hsteps := clockFiveSteps j
  have choose : ∃ C, C%9=1 ∧ 0<C ∧ W C<W B ∧ (P C ↔ P Z) ∧ (P (9*C-1) ↔ P (Z-1)) := by
    rcases band with ⟨r,a,b⟩|⟨r,a,b⟩
    · let C := 32*j+19
      have eq : 27*C+31=4*B := by dsimp only [C];clear * - brep;omega
      have pay := light hw (C:=C) (Or.inl (by dsimp only [C];omega))
        (by clear * - eq a;omega) (by clear * - eq b;omega)
      refine ⟨C,by clear * - eq r;omega,by dsimp only [C];omega,
        (pay.trans_lt (by clear * - eq;omega : C<B)).trans_le rank,?_,?_⟩
      · exact label hp ((hsteps.2.1).trans zrep.symm)
      · exact label hp ((hsteps.2.2.1).trans (by clear * - zrep;omega))
    · let C := 2*(32*j+19)
      have eq : 27*C+62=8*B := by dsimp only [C];clear * - brep;omega
      have pay := light hw (C:=C) (Or.inr (by dsimp only [C];omega))
        (by clear * - eq a;omega) (by clear * - eq b;omega)
      refine ⟨C,by clear * - eq r;omega,by dsimp only [C];omega,
        (pay.trans_lt (by clear * - eq;omega : C<B)).trans_le rank,?_,?_⟩
      · exact label hp ((hsteps.2.2.2.1).trans zrep.symm)
      · exact label hp ((hsteps.2.2.2.2).trans (by clear * - zrep;omega))
  obtain ⟨C,adm,pos,price,cL,cU⟩ := choose
  exact lower.trans (cL.symm.trans ((below C pos adm price).trans (cU.trans (near.trans upper.symm))))

#print axioms exactClockFive
#print axioms clockFiveSteps
#print axioms phaseTwoClockFiveBands
end CollatzConjecture.TriplingClockThirteenPhaseTwoClockFive
