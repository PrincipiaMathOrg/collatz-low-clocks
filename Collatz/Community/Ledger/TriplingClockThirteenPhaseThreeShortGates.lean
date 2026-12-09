-- Source by @kolpakovalexander (findings note n-59385abda9), submitted unchanged.
import Collatz.Community.Ledger.TriplingClockThirteenPhaseThreeBand

/-! Two original-budget gates for upper clock thirteen in the third phase.
The child is twice or four times (B−1)/27. Its lower arm reaches B/64+1,
while its upper arm meets the clock-thirteen signed donor B/2−1. -/
namespace CollatzConjecture.TriplingClockThirteenPhaseThreeShortGates
open Function
set_option maxHeartbeats 4000000

private theorem label {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y r : ℕ} (h : shortcutStep^[r] x=y) : P x ↔ P y := by
  subst y
  induction r with
  | zero => rfl
  | succ r ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {C : ℕ}
    (binary : C%16=10 ∨ C%16=4)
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

private theorem affineSteps (seed stride time output slope j : ℕ)
    (orbit : shortcutStep^[time] seed=output) (oddSlope : shortcutSlope time seed=slope) :
    shortcutStep^[time] (seed+2^time*(stride*j))=output+slope*(stride*j) := by
  rw [shortcutIterate_add_pow,orbit,oddSlope]

/-- Common endpoint and upper-arm identities on B=2944+3456j. -/
theorem shortGateSteps (j : ℕ) :
    (let C := 109+128*j
     let Q := 46+54*j
     let S := 1471+1728*j
     shortcutStep^[7] (2*C)=Q+1 ∧ shortcutStep^[8] (4*C)=Q+1 ∧
       shortcutStep^[2] (18*C-1)=S ∧ shortcutStep^[4] (36*C-1)=shortcutStep S) := by
  dsimp only
  have a := affineSteps 218 2 7 47 27 j (by decide) (by decide)
  have b := affineSteps 436 2 8 47 27 j (by decide) (by decide)
  have c := affineSteps 1961 576 2 1471 3 j (by decide) (by decide)
  have e := affineSteps 3923 288 4 2207 9 j (by decide) (by decide)
  have f := affineSteps 1471 864 1 2207 3 j (by decide) (by decide)
  simp only [Function.iterate_one] at f
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 2*(109+128*j)=218+2^7*(2*j) by omega,a];omega
  · rw [show 4*(109+128*j)=436+2^8*(2*j) by omega,b];omega
  · rw [show 18*(109+128*j)-1=1961+2^2*(576*j) by omega,c];omega
  have stepE : shortcutStep^[4] (36*(109+128*j)-1)=2207+2592*j := by
    rw [show 36*(109+128*j)-1=3923+2^4*(288*j) by omega,e];omega
  have stepF : shortcutStep (1471+1728*j)=2207+2592*j := by
    rw [show 1471+1728*j=1471+2^1*(864*j) by omega,f];omega
  exact stepE.trans stepF.symm

/-- Two disjoint physical bands. The gate's two ternary surcharge residues are
given after multiplying the parent by two or four. -/
theorem phaseThreeShortGateBands {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {B d u v : ℕ} (depth : 7≤d)
    (base : B=2^d*u) (physical : 3^(d+3)*u=1+2^13*v) (odd : Odd v)
    (band : (B%243=136 ∧ (2*B)%129140163≠29 ∧ (2*B)%129140163≠129139706) ∨
            (B%243=190 ∧ (4*B)%129140163≠31 ∧ (4*B)%129140163≠129139708))
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  let h := d-1
  let Z := 2^h*u
  have form : B=2*Z := by
    rw [base,show d=1+h by dsimp [h];omega,pow_add]
    dsimp only [Z];ring
  have binary : B=128*(2^(d-7)*u) := by
    rw [base]
    nth_rw 1 [show d=7+(d-7) by omega]
    rw [pow_add];ring
  have ternary : B%27=1 := by clear * - band;omega
  let j := B/3456
  have brep : B=2944+3456*j := by dsimp only [j];clear * - binary ternary;omega
  let C := 109+128*j
  let Q := 46+54*j
  let S := 1471+1728*j
  have qrel : B=64*Q := by dsimp only [Q];clear * - brep;omega
  have srel : S=Z-1 := by dsimp only [S];clear * - brep form;omega
  have hrel : 27*C=B-1 := by dsimp only [C];clear * - brep;omega
  have hu : 0<u := by by_contra! n;simp [Nat.eq_zero_of_le_zero n] at physical <;> omega
  have near := TriplingClockThirteenPhaseThreeBand.triplingClockThirteenFourDonorLabel hp hu odd
    (show 3^(h+4)*u=1+2^13*v by rwa [show h+4=d+3 by dsimp [h];omega])
  change P (Z-1) ↔ P v at near
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) (Or.inr rfl) physical
  rw [←base] at upper
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have low : P B ↔ P 1 := by
    have l : P B ↔ P Q := by rw [qrel];exact strip hp 6 Q
    exact l.trans (TriplingInitialInterval38.initial_interval hp hw below
      (by clear * - Q;dsimp only [Q];omega : 0<Q) ((by clear * - brep qrel;omega : 38*Q<B).trans_le rank))
  have neighbor := TriplingInitialInterval38.initial_interval hp hw below
    (by positivity : 0<Q+1) ((by clear * - brep qrel;omega : 38*(Q+1)<B).trans_le rank)
  have steps := shortGateSteps j
  change shortcutStep^[7] (2*C)=Q+1 ∧ shortcutStep^[8] (4*C)=Q+1 ∧
    shortcutStep^[2] (18*C-1)=S ∧ shortcutStep^[4] (36*C-1)=shortcutStep S at steps
  have lowerSite : P S ↔ P 1 := by
    rcases band with ⟨r,a,b⟩|⟨r,a,b⟩
    · have eq : 27*(2*C)+2=2*B := by clear * - hrel brep;omega
      have pay := light hw (C:=2*C) (Or.inl (by clear * - C;dsimp only [C];omega))
        (by clear * - eq a;omega) (by clear * - eq b;omega)
      have gate := below (2*C) (by clear * - C;dsimp only [C];omega)
        (by clear * - eq r;omega) ((pay.trans_lt (by clear * - eq brep;omega : 2*C<B)).trans_le rank)
      rw [←Nat.mul_assoc] at gate
      exact (label hp steps.2.2.1).symm.trans (gate.symm.trans ((label hp steps.1).trans neighbor))
    · have eq : 27*(4*C)+4=4*B := by clear * - hrel brep;omega
      have pay := light hw (C:=4*C) (Or.inr (by clear * - C;dsimp only [C];omega))
        (by clear * - eq a;omega) (by clear * - eq b;omega)
      have gate := below (4*C) (by clear * - C;dsimp only [C];omega)
        (by clear * - eq r;omega) ((pay.trans_lt (by clear * - eq brep;omega : 4*C<B)).trans_le rank)
      rw [←Nat.mul_assoc] at gate
      exact (hp S).trans ((label hp steps.2.2.2).symm.trans
        (gate.symm.trans ((label hp steps.2.1).trans neighbor)))
  rw [srel] at lowerSite
  exact low.trans (lowerSite.symm.trans (near.trans upper.symm))

#print axioms shortGateSteps
#print axioms phaseThreeShortGateBands
end CollatzConjecture.TriplingClockThirteenPhaseThreeShortGates
