import Collatz.Community.Ledger.TriplingTiedEvenWidthFourteen
import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

import Mathlib

/-! The width-twelve parent funds the pure phase through the width-fourteen
half-parent comparison. A single affine gate repairs the mixed phase at deep
binary returns. All costs use the original shallow-adaptive rank. -/
namespace CollatzConjecture.TriplingTiedEvenWidthTwelve
open Function TriplingOriginalBudgetIntervalRoute
open private chargedHalfParent from Collatz.Community.Ledger.TriplingTiedEvenWidthFourteen

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (hit : shortcutStep^[h] a=b) : P a ↔ P b := by
  subst b
  induction h generalizing a with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp a).trans ih

/-- The gate 7+3072t links the mixed phase to 81K/256−1 for K=1+243t. -/
private theorem deepPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (ht : 0 < t) (admitted : (3+4096*t)%9=1)
    (deep : 8192∣1+243*t) (below : TriplingAgreementBelowWith W P (3+4096*t)) :
    P (2*(1+243*t)-1) ↔ P 1 := by
  have cert : checkBudgetRoute 32817151 35831808 8 38
    [2,0,0,3,0,0,3,0,3,3,3,4,1,2,2,2,2,2,1,2,1,2,1,2,2,1,2,1,1,1,2,1,1,1,1,3,3,3,3,3]=true := by decide +kernel
  have r9 : t%9=7 := by clear * -admitted;omega
  have r2 : t%8192=1989 := by
    obtain ⟨m,hm⟩ := deep
    have h : t+6203=8192*(6203*m-184*t) := by clear * -hm;omega
    clear * -h;omega
  have eqn : 2*(1+243*t)-1=32817151+35831808*(t/73728) := by clear * -r9 r2;omega
  have cap : 8*(32817151+35831808*(t/73728))≤3+4096*t := by clear * -eqn ht;omega
  have rank := (extendedTriplingWeight_ge (3+4096*t)).trans (hw.1 _)
  obtain ⟨y,hy,cost,lab⟩ := interval_route_sound_of_budget hp hw cert (t/73728) (cap.trans rank) below
  rw [eqn]
  exact lab.trans (TriplingInitialInterval38.initial_interval hp hw below hy (cost.trans_le (cap.trans rank)))

private theorem excludes {n d M a b : ℕ} (h : n%d=a) (hm : d∣M) (diff : b%d≠a) :
    n%M≠b := fun eq => diff ((congrArg (·%d) eq).symm.trans ((Nat.mod_mod_of_dvd _ hm).trans h))

set_option maxHeartbeats 2000000 in
private theorem shortMixed {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (ht : Odd t) (admitted : (3+4096*t)%9=1)
    (short : ¬8192∣1+243*t) (edge : (1+243*t)%1099511627776≠1099511627768)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+4096*t)) :
    P (1+243*t) ↔ P (3*(1+243*t)-1) := by
  classical
  let B := 3+4096*t
  let K := 1+243*t
  let C := 1+324*t
  have tern : C%729=82 ∧ K%729=244 := by dsimp [K,C];clear * -admitted;omega
  have bin : C%8=5 ∧ K%2=0 := by obtain ⟨w,hw⟩ := ht;dsimp [C,K];omega
  have ka : 3*C+1=4*K := by dsimp [K,C];omega
  have pos := ht.pos
  have bottom := (extendedTriplingWeight_ge B).trans (shallowAdaptiveTriplingWeight_compatible.1 B)
  change ¬8192∣K at short
  change K%1099511627776≠1099511627768 at edge
  have k0 : K%1099511627776≠0 := by clear * -short;omega
  have cd : ¬274877906944∣3*C+1 := by clear * -ka short;omega
  have ck : P C ↔ P (9*C-1) := by
    by_cases free : TriplingFreePhaseBase C
    · obtain ⟨g,u,shape,odd,phase⟩ := free
      have eqn : 2^g*u=K := by omega
      apply triplingAgreement_of_freePhase hp shape odd phase
      rw [eqn]
      have raw : extendedTriplingWeight K=K := by
        simp [extendedTriplingWeight,
          excludes (M:=8192) (b:=2031) bin.2 (by decide) (by decide),
          excludes (M:=16) (b:=1) bin.2 (by decide) (by decide),
          excludes (M:=4782969) (b:=1) tern.2 (by decide) (by decide),
          excludes (M:=4782969) (b:=4782952) tern.2 (by decide) (by decide),
          excludes (M:=1099511627776) (b:=1099511627759) bin.2 (by decide) (by decide),
          edge,
          excludes (M:=1099511627776) (b:=1099511627775) bin.2 (by decide) (by decide),
          k0]
      have fee := shallowAdaptiveTriplingWeight_compatible.2.2 K raw
        (Or.inl (by have := bin.2;omega)) (excludes (M:=262144) (b:=194543) bin.2 (by decide) (by decide))
      apply below K (by dsimp [K];omega) (by omega)
      exact fee.trans_lt ((show K<B by dsimp [K,B];omega).trans_le bottom)
    · have raw : extendedTriplingWeight C=C := by
        simp [extendedTriplingWeight,
          excludes (M:=8192) (b:=2031) bin.1 (by decide) (by decide),
          excludes (M:=16) (b:=1) bin.1 (by decide) (by decide),
          excludes (M:=4782969) (b:=1) tern.1 (by decide) (by decide),
          excludes (M:=4782969) (b:=4782952) tern.1 (by decide) (by decide),
          excludes (M:=1099511627776) (b:=1099511627759) bin.1 (by decide) (by decide),
          excludes (M:=1099511627776) (b:=1099511627768) bin.1 (by decide) (by decide),
          excludes (M:=1099511627776) (b:=1099511627775) bin.1 (by decide) (by decide),
          excludes (M:=1099511627776) (b:=0) bin.1 (by decide) (by decide)]
      have fee : shallowAdaptiveTriplingWeight C=C := by
        simp [shallowAdaptiveTriplingWeight, deepAdaptiveTriplingWeight, adaptiveTriplingWeight,
          excludes (M:=16) (b:=9) bin.1 (by decide) (by decide), cd, free,
          excludes (M:=262144) (b:=194543) bin.1 (by decide) (by decide), raw]
      apply below C (by dsimp [C];omega) (by omega)
      exact (fee.le).trans_lt ((show C<B by dsimp [C,B];omega).trans_le bottom)
  have h1 : shortcutStep^[2] C=K := by
    rw [show C=1+2^2*(81*t) by dsimp [C];ring]
    rw [shortcutIterate_add_pow,show shortcutStep^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide];dsimp [K];omega
  have h2 : shortcutStep^[2] (9*C-1)=3*K-1 := by
    rw [show 9*C-1=4*(3*K-1) by dsimp [K,C];omega];exact shortcutFork_halvings 2 _
  exact (label hp h1).symm.trans (ck.trans (label hp h2))

set_option maxHeartbeats 1800000 in
private theorem upperPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (t : ℕ) (adm : (3+4096*t)%9=1) (paid : P (1+243*t) ↔ P 1)
    (below : TriplingAgreementBelowWith W P (3+4096*t)) :
    P (9*(3+4096*t)-1) ↔ P 1 := by
  have up := (TriplingTiedDepthZeroOddTail.orbits 4 (2*t) (by decide)).2.1
  change shortcutStep^[11] (9*(3+2048*(2*t))-1)=3*(1+243*(2*t))-1 at up
  have base : 3+2048*(2*t)=3+4096*t := by clear * - t; omega
  rw [base] at up
  apply (label hp up).trans
  by_cases neg : (2+2048*t)%4782969=4782952
  · have donor := chargedHalfParent hp hw (3+4096*t) (2+2048*t)
        (by clear * - t; omega) (by clear * - t; omega) neg below
    have lift := (TriplingTiedDepthZeroOddTail.orbits 5 t (by decide)).1
    change shortcutStep^[13] (3+8192*t)=1+729*t at lift
    have half : shortcutStep^[1] (3*(1+243*(2*t))-1)=1+729*t := by
      rw [show 3*(1+243*(2*t))-1=2*(1+729*t) by clear * - t; omega]
      exact shortcutFork_halvings 1 _
    rw [show 3+8192*t=2*(3+4096*t)-3 by clear * - t; omega] at lift
    exact (label hp half).trans ((label hp lift).symm.trans donor)
  · have cmp := TriplingTiedHalfParent.regular hp hw 4 (2*t) (by decide)
        (by change (3+2048*(2*t))%9=1; rwa [base])
        (by change (2+1024*(2*t))%4782969≠4782952; clear * - neg; omega)
        (by change TriplingAgreementBelowWith W P (3+2048*(2*t)); rwa [base])
    change P ((1+243*(2*t))+1) ↔ P (3*(1+243*(2*t))-1) at cmp
    have half : shortcutStep^[1] ((1+243*(2*t))+1)=1+243*t := by
      rw [show (1+243*(2*t))+1=2*(1+243*t) by clear * - t; omega]
      exact shortcutFork_halvings 1 _
    exact cmp.symm.trans ((label hp half).trans paid)

set_option maxHeartbeats 800000 in
private theorem minusEightMixed {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (ht : Odd t) (admitted : (3+4096*t)%9=1)
    (edge : (1+243*t)%1099511627776=1099511627768)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+4096*t)) :
    P (1+243*t) ↔ P (3*(1+243*t)-1) := by
  let A := 3+2048*t
  let U := 3+4096*t
  have hw := shallowAdaptiveTriplingWeight_compatible
  have rank := (extendedTriplingWeight_ge U).trans (hw.1 U)
  have residue : t%9=7 := by clear * -admitted;omega
  have light := TriplingAffineRoute.light_sound hw (c:=(14339,18432)) (by decide) (t/9)
  change shallowAdaptiveTriplingWeight (14339+18432*(t/9))≤14339+18432*(t/9) at light
  rw [show 14339+18432*(t/9)=A by dsimp [A];clear * -residue;omega] at light
  have pos := ht.pos
  have cheaper := light.trans_lt ((show A<U by dsimp [A,U];omega).trans_le rank)
  have smaller : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P A :=
    fun c hc ha cost => below c hc ha (cost.trans cheaper)
  have div : 16384∣1+243*t+8 := by
    have cut := (Nat.mod_mod_of_dvd (1+243*t) (by decide : 16384∣1099511627776)).symm
    rw [edge] at cut
    clear * -cut;omega
  have cmp := TriplingTiedMinusEightBridge.agreement hp hw 4 t (by decide) pos div smaller
  obtain ⟨lo,up,_⟩ := TriplingTiedDepthZeroOddTail.orbits 4 t (by decide)
  exact (label hp lo).symm.trans (cmp.trans (label hp up))

set_option maxHeartbeats 1000000 in
/-- Every admitted width-twelve cofactor is covered at the original weight. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (ht : Odd t) (admitted : (3+4096*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+4096*t)) :
    P (3+4096*t) ↔ P (9*(3+4096*t)-1) := by
  have hw := shallowAdaptiveTriplingWeight_compatible
  let K := 1+243*t
  have odd : Odd (81*t) := (by decide : Odd (81:ℕ)).mul ht
  have same : shortcutStep K=shortcutStep (81*t) := by
    obtain ⟨v,hv⟩ := odd
    have eqn : K=1+3*(81*t) := by dsimp [K];omega
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff];omega),
      shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];omega
  have pos := ht.pos
  have paid := TriplingInitialInterval38.initial_interval hp hw below odd.pos
    ((show 38*(81*t)<3+4096*t by omega).trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have kp : P K ↔ P 1 := (hp K).trans (same ▸ (hp (81*t)).symm.trans paid)
  have mix : P (3*K-1) ↔ P 1 := by
    by_cases deep : 8192∣K
    · have right := deepPaid hp hw t pos admitted deep below
      obtain ⟨_,_,turn⟩ := TriplingTiedDepthZeroOddTail.orbits 4 t (by decide)
      exact (label hp (h:=1) turn).symm.trans right
    by_cases edge : K%1099511627776=1099511627768
    · exact (minusEightMixed hp t ht admitted edge below).symm.trans kp
    exact (shortMixed hp t ht admitted deep edge below).symm.trans kp
  obtain ⟨lo,_,_⟩ := TriplingTiedDepthZeroOddTail.orbits 4 (2*t) (by decide)
  change shortcutStep^[11] (3+2048*(2*t))=1+243*(2*t) at lo
  rw [show 3+2048*(2*t)=3+4096*t by ring] at lo
  have step : shortcutStep (1+243*(2*t))=3*K-1 := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff];omega)];dsimp [K];omega
  exact (label hp lo).trans ((label hp (h:=1) step).trans
    (mix.trans (upperPaid hp hw t admitted kp below).symm))

theorem agreement_of_even_width {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s t : ℕ) (hs : Even s) (large : 12 ≤ s) (ht : Odd t) (admitted : (3+2^s*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  by_cases later : 14 ≤ s
  · exact TriplingTiedEvenWidthFourteen.agreement_of_even_width hp s t hs later ht admitted below
  obtain ⟨k,hk⟩ := hs
  have fixed : s=12 := by omega
  rw [fixed] at admitted below ⊢
  exact agreement hp t ht admitted below

#print axioms agreement
#print axioms agreement_of_even_width
end CollatzConjecture.TriplingTiedEvenWidthTwelve
