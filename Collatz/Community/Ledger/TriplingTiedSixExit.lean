import Collatz.Community.Ledger.TriplingTiedWidthSixSeventeen
import Collatz.Ledger.TriplingResonantPhaseThreeDeepSwap
import Collatz.Ledger.TriplingShallowAdaptive
import Collatz.Ledger.TriplingMinusSeventeenExit
import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail

namespace CollatzConjecture.TriplingTiedSixExit
open Function

private theorem chargeLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (visit : shortcutStep^[h] a = b) : P a ↔ P b := by
  subst b
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem chargeGateLight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (residue : n%81=0 ∨ n%81=9 ∨ n%81=27) : W (10+64*n) ≤ 10+64*n := by
  let c := 10+64*n
  have mods : c%8=2 ∧ (c%81=10 ∨ c%81=19 ∨ c%81=37) := by dsimp [c]; rcases residue with h | h | h <;> omega
  have base : extendedTriplingWeight c=c := by
    unfold extendedTriplingWeight
    split_ifs <;> rcases mods.2 with h | h | h <;> omega
  exact hw.2.2 c base (Or.inl (by omega)) (by omega)

set_option maxHeartbeats 1500000 in
/-- The light gate c=(64K−34)/3 and the ordinary donor K/4−1 pay both
labels whenever the original parent can afford this single gate. -/
private theorem deepFundedPair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B n : ℕ} (trit : n%81=0 ∨ n%81=9 ∨ n%81=27) (deep : 128 ∣ 1+3*n) (fee : 10+64*n<B)
    (below : TriplingAgreementBelowWith W P B) :
    (P (1+3*n) ↔ P 1) ∧ (P (2*(1+3*n)-1) ↔ P 1) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 1+3*n=128*(m+1) := by
    obtain ⟨v,hv⟩ := deep
    exact ⟨v-1, by clear * - hv; omega⟩
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have cost := (chargeGateLight hw trit).trans_lt (fee.trans_le rank)
  have gate := below (10+64*n) (by omega) (by clear * - trit; rcases trit with h | h | h <;> omega) cost
  have cvis : shortcutStep^[5] (10+64*n)=2*(1+3*n)-1 := by
    rw [show 10+64*n=10+2^5*(2*n) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 10=1 by decide,show shortcutSlope 5 10=3 by decide]; omega
  have uvis : shortcutStep^[13] (9*(10+64*n)-1)=242+243*m := by
    rw [show 9*(10+64*n)-1=24473+2^13*(3*m) by clear * - hm; omega,shortcutIterate_add_pow,
      show shortcutStep^[13] 24473=242 by decide,show shortcutSlope 13 24473=81 by decide]; omega
  have nvis : shortcutStep^[5] (31+32*m)=242+243*m := by
    rw [show 31+32*m=31+2^5*m by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 31=242 by decide,show shortcutSlope 5 31=243 by decide]
  have lower := TriplingInitialInterval38.initial_interval hp hw below (n:=m+1)
    (by omega) ((show 38*(m+1)<B by clear * - fee hm; omega).trans_le rank)
  have donor := TriplingInitialInterval38.initial_interval hp hw below (n:=31+32*m)
    (by omega) ((show 38*(31+32*m)<B by clear * - fee hm; omega).trans_le rank)
  have lowvis : shortcutStep^[7] (1+3*n)=m+1 := by
    rw [hm]; exact shortcutFork_halvings 7 (m+1)
  exact ⟨(chargeLabel hp lowvis).trans lower, (chargeLabel hp cvis).symm.trans (gate.trans
    ((chargeLabel hp uvis).trans ((chargeLabel hp nvis).symm.trans donor)))⟩

private theorem chargeAffine (a h x b y m : ℕ) (base : shortcutStep^[h] a=b)
    (slope : shortcutSlope h a=y) :
    shortcutStep^[h] (a+2^h*(x*m))=b+y*(x*m) := by
  rw [shortcutIterate_add_pow,base,slope]

set_option maxHeartbeats 1000000 in
/-- The minus-eight gate and its ordinary donors below the original parent. -/
private theorem minusEightFundedPair {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B K : ℕ} (hthree : K%3=1) (h : 16384 ∣ K+8) (large : 7*K<B)
    (below : TriplingAgreementBelowWith W P B) :
    (P K ↔ P 1) ∧ (P (2*K-1) ↔ P 1) := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨m,hm⟩ : ∃ m : ℕ, K=16376+16384*m := ⟨v-1, by omega⟩
  let c := 110539+110592*m
  have shape : 4*c=4+27*K := by dsimp [c]; omega
  have mods : c%8=3 ∧ c%81=28 := by dsimp [c] at *; omega
  have base : extendedTriplingWeight c=c := by unfold extendedTriplingWeight; split_ifs <;> omega
  have light := hw.2.2 c base (Or.inl (by omega)) (by omega)
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 _)
  have gate := below c (by omega) (by omega) (light.trans_lt ((show c<B by omega).trans_le rank))
  have lower := TriplingInitialInterval38.initial_interval hp hw below (n:=2047+2048*m)
    (by omega) ((show 38*(2047+2048*m)<B by omega).trans_le rank)
  have donor := TriplingInitialInterval38.initial_interval hp hw below (n:=127+128*m)
    (by omega) ((show 38*(127+128*m)<B by omega).trans_le rank)
  have kvis : shortcutStep^[3] K=2047+2048*m := by
    rw [show K=2^3*(2047+2048*m) by omega]
    exact shortcutFork_halvings 3 _
  have v1 := chargeAffine 32751 12 8 52463 6561 m (by decide) (by decide)
  have v2 := chargeAffine 994850 9 1944 52463 27 m (by decide) (by decide)
  have v3 := chargeAffine 110539 7 864 23317 27 m (by decide) (by decide)
  have v4 := chargeAffine 23317 5 729 2186 3 m (by decide) (by decide)
  have v5 := chargeAffine 127 7 1 2186 2187 m (by decide) (by decide)
  have meet : shortcutStep^[12] (2*K-1)=shortcutStep^[9] (9*c-1) := by
    rw [show 2*K-1=32751+2^12*(8*m) by omega,
      show 9*c-1=994850+2^9*(1944*m) by dsimp [c]; omega,v1,v2]; omega
  have exit : shortcutStep^[5] (shortcutStep^[7] c)=shortcutStep^[7] (127+128*m) := by
    rw [show c=110539+2^7*(864*m) by dsimp [c]; omega,v3,
      show 23317+27*(864*m)=23317+2^5*(729*m) by omega,v4,
      show 127+128*m=127+2^7*(1*m) by omega,v5]; omega
  have paidC : P c ↔ P 1 :=
    (chargeLabel hp (rfl : shortcutStep^[7] c=shortcutStep^[7] c)).trans
     ((chargeLabel hp exit).trans ((chargeLabel hp (rfl : shortcutStep^[7] (127+128*m)=_)).symm.trans donor))
  have paidUpper : P (9*c-1) ↔ P 1 := gate.symm.trans paidC
  exact ⟨(chargeLabel hp kvis).trans lower,
    (chargeLabel hp meet).trans ((chargeLabel hp (rfl : shortcutStep^[9] (9*c-1)=_)).symm.trans paidUpper)⟩

private theorem wrongMod {n m a d b : ℕ} (hm : d ∣ m) (hn : n%d = a) (hr : b%d ≠ a) :
    n%m ≠ b := by
  intro he
  exact hr ((congrArg (·%d) he).symm.trans ((Nat.mod_mod_of_dvd _ hm).trans hn))

private theorem gateRaw {n : ℕ} (odd : n%2=1) (trit : n%81=9 ∨ n%81=27)
    (small : ¬128∣1+3*n) (hfree : ¬TriplingFreePhaseBase (1+4*n)) :
    shallowAdaptiveTriplingWeight (1+4*n)=1+4*n := by
  classical
  let C := 1+4*n
  have bin : C%8=5 := by dsimp [C]; omega
  have tern : C%81=37 ∨ C%81=28 := by dsimp [C]; rcases trit with h | h <;> omega
  have deep : ¬274877906944∣3*C+1 := by
    intro h
    have h' := (show 512∣274877906944 by decide).trans h
    rw [show 3*C+1=4*(1+3*n) by dsimp [C]; ring] at h'
    exact small (Nat.dvd_of_mul_dvd_mul_left (k:=4) (by decide) h')
  change ¬TriplingFreePhaseBase C at hfree
  change shallowAdaptiveTriplingWeight C=C
  rcases tern with tern | tern <;>
    have tern1 := wrongMod (m:=4782969) (b:=1) (by decide) tern (by decide) <;>
    simp [shallowAdaptiveTriplingWeight, deepAdaptiveTriplingWeight, adaptiveTriplingWeight,
    extendedTriplingWeight, hfree, deep,
    wrongMod (m:=16) (b:=9) (by decide) bin (by decide),
    wrongMod (m:=16) (b:=1) (by decide) bin (by decide),
    wrongMod (m:=262144) (b:=194543) (by decide) bin (by decide),
    wrongMod (m:=8192) (b:=2031) (by decide) bin (by decide),
    tern1,
    wrongMod (m:=4782969) (b:=4782952) (by decide) tern (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627759) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627768) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627775) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=0) (by decide) bin (by decide)]

private theorem nextRaw {n : ℕ} (odd : n%2=1) (trit : n%81=9 ∨ n%81=27)
    (small : ¬128∣1+3*n) (edge : ¬16384∣(1+3*n)+8) :
    shallowAdaptiveTriplingWeight (1+3*n)=1+3*n := by
  classical
  let K := 1+3*n
  have bin : K%2=0 := by dsimp [K]; omega
  have tern : K%243=28 ∨ K%243=82 := by dsimp [K]; rcases trit with h | h <;> omega
  have hneg : K%1099511627776≠1099511627768 := by dsimp [K]; omega
  have nonzero : K%1099511627776≠0 := by dsimp [K]; omega
  have deep : ¬274877906944∣3*K+1 := by omega
  have hfree : ¬TriplingFreePhaseBase K := by rintro ⟨g,u,h,-,-⟩; omega
  change shallowAdaptiveTriplingWeight K=K
  rcases tern with tern | tern <;>
    have tern1 := wrongMod (m:=4782969) (b:=1) (by decide) tern (by decide) <;>
    simp [shallowAdaptiveTriplingWeight, deepAdaptiveTriplingWeight, adaptiveTriplingWeight,
    extendedTriplingWeight, hfree, deep, hneg, nonzero,
    wrongMod (m:=16) (b:=9) (by decide) bin (by decide),
    wrongMod (m:=16) (b:=1) (by decide) bin (by decide),
    wrongMod (m:=262144) (b:=194543) (by decide) bin (by decide),
    wrongMod (m:=8192) (b:=2031) (by decide) bin (by decide),
    tern1,
    wrongMod (m:=4782969) (b:=4782952) (by decide) tern (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627759) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627775) (by decide) bin (by decide)]

private theorem smallGate {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B n : ℕ} (odd : n%2=1) (trit : n%81=9 ∨ n%81=27) (fee : 10+64*n<B)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) :
    P (1+4*n) ↔ P (9*(1+4*n)-1) := by
  let K := 1+3*n
  let c := 1+4*n
  have admit : K%9=1 ∧ c%9=1 := by dsimp [K,c]; rcases trit with h|h <;> omega
  have rank := (extendedTriplingWeight_ge B).trans (shallowAdaptiveTriplingWeight_compatible.1 _)
  have via (p : (P K ↔ P 1) ∧ (P (2*K-1) ↔ P 1)) : P c ↔ P (9*c-1) := by
    have left : P c ↔ P K := by
      apply chargeLabel hp (h:=2); change shortcutStep^[2] (1+2^2*n)=1+3*n
      rw [shortcutIterate_add_pow,show shortcutStep^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide]
    have right : P (9*c-1) ↔ P (3*K-1) := by
      apply chargeLabel hp (h:=2)
      rw [show 9*c-1=0+2^2*(3*K-1) by dsimp [c,K];omega,shortcutIterate_add_pow,
          show shortcutStep^[2] 0=0 by decide,show shortcutSlope 2 0=1 by decide];omega
    have oddK : shortcutStep (2*K-1)=3*K-1 := by
      have hk : ¬ Even (2*K-1) := by rw [Nat.even_iff]; dsimp [K];omega
      rw [shortcutStep,ite_eq_right hk]; dsimp [K];omega
    have turn := hp (2*K-1)
    rw [oddK] at turn
    exact left.trans (p.1.trans (p.2.symm.trans (turn.trans right.symm)))
  by_cases deep : 128∣K
  · exact via (deepFundedPair hp shallowAdaptiveTriplingWeight_compatible (Or.inr trit) deep fee below)
  by_cases edge : 16384∣K+8
  · exact via (minusEightFundedPair hp shallowAdaptiveTriplingWeight_compatible
        (by dsimp [K];omega) edge (by dsimp [K];omega) below)
  by_cases free : TriplingFreePhaseBase c
  · obtain ⟨g,u,shape,uo,phase⟩ := free
    have base : 2^g*u=K := by dsimp [c,K] at *;omega
    apply triplingAgreement_of_freePhase hp shape uo phase
    rw [base]
    apply below K (by dsimp [K];omega) admit.1
    rw [nextRaw odd trit deep edge]
    exact (show K<B by dsimp [K];omega).trans_le rank
  · apply below c (by dsimp [c];omega) admit.2
    rw [gateRaw odd trit deep free]
    exact (show c<B by dsimp [c];omega).trans_le rank


open private minusSeventeenOddPart minusSeventeenReplay minusSeventeenTerminal
  from Collatz.Ledger.TriplingMinusSeventeenExit

private theorem interval {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B a : ℕ} (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B)
    (pos : 0<a) (fee : 38*a<B) : P a ↔ P 1 :=
  TriplingInitialInterval38.initial_interval hp shallowAdaptiveTriplingWeight_compatible below pos
    (fee.trans_le ((extendedTriplingWeight_ge B).trans (shallowAdaptiveTriplingWeight_compatible.1 _)))

private theorem pair {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B a : ℕ} (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B)
    (fee : 38*(2+a)<B) : P (1+a) ↔ P (2+a) :=
  (interval hp below (by omega) (show 38*(1+a)<B by omega)).trans
    (interval hp below (by omega) fee).symm

private theorem decay (j d lhs rhs : ℕ) (base : lhs*3^d≤rhs*4^d) (hd : d≤j) :
    lhs*3^j≤rhs*4^j := by
  induction j,hd using Nat.le_induction with
  | base => exact base
  | succ i _ ih => rw [pow_succ,pow_succ,←Nat.mul_assoc,←Nat.mul_assoc];omega

private theorem fourExit {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B z j s : ℕ} (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B)
    (hs : s%2=1) (hz : z=128*4^j*s) (ht : z%81=74) (size : 19*z+160<2*B) :
    P (1+54*3^j*s) ↔ P (2+54*3^j*s) := by
  by_cases hi : 2≤j
  · apply pair hp below
    have h := Nat.mul_le_mul_right s (decay j 2 4104 2432 (by decide) hi)
    rw [hz] at size
    nlinarith only [size,h]
  · have C : P (1+4*(3^(j+2)*s)) ↔ P (9*(1+4*(3^(j+2)*s))-1) := by
      apply smallGate hp _ _ _ below
      · exact Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hs))
      · interval_cases j <;> norm_num at hz ⊢ <;> omega
      · interval_cases j <;> norm_num at hz ⊢ <;> omega
    have hL : (3^(j+2)*s)%2=1 :=
      Nat.odd_iff.mp (((by decide : Odd (3 : ℕ)).pow).mul (Nat.odd_iff.mpr hs))
    have T := (minusSeventeenTerminal hp hL).1 C
    rwa [show 6*(3^(j+2)*s)=54*3^j*s by rw [pow_add]; ring] at T


private theorem eightExit {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B z j s : ℕ} (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B)
    (hs : s%2=1) (hz : z=256*4^j*s) (size : 19*z+160<2*B) :
    P (1+81*3^j*s) ↔ P (2+81*3^j*s) := by
  by_cases hi : 1≤j
  · apply pair hp below
    have h := Nat.mul_le_mul_right s (decay j 1 6156 4864 (by decide) hi)
    rw [hz] at size
    nlinarith only [size,h]
  · have hj : j=0 := by omega
    subst j
    simp only [pow_zero,Nat.mul_one] at hz ⊢
    let m := (1+81*s)/2
    have e : 1+81*s=2*m := by dsimp [m];omega
    have L := interval hp below (a:=m) (by omega) (by omega)
    have R := interval hp below (a:=1+54*s) (by omega) (by omega)
    have fold : shortcutStep (1+54*s)=2+81*s := by
      have odd : ¬ Even (1+54*s) := by rw [Nat.even_iff];omega
      rw [shortcutStep,ite_eq_right odd];omega
    have turn := hp (1+54*s)
    rw [fold] at turn
    rw [e]
    exact (chargeLabel hp (shortcutFork_halvings 1 m)).trans (L.trans (R.symm.trans turn))


open private minusSeventeenAffine from Collatz.Ledger.TriplingMinusSeventeenExit

private theorem originalBudget {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {B L k : ℕ} (hl : L=718831+2359296*k) (sh : 9*B+5=32*L)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P B) : P L ↔ P (9*L-1) := by
  let z := 255872+839808*k
  have cap : 19*z+160<2*B := by dsimp [z];omega
  have trit : z%81=74 := by dsimp [z];omega
  have hel := minusSeventeenAffine 12 718831 576 383810 1259712 2359296 k
      (by decide) (by decide) (by decide)
  have her := minusSeventeenAffine 12 6469478 5184 127937 419904 21233664 k
      (by decide) (by decide) (by decide)
  have zel := minusSeventeenAffine 1 255873 419904 383810 1259712 839808 k
      (by decide) (by decide) (by decide)
  have zer := minusSeventeenAffine 1 255874 419904 127937 419904 839808 k
      (by decide) (by decide) (by decide)
  have left : P L ↔ P (1+z) := by
    rw [hl,show 1+z=255873+839808*k by dsimp [z];omega]
    exact (chargeLabel hp hel).trans (chargeLabel hp zel).symm
  have right : P (9*L-1) ↔ P (2+z) := by
    rw [show 9*L-1=6469478+21233664*k by omega,show 2+z=255874+839808*k by dsimp [z];omega]
    exact (chargeLabel hp her).trans (chargeLabel hp zer).symm
  apply left.trans
  apply Iff.trans _ right.symm
  have hz : z=128*(1999+6561*k) := by dsimp [z];omega
  obtain ⟨j,s,hs,he|he⟩ := minusSeventeenOddPart (1999+6561*k) (by omega)
  · have zform : z=128*4^j*s := by rw [hz,he];ring
    have zstart : z=4^(j+3)*(2*s) := by rw [zform,pow_add];ring
    have zend : 3^(j+3)*(2*s)=54*3^j*s := by rw [pow_add];ring
    have replay := minusSeventeenReplay hp (j+3) (2*s)
    rw [←zstart,zend] at replay
    exact replay.1.trans ((fourExit hp below hs zform trit cap).trans replay.2.symm)
  · have zform : z=256*4^j*s := by rw [hz,he];ring
    have zstart : z=4^(j+4)*s := by rw [zform,pow_add];ring
    have zend : 3^(j+4)*s=81*3^j*s := by rw [pow_add];ring
    have replay := minusSeventeenReplay hp (j+4) s
    rw [←zstart,zend] at replay
    exact replay.1.trans ((eightExit hp below hs zform cap).trans replay.2.symm)

private theorem liftCharge (t : ℕ) (h : (1+18*t)%262144=194543) :
    ∃ k : ℕ, 1+18*t=718831+2359296*k := by
  let L := 1+18*t
  let v := L/262144
  have hh := Nat.mod_add_div L 262144
  change L%262144=194543 at h
  have form : L=194543+262144*v := by dsimp [v];omega
  have mod9 : L%9=1 := by dsimp [L];omega
  rw [form,Nat.add_mod,Nat.mul_mod] at mod9
  norm_num at mod9
  exact ⟨v/9,by change L=_; clear * - form mod9;omega⟩

/-- The original width-six parent funds the entire 194543 exit progression. -/
theorem agreement_of_194543 {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (t : ℕ) (charge : (1+18*t)%262144=194543)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+64*t)) :
    P (3+64*t) ↔ P (9*(3+64*t)-1) := by
  let B := 3+64*t
  let L := 1+18*t
  obtain ⟨k,shape⟩ := liftCharge t charge
  have sh : 9*B+5=32*L := by dsimp [B,L];omega
  have cmp := originalBudget hp shape sh below
  have lower : shortcutStep^[5] B=L := by
    rw [show B=3+2^5*(2*t) by dsimp [B];omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 3=1 by decide,show shortcutSlope 5 3=9 by decide]; dsimp [L]; clear * - t;omega
  have upper : shortcutStep^[5] (9*B-1)=9*L-1 := by
    rw [show 9*B-1=26+2^5*(18*t) by dsimp [B];omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 26=8 by decide,show shortcutSlope 5 26=9 by decide]; dsimp [L]; clear * - t;omega
  exact (chargeLabel hp lower).trans (cmp.trans (chargeLabel hp upper).symm)

#print axioms agreement_of_194543

end CollatzConjecture.TriplingTiedSixExit

namespace CollatzConjecture.TriplingTiedSixExit
open Function

private theorem minusSeventeenCovered (t : ℕ) (charge : (1+18*t)%2^40=2^40-17) :
    TriplingResonantPhaseThreeDeepSwapCovered (3+64*t) := by
  change (1+18*t)%1099511627776=1099511627759 at charge
  have d40 : 2*549755813888 ∣ 2*(9*(t+1)) := by
    use (1+18*t)/1099511627776+1
    calc
      2*(9*(t+1)) = (1+18*t)+17 := by ring
      _ = ((1+18*t)%1099511627776+1099511627776*((1+18*t)/1099511627776))+17 :=
        congrArg (·+17) (Nat.mod_add_div _ _).symm
      _ = _ := by rw [charge];ring
  have d39 : 549755813888 ∣ 9*(t+1) := Nat.dvd_of_mul_dvd_mul_left (k:=2) (by decide) d40
  have div : 549755813888 ∣ t+1 := (by decide : Nat.Coprime 549755813888 9).dvd_of_dvd_mul_left d39
  obtain ⟨j,hj⟩ := div
  clear * - hj
  refine ⟨j,by omega,Or.inl ?_⟩
  change 3+64*t=35184372088832*j-61
  omega

private theorem residualLight {L : ℕ} (h4 : L%4=3) (h81 : L%81=46)
    (h17 : L%2^40≠2^40-17) (h1 : ¬2^40∣L+1)
    (h2031 : L%8192≠2031) (h194 : L%262144≠194543) :
    shallowAdaptiveTriplingWeight L≤L := by
  apply shallowAdaptiveTriplingWeight_compatible.2.2 _ _ (Or.inl (by omega)) h194
  change L%1099511627776≠1099511627759 at h17
  change ¬1099511627776∣L+1 at h1
  have hm1 : L%1099511627776≠1099511627775 := by omega
  have ht1 : L%4782969≠1 := by omega
  have ht17 : L%4782969≠4782952 := by omega
  have b16 : L%16≠1 := by omega
  have b8 : L%1099511627776≠1099511627768 := by omega
  have b0 : L%1099511627776≠0 := by omega
  simp [extendedTriplingWeight,h2031,b16,ht1,ht17,h17,b8,hm1,b0]

/-- In width six the only remaining charge is the deep minus-one class of the
five-step helper L=1+18t. All comparisons use the original parent's budget. -/
theorem agreement_of_not_minusOne {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (odd : Odd t) (admitted : (3+64*t)%9=1)
    (notMinusOne : ¬2^40∣(1+18*t)+1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+64*t)) :
    P (3+64*t) ↔ P (9*(3+64*t)-1) := by
  let L := 1+18*t
  by_cases h2031 : L%8192=2031
  · exact TriplingTiedWidthSixSeventeen.agreement hp shallowAdaptiveTriplingWeight_compatible t admitted h2031 below
  by_cases h194 : L%262144=194543
  · exact agreement_of_194543 hp t h194 below
  by_cases h17 : L%2^40=2^40-17
  · exact triplingAgreement_of_resonantPhaseThreeDeepSwapCovered hp shallowAdaptiveTriplingWeight_compatible
      (minusSeventeenCovered t h17) below
  have h4 : L%4=3 := by obtain ⟨k,hk⟩ := odd; dsimp [L];omega
  have h81 : L%81=46 := by dsimp [L];omega
  have price := residualLight h4 h81 h17 notMinusOne h2031 h194
  have floor := (extendedTriplingWeight_ge (3+64*t)).trans
    (shallowAdaptiveTriplingWeight_compatible.1 _)
  have cmp := below L (by dsimp [L];omega) (by dsimp [L];omega)
    (price.trans_lt ((show L<3+64*t by dsimp [L];omega).trans_le floor))
  have lo : shortcutStep^[5] (3+64*t)=L := by
    rw [show 3+64*t=3+2^5*(2*t) by ring,shortcutIterate_add_pow,
      show shortcutStep^[5] 3=1 by decide,show shortcutSlope 5 3=9 by decide];dsimp [L];ring
  have up : shortcutStep^[5] (9*(3+64*t)-1)=9*L-1 := by
    rw [show 9*(3+64*t)-1=26+2^5*(18*t) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 26=8 by decide,show shortcutSlope 5 26=9 by decide];dsimp [L];omega
  exact (chargeLabel hp lo).trans (cmp.trans (chargeLabel hp up).symm)

#print axioms agreement_of_not_minusOne
end CollatzConjecture.TriplingTiedSixExit
