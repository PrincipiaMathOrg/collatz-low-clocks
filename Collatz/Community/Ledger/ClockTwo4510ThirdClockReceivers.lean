import Collatz.Community.Ledger.ClockTwo4510ThirdClockNeighbor
import Collatz.Community.Ledger.ClockFour3376PhaseTransfer
import Mathlib.NumberTheory.PowModTotient

namespace CollatzConjecture.ClockTwo4510ThirdClockReceivers

open Function
set_option maxHeartbeats 650000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem closeOfPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j : ℕ) (hu : Odd u) (hv : 0<v) (hh : 2≤h)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (paid : P w ↔ P 1) (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  obtain ⟨t,ht⟩ := hu
  have visit := ClockTwo4510ThirdClockNeighbor.originalThirdClock i k h u v w j
    (by omega) hv hh shape inner third
  have lower := label hp (3*i+k+h+18) (18445726+18874368*j)
  rw [visit] at lower
  have upper := (ClockTwo4510LastExit.lowLadderPaidLower hp hw j below).2.2.1
  have orig := (lower.trans paid).trans upper.symm
  have bc : 4510+9216*(2001+2048*j)=18445726+18874368*j := by omega
  have phases := ClockTwo4510NestedExit.lowLadderNestedOriginalComparison hp hw i k u v j
    ⟨t,ht⟩ hv shape inner (bc.symm ▸ below)
  dsimp only at phases
  rw [bc] at phases
  exact ⟨orig,phases.2.2.1.mpr (phases.2.1.mp orig)⟩

/-- The third-clock congruence forces p inverse odd steps at the scaled endpoint. -/
theorem inverseDivisor (k h u w p e : ℕ) (hp : 0<p) (pk : p≤k+2)
    (phase : e%(2*3^(p-1))=h%(2*3^(p-1))) (third : 9*(3^k*u)=1+2^h*w) :
    3^p ∣ 2^e*w+1 := by
  have tot : Nat.totient (3^p)=2*3^(p-1) := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) hp]
    omega
  have one : 1<3^p := one_lt_pow₀ (by decide) hp.ne'
  have cop : Nat.Coprime 2 (3^p) := (Nat.coprime_pow_right_iff hp 2 3).mpr (by decide)
  have eqp : 2^e ≡ 2^h [MOD 3^p] := by
    change 2^e % (3^p)=2^h % (3^p)
    calc
      _ = 2^(e%Nat.totient (3^p))%(3^p) := Nat.pow_totient_mod one cop
      _ = 2^(h%Nat.totient (3^p))%(3^p) := by rw [tot,phase]
      _ = _ := (Nat.pow_totient_mod one cop).symm
  have eqd := (eqp.mul_right w).add_right 1
  apply (eqd.dvd_iff (dvd_refl _)).mpr
  rw [Nat.add_comm,←third,show 9*(3^k*u)=3^(k+2)*u by rw [pow_add]; ring]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 pk) u

/-- A direct two-sided size comparison, retaining the small affine intercept. -/
private theorem scaledBound (i k h u v w j : ℕ)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w) :
    2^(3*i+k+h+18)*w < 3^(2*i+k+12)*((18445726+18874368*j)+6) := by
  let a := 2^(3*i+2)
  let b := 2^(k+2)
  let s := 3^(2*i+4)
  let t := 3^(k+2)
  have B : 729*((18445726+18874368*j)+6)=16384*(a*v)+4 := by
    dsimp only [a]; rw [←shape]; ring
  have ii : s*v=1+b*u := inner
  have tt : t*u=1+2^h*w := by dsimp only [t]; rw [pow_add]; nlinarith only [third]
  have d : 2^(3*i+k+h+18)=16384*a*b*2^h := by
    dsimp only [a,b]
    rw [show 3*i+k+h+18=(14+(3*i+2))+(k+2)+h by omega,
      pow_add _ _ h,pow_add _ _ (k+2),pow_add _ 14 _]; norm_num
  have x : 3^(2*i+k+12)=729*s*t := by
    dsimp only [s,t]
    rw [show 2*i+k+12=(6+(2*i+4))+(k+2) by omega,pow_add _ _ (k+2),pow_add _ 6 _]
    norm_num
  have lt : 16384*a*b*(2^h*w)<16384*a*b*(t*u) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by dsimp only [a,b]; positivity)
  rw [d,x]
  calc
    _ = 16384*a*b*(2^h*w) := by ring
    _ < 16384*a*b*(t*u) := lt
    _ ≤ (16384*a*(s*v)+4*s)*t := by rw [ii]; nlinarith only [Nat.zero_le (4*s*t),Nat.zero_le (16384*a*t)]
    _ = (729*((18445726+18874368*j)+6))*(s*t) := by rw [B]; ring
    _ = _ := by ring

/-- A clock-only price is sufficient for every physical cofactor. -/
theorem inversePrice (i k h u v w j p e q : ℕ) (pp : 0<p)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (word : 3^p*q=2^e*w+1)
    (cost : 38*2^(p+e)*3^(2*i+k+12) ≤ 3^p*2^(3*i+k+h+18)) :
    38*(2^p*q-1)<18445726+18874368*j := by
  let B := 18445726+18874368*j
  let d := 2^(3*i+k+h+18)
  let x := 3^(2*i+k+12)
  have bnd : d*w<x*(B+6) := scaledBound i k h u v w j shape inner third
  have cost' : 38*2^(p+e)*x≤3^p*d := cost
  have lin : 38*2^(p+e)*w <3^p*(B+6) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=d)
    calc
      _ = (38*2^(p+e))*(d*w) := by ring
      _ < (38*2^(p+e))*(x*(B+6)) := Nat.mul_lt_mul_of_pos_left bnd (by positivity)
      _ = (38*2^(p+e)*x)*(B+6) := by ring
      _ ≤ (3^p*d)*(B+6) := Nat.mul_le_mul_right _ cost'
      _ = _ := by ring
  have margin : 38*2^p < 32*3^p := by
    obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le pp
    have m : (2:ℕ)^z≤3^z := Nat.pow_le_pow_left (by decide) _
    rw [pow_add,pow_add]; nlinarith [show 0<(3:ℕ)^z by positivity]
  have raw : 38*(2^p*q)<B+38 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^p)
    calc
      _ = 38*2^p*(3^p*q) := by ring
      _ = 38*2^(p+e)*w+38*2^p := by rw [word,pow_add]; ring
      _ < 3^p*(B+6)+32*3^p := Nat.add_lt_add lin margin
      _ = _ := by ring
  change 38*(2^p*q-1)<B
  have pos : 0<2^p*q := by
    have : 0<q := by cases q with
      | zero => simp at word
      | succ => omega
    positivity
  omega

private theorem inverseVisit (p e q w : ℕ) (hq : 0<q) (word : 3^p*q=2^e*w+1) :
    shortcutStep^[p+e] (2^p*q-1)=w := by
  have pos : 0<2^p*q := by positivity
  have one : 2^p*q-1+1=2^p*q := by omega
  have oddPrefix : AllOddShortcutPrefix p (2^p*q-1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [one]; exact dvd_mul_right _ _)
  have iter := shortcutIterate_add_one_of_allOdd oddPrefix
  rw [one,show 3^p*(2^p*q)=2^p*(3^p*q) by ring] at iter
  have v := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^p) iter
  have first : shortcutStep^[p] (2^p*q-1)=2^e*w := by omega
  rw [Nat.add_comm p e,iterate_add_apply,first,shortcutFork_halvings]

/-- The ordinary inverse gives an originally paid visitor, uniformly on every
physical lift satisfying the three clock identities. -/
theorem ordinaryReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j p e : ℕ) (hu : Odd u) (hv : 0<v) (hh : 2≤h)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (pp : 0<p) (pk : p≤k+2) (phase : e%(2*3^(p-1))=h%(2*3^(p-1)))
    (cost : 38*2^(p+e)*3^(2*i+k+12) ≤ 3^p*2^(3*i+k+h+18))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    (∃ n, 0<n ∧ 38*n<B ∧ shortcutStep^[p+e] n=w) ∧
    (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  obtain ⟨q,hq⟩ := inverseDivisor k h u w p e pp pk phase third
  have word := hq.symm
  have qpos : 0<q := by cases q with
    | zero => simp at hq
    | succ => omega
  have qtwo : 2≤2^p*q := by
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) pp
    have mq := Nat.mul_le_mul_left (2^p) (show 1≤q by omega)
    simp only [pow_one,mul_one] at p2 mq
    omega
  have price := inversePrice i k h u v w j p e q pp shape inner third word cost
  have visit := inverseVisit p e q w qpos word
  have labelW := label hp (p+e) (2^p*q-1)
  rw [visit] at labelW
  have pos : 0<2^p*q-1 := by omega
  have base := TriplingInitialInterval38.initial_interval hp hw below pos
    (price.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have paid := labelW.symm.trans base
  exact ⟨⟨_,pos,price,visit⟩,paid,closeOfPaid hp hw i k h u v w j hu hv hh
    shape inner third paid below⟩

namespace Four

private theorem phaseResidue {k h u w : ℕ} (hk : 9≤k) (phase : h%118098=113154)
    (third : 9*(3^k*u)=1+2^h*w) : w%177147=102311 := by
  have orbit : (2:ℕ)^118098%177147=1 := by rw [←Nat.powMod_def]; decide
  have anchor : (2:ℕ)^113154%177147=2521 := by rw [←Nat.powMod_def]; decide
  have period (n : ℕ) : 2^(118098*n)%177147=1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih,orbit]
  have clock : 2^h%177147=2521 := by
    conv_lhs => rw [←Nat.mod_add_div h 118098,pow_add,Nat.mul_mod,period,phase,anchor]
  obtain ⟨z,hz⟩ := Nat.pow_dvd_pow 3 hk
  have shape : 9*(3^k*u)=177147*(z*u) := by rw [hz]; ring
  have zero : (1+2^h*w)%177147=0 := by rw [←third,shape,Nat.mul_mod_right]
  let r := w%177147
  have small : (1+2521*r)%177147=0 := by
    rw [Nat.add_mod,Nat.mul_mod 2521 r]
    simpa only [Nat.add_mod,Nat.mul_mod,clock,Nat.mod_mod,r] using zero
  have scale : (74836*(1+2521*r))%177147=0 := by rw [Nat.mul_mod,small]
  rw [show 74836*(1+2521*r)=(74836+r)+177147*(1065*r) by ring,
      Nat.add_mul_mod_self_left] at scale
  have bound : r<177147 := Nat.mod_lt _ (by decide)
  change r=102311
  omega

private theorem avoid {n m k a : ℕ} (dv : k∣m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (bin : n%32=16) (tri : n%27=19) : W n≤n := by
  have binary (m a : ℕ) (dv : 32∣m) (bad : 16≠a%32) : n%m≠a :=
    avoid dv (by rw [bin];exact bad)
  have ternary (a : ℕ) (bad : 19≠a%27) : n%4782969≠a :=
    avoid (by decide : 27∣4782969) (by rw [tri];exact bad)
  have mod16 : n%16=0 := by omega
  have ext : extendedTriplingWeight n=n := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (binary 8192 2031 (by decide) (by decide)),
        ite_eq_right (show n%16≠1 by omega),
        ite_eq_right (ternary 1 (by decide)),ite_eq_right (ternary 4782952 (by decide)),
        ite_eq_right (binary 1099511627776 1099511627759 (by decide) (by decide)),
        ite_eq_right (binary 1099511627776 1099511627768 (by decide) (by decide)),
        ite_eq_right (binary 1099511627776 1099511627775 (by decide) (by decide)),
        ite_eq_right (binary 1099511627776 0 (by decide) (by decide)),one_mul]
  exact hw.2.2 n ext (Or.inl (by omega)) (binary _ _ (by decide) (by decide))

/-- The clock-four upper endpoint receives every cofactor in this third-clock
phase. Its smaller physical parent has the original strict weight bound. -/
theorem paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B k h u w : ℕ} (hk : 9≤k) (phase : h%118098=113154)
    (third : 9*(3^k*u)=1+2^h*w) (price : w<12*B)
    (below : TriplingAgreementBelowWith W P B) : P w ↔ P 1 := by
  have res := phaseResidue hk phase third
  let t := 1+3*(w/177147)
  let c := 3376+4608*t
  have b : c%32=16 := by dsimp [c,t];omega
  have a : c%27=19 := by dsimp [c,t];omega
  have limit : c<B := by dsimp [c,t];omega
  have fee := (light hw b a).trans_lt (limit.trans_le
    ((extendedTriplingWeight_ge B).trans (hw.1 B)))
  have next : TriplingAgreementBelowWith W P c :=
    fun n pos adm lt => below n pos adm (lt.trans fee)
  have both := below c (by dsimp [c];omega) (by dsimp [c];omega) fee
  have geom := ClockFour3376PhaseTransfer.g4OriginalLabelGeometry hp hw t next
  have cover := geom.2.2.2.2.mp both
  have endpt : 9*(4807+6561*t)-1=w := by dsimp [t];omega
  rwa [endpt] at cover

end Four

/-- Either clock-only condition pays the cofactor and both original comparisons.
The generated positive integer is unrestricted beyond the physical identities. -/
theorem ofReceiverClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j : ℕ) (hu : Odd u) (hv : 0<v) (hh : 2≤h)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (clocks :
      (∃ p e : ℕ, 0<p ∧ p≤k+2 ∧ e%(2*3^(p-1))=h%(2*3^(p-1)) ∧
        38*2^(p+e)*3^(2*i+k+12)≤3^p*2^(3*i+k+h+18)) ∨
      (9≤k ∧ h%118098=113154 ∧ 3^(2*i+k+12)≤11*2^(3*i+k+h+18)))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  rcases clocks with ⟨p,e,pp,pk,ph,cost⟩ | ⟨hk,ph,cap⟩
  · exact (ordinaryReturn hp hw i k h u v w j p e hu hv hh shape inner third pp pk ph cost below).2
  · let B := 18445726+18874368*j
    have bnd := scaledBound i k h u v w j shape inner third
    have raw : w<11*(B+6) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^(3*i+k+h+18))
      calc
        _ < 3^(2*i+k+12)*(B+6) := bnd
        _ ≤ (11*2^(3*i+k+h+18))*(B+6) := Nat.mul_le_mul_right _ cap
        _ = _ := by ring
    have size : w<12*B := by dsimp [B] at *; omega
    have paid := Four.paid hp hw hk ph third size below
    exact ⟨paid,closeOfPaid hp hw i k h u v w j hu hv hh shape inner third paid below⟩

end CollatzConjecture.ClockTwo4510ThirdClockReceivers

#print axioms CollatzConjecture.ClockTwo4510ThirdClockReceivers.ordinaryReturn
#print axioms CollatzConjecture.ClockTwo4510ThirdClockReceivers.Four.paid
#print axioms CollatzConjecture.ClockTwo4510ThirdClockReceivers.ofReceiverClocks
