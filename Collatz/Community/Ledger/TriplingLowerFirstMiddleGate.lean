import Collatz.Community.Ledger.TriplingLowerFirstSignedCofactor

/-! An original-budget gate for the middle signed crest at height forty. -/

namespace CollatzConjecture.TriplingLowerFirstMiddleGate
open Function
open private label from Collatz.Community.Ledger.TriplingLowerFirstEvenFour

private abbrev blocked (u : ℕ) : Prop :=
  u%1099511627776=1099511627775 ∨ u%1099511627776=1099511627759 ∨
  u%8192=2031 ∨ u%262144=194543

private theorem twos {j u : ℕ} (pos : j<40) (odd : Odd u) :
    (2^j*u)%1099511627776≠0 := by
  intro zero
  have d : 2^40∣2^j*u:=Nat.dvd_of_mod_eq_zero zero
  have m := (Nat.pow_dvd_pow 2 (show j+1≤40 by omega)).trans d
  rw [pow_succ] at m
  obtain ⟨t,eq⟩:=m
  rw [Nat.mul_assoc] at eq
  have uq:=Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^j) eq
  obtain ⟨p,e⟩:=odd
  clear * -uq e;omega

private theorem avoid {n m k a : ℕ} (dv : k∣m) (h : n%k≠a%k) : n%m≠a := by
  intro eq
  exact h ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x=>x%k) eq))

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {j u : ℕ} (small : j<40) (odd : Odd u) (newPhase : (3^(j+1)*u)%4=1)
    (trit : (2^j*u)%81=10) (safe : j=0 → ¬blocked u) : W (2^j*u)≤2^j*u := by
  let c:=2^j*u
  have t : c%81=10:=trit
  have zero : c%1099511627776≠0 := twos small odd
  have exclude : c%4≠1 ∧ c%1099511627776≠1099511627759 ∧ c%1099511627776≠1099511627775 ∧
      c%8192≠2031 ∧ c%262144≠194543 := by
    cases j with
    | zero =>
      have su:=safe rfl
      unfold blocked at su
      change (3*u)%4=1 at newPhase
      dsimp only [c,pow_zero,one_mul]
      clear * -newPhase su;omega
    | succ j =>
      have ev : c=2*(2^j*u) := by dsimp only [c];rw [pow_succ];ring
      clear * -ev;omega
  have eight : c%1099511627776≠1099511627768 := by
    by_cases hj : 4≤j
    · obtain ⟨t,et⟩:=Nat.exists_eq_add_of_le hj
      have dc : c=16*(2^t*u) := by dsimp only [c];rw [et,pow_add];ring
      clear * -dc;omega
    · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by clear * -hj;omega) with h|h|h|h
      · dsimp only [c];rw [h];obtain ⟨t,et⟩:=odd;clear * -et;omega
      · dsimp only [c];rw [h];obtain ⟨t,et⟩:=odd;clear * -et;omega
      · dsimp only [c];rw [h];obtain ⟨t,et⟩:=odd;clear * -et;omega
      · rw [h,Nat.mul_mod] at newPhase
        have uu : u%4=1 := by norm_num at newPhase;exact newPhase
        dsimp only [c];rw [h];clear * -uu;omega
  obtain ⟨basic,b17,b1,b13,b18⟩:=exclude
  have ext : extendedTriplingWeight c=c := by
    unfold extendedTriplingWeight
    rw [ite_eq_right b13,ite_eq_right (show c%16≠1 by clear * -basic;omega),
      ite_eq_right (avoid (k:=81) (by decide) (by rw [t];decide) : c%4782969≠1),
      ite_eq_right (avoid (k:=81) (by decide) (by rw [t];decide) : c%4782969≠4782952),
      ite_eq_right b17,ite_eq_right eight,ite_eq_right b1,ite_eq_right zero,one_mul]
  exact hw.2.2 c ext (Or.inl basic) b18

private theorem funded {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {s v j u : ℕ}
    (pos : 0<v) (height : 1+729*s=2^40*v) (inner : 3^29*v=1+2^((j+1)+2)*u)
    (small : j<40) (odd : Odd u) (phase : (3^(j+1)*u)%4=1)
    (safe : j=0 → ¬blocked u) (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    P (3*(3^(j+1)*u)-1) ↔ P 1 := by
  let c:=2^j*u
  have base : 3^29*v=1+8*c := inner.trans (by
    dsimp only [c];rw [show j+1+2=j+3 by omega,pow_add];ring)
  have zero : (1+8*c)%81=0 := by rw [←base,Nat.mul_mod];norm_num
  have t : c%81=10 := by clear * -zero;omega
  have cap : c<19+18432*s := by linarith only [base,height,pos]
  have raised := (extendedTriplingWeight_ge (19+18432*s)).trans (hw.1 _)
  have gate:= below c (show 0<c by dsimp only [c];have:=odd.pos;positivity)
    (show c%9=1 by clear * -t;omega) ((light hw small odd phase t safe).trans_lt (cap.trans_le raised))
  have pr : P (2^29*v-1) ↔ P 1 := TriplingInitialInterval38.initial_interval hp hw below
    (by clear * -pos;omega) ((show 38*(2^29*v-1)<19+18432*s by clear * -height pos;omega).trans_le raised)
  have visit : shortcutStep^[29] (2^29*v-1)=8*c := by rw [adaptive_odd_shift 29 v pos,base];exact Nat.add_sub_cancel_left 1 _
  have hal : shortcutStep^[3] (8*c)=c:=shortcutFork_halvings 3 c
  have paid := ((label hp hal).symm.trans (label hp visit).symm).trans pr
  have top : shortcutStep^[j] (9*c-1)=3*(3^(j+1)*u)-1 := by
    dsimp only [c];rw [show 9*(2^j*u)=2^j*(9*u) by ring,adaptive_odd_shift j (9*u) (by have:=odd.pos;positivity),pow_succ]
    ring_nf
  exact (label hp top).symm.trans (gate.symm.trans paid)

/-- All positive second clocks reduce to the four binary weight classes at
clock one, where the third clock is necessarily two. -/
private theorem four_cases {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {s v : ℕ} (pos : 0<v)
    (height : 1+729*s=2^40*v) (phase : v%4=3) (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ↔
    (∀ u H w : ℕ, Odd u → 3^29*v=1+4*u → u%4=1 → Odd w → 9*u=1+2^H*w →
      2≤H → H<30 → H≠7 → (P w ↔ P 1)) ∧
    (∀ u w : ℕ, Odd u → 3^29*v=1+8*u → (3*u)%4=1 → Odd w → 27*u=1+4*w →
      (u%1099511627776=1099511627775 ∨ u%1099511627776=1099511627759 ∨
       u%8192=2031 ∨ u%262144=194543) → (P w ↔ P 1)) := by
  have prior:=TriplingLowerFirstSignedCofactor.heightForty hp hw pos height phase charge below
  apply prior.trans
  constructor
  · intro old
    constructor
    · intro u H w ou shape ph ow third hh cap ex
      exact old 0 u H w ou shape (by simpa using ph) ow (by simpa using third) (by decide)
        (by decide) (by decide) hh cap ex
    · intro u w ou shape ph ow third xs
      have tc : 9*(3^1*u)=1+2^2*w := by clear * -third;omega
      exact old 1 u 2 w ou shape ph ow tc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · rintro ⟨first,second⟩ k u H w ou shape ph ow third small _ _ hh cap ex
    cases k with
    | zero =>
      exact first u H w ou shape (by simpa using ph) ow (by simpa using third) hh cap ex
    | succ j =>
      by_cases ok : j=0 → ¬blocked u
      · have paid:=funded hp hw pos height shape (by clear * -small;omega) ou ph ok below
        exact (label hp (ClockTwo4510ThirdClockNeighbor.thirdClock _ H w hh third)).symm.trans paid
      · have e : j=0 := by tauto
        subst j
        have bad : blocked u := by tauto
        have mod8 : u%8=7 := by unfold blocked at bad;clear * -bad;omega
        have h2 : H=2 := by
          by_contra! nh
          have d : 3≤H := by clear * -nh hh;omega
          obtain ⟨t,et⟩:=Nat.exists_eq_add_of_le d
          have q : 27*u=1+8*(2^t*w) := by
            rw [et] at third
            rw [show 9*(3^(0+1)*u)=27*u by ring,pow_add 2 3 t,Nat.mul_assoc] at third
            exact third
          clear * -q mod8;omega
        subst H
        exact second u w ou shape ph ow (by clear * -third;omega) bad


private theorem affine {d a m z M : ℕ} (base : shortcutStep^[d] a=z) (div : 2^d∣m)
    (slope : shortcutSlope d a*(m/2^d)=M) (j : ℕ) :
    shortcutStep^[d] (a+m*j)=z+M*j := by
  have eq : m=2^d*(m/2^d) := (Nat.mul_div_cancel' div).symm
  have start : a+m*j=a+2^d*((m/2^d)*j) := by rw [←Nat.mul_assoc,←eq]
  rw [start,shortcutIterate_add_pow,base,←Nat.mul_assoc,slope]

private theorem price {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {s n : ℕ} (p : 0<n) (size : 38*n<19+18432*s)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) : P n ↔ P 1 :=
  TriplingInitialInterval38.initial_interval hp hw below p (size.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))

private theorem lastTwo {P : ℕ→Prop} (hp : ∀ x,P x ↔ P (shortcutStep x)) {u : ℕ}
    (res : u%4096=2031) (paid : P (3*u-1) ↔ P 1) : P (9*u-1) ↔ P 1 := by
  let j:=u/4096
  have rep : u=2031+4096*j := ((Nat.mod_add_div u 4096).symm).trans (congrArg (fun x=>x+4096*j) res)
  have lo : shortcutStep^[12] (3*u-1)=362+729*j := by
    rw [show 3*u-1=6092+12288*j by clear * -rep;omega]
    exact affine (by decide) (by decide) (by decide) j
  have hi : shortcutStep^[12] (9*u-1)=362+729*j := by
    rw [show 9*u-1=18278+36864*j by clear * -rep;omega]
    exact affine (by decide) (by decide) (by decide) j
  exact (label hp hi).trans ((label hp lo).symm.trans paid)

private theorem minusSeventeen {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {s v u : ℕ}
    (height : 1+729*s=2^40*v) (inner : 3^29*v=1+8*u) (res : u%4096=4079)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) : P (9*u-1) ↔ P 1 := by
  let j:=u/4096
  have rep : u=4079+4096*j := ((Nat.mod_add_div u 4096).symm).trans (congrArg (fun x=>x+4096*j) res)
  have hit : shortcutStep^[12] (9*u-1)=242+243*j := by
    rw [show 9*u-1=36710+36864*j by clear * -rep;omega]
    exact affine (by decide) (by decide) (by decide) j
  exact (label hp hit).trans (price hp hw (by positivity) (by linarith only [height,inner,rep]) below)

/- When the middle gate is near minus one, the light gate 24C−5 visits
its upper endpoint in 46 steps. The opposite arm meets the five-step
orbit of the smaller source (3^29 v+7)/128−1 after 55 steps. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem minusOne {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {s v u : ℕ}
    (height : 1+729*s=2^40*v) (inner : 3^29*v=1+8*u) (res : u%512=511)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) : P (9*u-1) ↔ P 1 := by
  let C:=1+729*s
  let g:=24*C-5
  have sp : s=7+16*(s/16) := by clear * -height;omega
  have gp : g=122491+279936*(s/16) := by dsimp only [g,C];clear * -sp;omega
  have light_g : W g≤g := by rw [gp];exact TriplingAffineRoute.light_sound hw (c:=(122491,279936)) (by decide) _
  have gate:=below g (by rw [gp];positivity) (by rw [gp];clear * -;omega)
    (light_g.trans_lt ((show g<19+18432*s by dsimp only [g,C];clear * -sp;omega).trans_le
       ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  let j:=v/4096
  have ru : (1+8*u)%4096=4089 := by
    have r:=Nat.mod_add_div u 512
    rw [res] at r
    have e : 1+8*u=4089+4096*(u/512) := by linarith only [r]
    rw [e,Nat.add_mul_mod_self_left]
  have rv : v%4096=963 := by
    have r : 3^29*v ≡ 4089 [MOD 4096] := by
      change (3^29*v)%4096=4089%4096
      rw [inner,ru]
    have coef : 2203*3^29 ≡ 1 [MOD 4096] := by decide
    have mult : (2203*3^29)*v ≡ 2203*4089 [MOD 4096] := by
      simpa only [Nat.mul_assoc] using r.mul_left 2203
    exact (by simpa only [one_mul] using ((coef.mul_right v).symm.trans mult) : v ≡ 2203*4089 [MOD 4096])
  have vrep : v=963+4096*j := ((Nat.mod_add_div v 4096).symm).trans (congrArg (fun x=>x+4096*j) rv)
  have gg : g=25411912741158907+108086391056891904*j := by
    dsimp only [g,C];rw [height,vrep];clear * -;omega
  have pu : 0<u := by linarith only [inner,vrep,Nat.zero_le j]
  have ne : 9*u-1+1=9*u := by clear * -pu;omega
  have qq : 9*u-1=74352435077680118+316248778897380864*j := by linarith only [ne,inner,vrep]
  have lo : shortcutStep^[46] g=9*u-1 := by rw [gg,qq];exact affine (by decide) (by decide) (by decide) j
  have hi : shortcutStep^[55] (9*g-1)=3920929193549537+16677181699666569*j := by
    rw [show 9*g-1=228707214670430162+972777519512027136*j by clear * -gg;omega]
    exact affine (by decide) (by decide) (by decide) j
  let n:=516336354706111+2196172075676256*j
  have vst : shortcutStep^[5] n=3920929193549537+16677181699666569*j :=
    affine (by decide) (by decide) (by decide) j
  have paid : P n ↔ P 1 := price hp hw (by dsimp only [n];positivity)
    (by dsimp only [n];linarith only [height,vrep]) below
  exact (label hp lo).symm.trans (gate.trans ((label hp hi).trans ((label hp vst).symm.trans paid)))

/-- At height forty only second clock zero can require a further comparison. -/
theorem heightForty {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x ↔ P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {s v : ℕ} (pos : 0<v)
    (height : 1+729*s=2^40*v) (phase : v%4=3) (charge : (10+9216*s)%4782969=4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    (P (9*(1+729*s)-1) ↔ P 1) ↔
    ∀ u H w : ℕ, Odd u → 3^29*v=1+4*u → u%4=1 → Odd w → 9*u=1+2^H*w →
      2≤H → H<30 → H≠7 → (P w ↔ P 1) := by
  apply (four_cases hp hw pos height phase charge below).trans
  refine ⟨And.left, fun p=>⟨p,?_⟩⟩
  intro u w ou shape ph ow third bad
  have need : P (9*u-1) ↔ P 1 := by
    rcases bad with a|b|c|d
    · exact minusOne hp hw height shape (by clear * -a;omega) below
    · exact minusSeventeen hp hw height shape (by clear * -b;omega) below
    · exact lastTwo hp (by clear * -c;omega) (TriplingLowerFirstSignedCofactor.nested hp hw s 12 1 u v pos ou height shape charge below).1
    · exact lastTwo hp (by clear * -d;omega) (TriplingLowerFirstSignedCofactor.nested hp hw s 12 1 u v pos ou height shape charge below).1
  have c2 : 9*(3*u)=1+2^2*w := by clear * -third;omega
  exact (label hp (ClockTwo4510ThirdClockNeighbor.thirdClock (3*u) 2 w (by decide) c2)).symm.trans
    (by simpa only [←Nat.mul_assoc] using need)

#print axioms heightForty
end CollatzConjecture.TriplingLowerFirstMiddleGate
