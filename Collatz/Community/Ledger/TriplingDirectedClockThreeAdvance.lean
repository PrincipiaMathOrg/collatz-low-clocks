import Collatz.Ledger.TriplingRevisedRank
import Collatz.Ledger.TriplingShallowAdaptive
namespace CollatzConjecture.TriplingDirectedClockThreeAdvance
open Function
set_option maxHeartbeats 1800000

private theorem label {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (j x : ℕ) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {a : ℕ}
    (binary : a%256=199 ∨ a%256=91) (one : a%4782969≠1) (neg : a%4782969≠4782952) :
    W a=a := by
  have ne {M r : ℕ} (co : 256∣M) (r1 : r%256≠199) (r2 : r%256≠91) : a%M≠r := by
    intro h
    have w := congrArg (fun x=>x%256) h
    change (a%M)%256=r%256 at w
    rw [Nat.mod_mod_of_dvd a co] at w
    rcases binary with h|h <;> omega
  have p16 : a%16≠1 := by rcases binary with h|h <;> omega
  have p4 : a%4≠1 := by rcases binary with h|h <;> omega
  have ex : extendedTriplingWeight a=a := by
    simp only [extendedTriplingWeight,ne (M:=8192) (r:=2031) (by decide) (by decide) (by decide),
      p16,one,neg,ne (M:=1099511627776) (r:=1099511627759) (by decide) (by decide) (by decide),
      ne (M:=1099511627776) (r:=1099511627768) (by decide) (by decide) (by decide),
      ne (M:=1099511627776) (r:=1099511627775) (by decide) (by decide) (by decide),
      ne (M:=1099511627776) (r:=0) (by decide) (by decide) (by decide),ite_false,one_mul]
  exact Nat.le_antisymm (hw.2.2 a ex (Or.inl p4) (ne (by decide) (by decide) (by decide))) (by simpa only [ex] using hw.1 a)

private theorem minus_run {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (h v : ℕ) (pos : 0<v) : P (2^h*v-1) ↔ P (3^h*v-1) := by
  simpa only [adaptive_odd_shift h v pos] using label hp h (2^h*v-1)

private theorem plus_run {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n))
    (h v : ℕ) : P (4^h*v+1) ↔ P (3^h*v+1) := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    have step (t : ℕ) : P (4*t+1) ↔ P (3*t+1) := by
      have eq : shortcutStep^[2] (4*t+1)=3*t+1 := by
        have lift := shortcutIterate_add_pow 2 1 t
        change shortcutStep^[2] (1+4*t)=1+3*t at lift
        simpa [Nat.add_comm] using lift
      exact eq ▸ label hp 2 (4*t+1)
    calc
      _ ↔ P (3*(4^h*v)+1) := by simpa only [pow_succ',Nat.mul_assoc] using step (4^h*v)
      _ ↔ P (3^h*(3*v)+1) := by rw [show 3*(4^h*v)=4^h*(3*v) by ring];exact ih _
      _ ↔ _ := by rw [pow_succ];ring_nf

private theorem square_fee (n : ℕ) (lo : 49≤n) :
    27*98538*(2+3^(n/2))+8 < 2048*2^n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases low : n<51
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    have a:=ih k (by omega) (by omega)
    rw [show (k+2)/2=k/2+1 by omega,pow_succ,pow_add]
    omega

private theorem trace (m H p b s : ℕ) (co : Nat.Coprime (3^m) (2^H))
    (divides : (3^m*s+b)%2^H=0) (lt : s<2^H)
    (slope : shortcutSlope H s=3^p)
    (terminal : 3^m*2^H*(shortcutStep^[H] s+1)=3^p*(3^m*s+b))
    {a x : ℕ} (eqn : 3^m*a+b=2^H*x) :
    3^m*(shortcutStep^[H] a+1)=3^p*x := by
  have am : a ≡ s [MOD 2^H] := by
    apply Nat.ModEq.cancel_left_of_coprime co.symm
    apply Nat.ModEq.add_right_cancel' b
    change (3^m*a+b)%2^H=(3^m*s+b)%2^H
    rw [eqn,divides,Nat.mul_mod_right]
  have rem : a%2^H=s := Eq.trans (show a%2^H=s%2^H from am) (Nat.mod_eq_of_lt lt)
  let t:=a/2^H
  have ax : a=s+2^H*t := by rw [←rem];exact (Nat.mod_add_div ..).symm
  rw [ax,shortcutIterate_add_pow,slope]
  apply Nat.eq_of_mul_eq_mul_left (n:=2^H) (by positivity)
  calc
    _ = 3^m*2^H*(shortcutStep^[H] s+1)+3^p*3^m*2^H*t := by ring
    _ = 3^p*(3^m*a+b) := by rw [terminal,ax];ring
    _ = _ := by rw [eqn];ring

private theorem turn {P : ℕ → Prop} (hp : ∀ n,P n↔P (shortcutStep n)) (s : ℕ)
    (phase : s%4=3) : P (s-1) ↔ P (3*s-1) := by
  obtain ⟨t,ht⟩ : ∃ t,s=4*t+3 := ⟨s/4,by omega⟩
  have join : shortcutStep^[2] (s-1)=shortcutStep^[2] (3*s-1) := by
    subst s
    have x:=shortcutIterate_add_pow 2 2 t
    have y:=shortcutIterate_add_pow 2 0 (3*t+2)
    change shortcutStep^[2] (2+4*t)=2+3*t at x
    change shortcutStep^[2] (0+4*(3*t+2))=0+1*(3*t+2) at y
    rw [show 4*t+3-1=2+4*t by omega,show 3*(4*t+3)-1=0+4*(3*t+2) by omega,x,y];omega
  exact (label hp 2 _).trans (join ▸ (label hp 2 _).symm)

private theorem aLo {P : ℕ → Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {n u a : ℕ} (up : 0<u) (shape : 3^11*a+4851143=1*2^22*(2^(n+49)*u)) :
    P a ↔ P (3^(n+46)*u-1) := by
  have base : 3^11*a+4851143=2^30*(1*2^(n+41)*u) := by
    rw [shape];simp only [pow_add];ring
  have lifted:=trace 11 30 16 4851143 4194395 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) base
  have eqn : shortcutStep^[30] a=2^(n+41)*(3^5*u)-1 := by
    apply Nat.eq_sub_of_add_eq
    norm_num only [Nat.reducePow,Nat.reduceMul] at lifted ⊢
    linarith only [lifted]
  calc
    P a ↔ P (2^(n+41)*(3^5*u)-1) := eqn ▸ label hp 30 a
    _ ↔ P (3^(n+41)*(3^5*u)-1) := minus_run hp _ _ (by positivity)
    _ ↔ _ := by rw [pow_add,pow_add];ring_nf

private theorem aHi {P : ℕ → Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {n u a : ℕ} (up : 0<u) (shape : 3^11*a+43837434=9*2^22*(2^(n+49)*u)) :
    P a ↔ P (3^(n+49)*u-1) := by
  have base : 3^11*a+43837434=2^23*(9*2^(n+48)*u) := by
    rw [shape];simp only [pow_add];ring
  have lifted:=trace 11 23 10 43837434 4195122 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) base
  have eqn : shortcutStep^[23] a=2^(n+48)*(3^1*u)-1 := by
    apply Nat.eq_sub_of_add_eq
    norm_num only [Nat.reducePow,Nat.reduceMul] at lifted ⊢
    linarith only [lifted]
  calc
    P a ↔ P (2^(n+48)*(3^1*u)-1) := eqn ▸ label hp 23 a
    _ ↔ P (3^(n+48)*(3^1*u)-1) := minus_run hp _ _ (by positivity)
    _ ↔ _ := by rw [pow_add,pow_add];ring_nf

private theorem bLo {P : ℕ → Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {n u a : ℕ} (up : 0<u) (shape : 3^6*a+15581=1*2^14*(2^(n+49)*u)) :
    P a ↔ P (3^(n+44)*u-1) := by
  have base : 3^6*a+15581=2^28*(1*2^(n+35)*u) := by
    rw [shape];simp only [pow_add];ring
  have lifted:=trace 6 28 15 15581 188530779 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) base
  have eqn : shortcutStep^[28] a=2^(n+35)*(3^9*u)-1 := by
    apply Nat.eq_sub_of_add_eq
    norm_num only [Nat.reducePow,Nat.reduceMul] at lifted ⊢
    linarith only [lifted]
  calc
    P a ↔ P (2^(n+35)*(3^9*u)-1) := eqn ▸ label hp 28 a
    _ ↔ P (3^(n+35)*(3^9*u)-1) := minus_run hp _ _ (by positivity)
    _ ↔ _ := by rw [pow_add,pow_add];ring_nf

private theorem bHi {P : ℕ → Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {n u a : ℕ} (up : 0<u) (shape : 3^6*a+140958=9*2^14*(2^(n+49)*u)) :
    P a ↔ P (3^(n+48)*u-1) := by
  have base : 3^6*a+140958=2^17*(9*2^(n+46)*u) := by
    rw [shape];simp only [pow_add];ring
  have lifted:=trace 6 17 6 140958 49970 (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) base
  have eqn : shortcutStep^[17] a=2^(n+46)*(3^2*u)-1 := by
    apply Nat.eq_sub_of_add_eq
    norm_num only [Nat.reducePow,Nat.reduceMul] at lifted ⊢
    linarith only [lifted]
  calc
    P a ↔ P (2^(n+46)*(3^2*u)-1) := eqn ▸ label hp 17 a
    _ ↔ P (3^(n+46)*(3^2*u)-1) := minus_run hp _ _ (by positivity)
    _ ↔ _ := by rw [pow_add,pow_add];ring_nf

private theorem regular {P : ℕ→Prop} (hp : ∀ x,P x↔P (shortcutStep x))
    {k u B c : ℕ} (lo : 49≤k) (up : 0<u)
    (par : 27*B+7=2048*(2^k*u)) (eqn : 9*c+1=2*(2^k*u))
    (lower : ∀ y,0<y → 98538*y<B → P y)
    (direct : P c → P (9*c-1)) : P (3^k*u-1) := by
  obtain ⟨t,tk⟩ : ∃ t,k=t+2 := ⟨k-2,by omega⟩
  have split : 2^k*u=4*(2^t*u) := by rw [tk,pow_add];ring
  obtain ⟨j,hj⟩ : ∃ j,c=3+4*j := ⟨c/4,by rw [split] at eqn;omega⟩
  have walk:=shortcutIterate_add_pow 2 3 j
  change shortcutStep^[2] (3+4*j)=8+9*j at walk
  have cent : P c↔P (2^t*(2*u)+1) := by
    rw [←hj] at walk
    have val : 8+9*j=2^t*(2*u)+1 := by rw [split,hj] at eqn;linarith only [eqn]
    rw [←val,←walk];exact label hp 2 c
  have paid_bound:=Nat.mul_lt_mul_of_pos_right (square_fee k lo) up
  have donor {a : ℕ} (positive : 0<a) (small : a≤2+3^(k/2)*u) : P a := by
    apply lower a positive
    nlinarith only [small,par,paid_bound,up]
  have pc : P c := by
    apply cent.mpr
    cases em (t%2=0) with
    | inl h =>
      obtain ⟨i,ti⟩ : ∃ i,t=2*i := ⟨t/2,by omega⟩
      have sh : 2^t=4^i := by rw [ti,pow_mul];rfl
      rw [sh];apply (plus_run hp i (2*u)).mpr
      apply donor (by positivity)
      rw [show k/2=i+1 by clear * -tk ti;omega,pow_succ];nlinarith only [Nat.zero_le (3^i*u)]
    | inr h =>
      obtain ⟨i,ti⟩ : ∃ i,t=2*i+1 := ⟨t/2,by omega⟩
      have sh : 2^t*(2*u)=4^(i+1)*u := by rw [ti,pow_succ,pow_mul,pow_succ];ring
      rw [sh];apply (plus_run hp (i+1) u).mpr
      apply donor (by positivity);rw [show k/2=i+1 by clear * -tk ti;omega];omega
  have eqh : shortcutStep (9*c-1)=2^k*u-1 := by
    have h:9*c-1=2*(2^k*u-1) := by rw [split] at eqn ⊢;omega
    rw [h];simp [shortcutStep]
  exact (minus_run hp k u up).mp (eqh ▸ (hp _).mp (direct pc))

private theorem buy91 {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {x : ℕ}
    (dx : x%256=91) (tx : x%243=91) :
    0<x ∧ x%36=19 ∧ W x=x ∧ (27*x-1)%16=8 := by
  refine ⟨by omega,by omega,light hw (Or.inr dx) ?_ ?_,by omega⟩
  · intro h
    have ne : (91 : ℕ)≠1%243 := by decide
    apply ne
    exact tx ▸ (Nat.mod_mod_of_dvd x (by decide : 243∣4782969)).symm.trans
      (congrArg (fun y=>y%243) h)
  · intro h
    have ne : (91 : ℕ)≠4782952%243 := by decide
    apply ne
    exact tx ▸ (Nat.mod_mod_of_dvd x (by decide : 243∣4782969)).symm.trans
      (congrArg (fun y=>y%243) h)

/-- The clock-three advance uses only the directed clock-two and clock-three
gates from the six-clock hypothesis. Every gate is light and lies below the
original parent. The interval constant in the hypotheses is 98538. -/
theorem crest_advance {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ x,P x↔P (shortcutStep x))
    (hw : TriplingRaisedWeightCompatible W) {r u B : ℕ} (deep : 57≤r) (odd : Odd u)
    (physical : (2^r*u)%243=65) (parent : 27*B+7=8*(2^r*u))
    (lower : ∀ y,0<y → 98538*y<B → P y)
    (direct : ∀ a,0<a → a%36=19 → W a=a → a<B →
      ((27*a-1)%8=4 ∨ (27*a-1)%16=8) → P a → P (9*a-1))
    (paidOne : (3^(r-19)*u)%4=1 → P (3^(r-19+8)*u-1))
    (paidThree : (3^(r-19)*u)%4=3 → P (3^(r-19+7)*u-1)) :
    P (3^(r-8)*u-1) ∧ ((3^(r-8)*u)%4=3 → P (3^(r-8+1)*u-1)) := by
  obtain ⟨n,rfl⟩ : ∃ n,r=n+57 := ⟨r-57,by clear * -deep;omega⟩
  simp only [show n+57-19=n+38 by clear * -n;omega,show n+57-8=n+49 by clear * -n;omega] at *
  let X:=2^(n+49)*u
  have xx : 2^(n+57)*u=256*X := by dsimp [X];simp only [pow_add];ring
  rw [xx] at physical parent
  have par : 27*B+7=2048*X := by clear * -parent;omega
  have large : 2^49≤X := by
    have positive : 0<2^n*u := Nat.mul_pos (by positivity) odd.pos
    have q := Nat.mul_le_mul_left (2^49) positive
    change 2^49*1≤2^49*(2^n*u) at q
    dsimp [X];rw [pow_add];linarith only [q]
  have binary : 256∣X := by
    dsimp [X];rw [pow_add];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 256∣2^49) _) _
  obtain ⟨t,xt⟩ := binary
  have tern : X%243=5 := by
    change X ≡ 5 [MOD 243]
    exact Nat.ModEq.cancel_left_of_coprime (c:=256) (by decide) physical
  have priced : P (3^(n+49)*u-1) := by
    by_cases exceptional : X%43046721=5
    · obtain ⟨j,xj⟩ : ∃ j,X=5+43046721*j := ⟨X/43046721,by rw [←exceptional];exact (Nat.mod_add_div ..).symm⟩
      let a:=91+2^22*3^5*j
      let b:=91+2^14*3^10*j
      have xA := buy91 hw (x:=a) (by dsimp [a];clear * -j;omega) (by dsimp [a];clear * -j;omega)
      have pA := direct a xA.1 xA.2.1 xA.2.2.1 (by dsimp [a];linarith only [par,xj,Nat.zero_le j]) (Or.inr xA.2.2.2)
      have xB := buy91 hw (x:=b) (by dsimp [b];clear * -j;omega) (by dsimp [b];clear * -j;omega)
      have pB := direct b xB.1 xB.2.1 xB.2.2.1 (by dsimp [b];linarith only [par,xj,Nat.zero_le j]) (Or.inr xB.2.2.2)
      have al : 3^11*a+4851143=1*2^22*X := by dsimp [a];clear * -xj;omega
      have ah : 3^11*(9*a-1)+43837434=9*2^22*X := by dsimp [a];clear * -xj;omega
      have bl : 3^6*b+15581=1*2^14*X := by dsimp [b];clear * -xj;omega
      have bh : 3^6*(9*b-1)+140958=9*2^14*X := by dsimp [b];clear * -xj;omega
      by_cases first : (3^(n+38)*u)%4=1
      · exact (aHi hp (n:=n) odd.pos ah).mp (pA ((aLo hp (n:=n) odd.pos al).mpr (paidOne first)))
      · have od : Odd (3^(n+38)*u) := Odd.mul (Odd.pow (by decide : Odd 3)) odd
        have three : (3^(n+38)*u)%4=3 := by rw [Nat.odd_iff] at od;clear * -od first;omega
        have phase (j : ℕ) (h : 3^j%4=1) : (3^(n+38+j)*u)%4=3 := by
          rw [pow_add,show 3^(n+38)*3^j*u=(3^(n+38)*u)*3^j by ring,Nat.mul_mod,three,h]
        have conn (i : ℕ) (h : (3^i*u)%4=3) : P (3^i*u-1) ↔ P (3^(i+1)*u-1) := by
          simpa only [pow_succ',Nat.mul_assoc] using turn hp (3^i*u) h
        have low := (conn (n+44) (phase 6 (by decide))).mpr (paidThree three)
        exact (conn (n+48) (phase 10 (by decide))).mp ((bHi hp (n:=n) odd.pos bh).mp
          (pB ((bLo hp (n:=n) odd.pos bl).mpr low)))
    · let c:=(2*X-1)/9
      have eqn : 9*c+1=2*X := by dsimp [c];clear * -tern;omega
      have cb : c%256=199 := by clear * -xt eqn;omega
      have co : c%4782969≠1 := by
        intro bad
        have cr : c=1+4782969*(c/4782969) := by rw [←bad];exact (Nat.mod_add_div ..).symm
        have a : 2*X=10+43046721*(c/4782969) := by linarith only [eqn,cr]
        apply exceptional
        change X≡5 [MOD 43046721]
        apply Nat.ModEq.cancel_left_of_coprime (c:=2) (by decide)
        change (2*X)%43046721=10%43046721
        rw [a,Nat.add_mul_mod_self_left]
      have cm : c%4782969≠4782952 := by
        have z : c%27=1 := by clear * -eqn tern;omega
        intro h
        have t:=congrArg (fun y=>y%27) h
        change (c%4782969)%27=4782952%27 at t
        exact (by decide : (1:ℕ)≠4782952%27) (by simpa only [Nat.mod_mod_of_dvd c (by decide : 27∣4782969),z] using t)
      exact regular hp (k:=n+49) (by clear * -n;omega) odd.pos par eqn lower
        (direct c (by clear * -eqn large;omega) (by clear * -eqn tern cb;omega)
          (light hw (Or.inl cb) co cm) (by clear * -par eqn large;omega)
          (Or.inl (by clear * -cb;omega)))
  refine ⟨priced,fun sign=>?_⟩
  simpa only [pow_succ',Nat.mul_assoc] using (turn hp _ sign).mp priced

#print axioms crest_advance
end CollatzConjecture.TriplingDirectedClockThreeAdvance
