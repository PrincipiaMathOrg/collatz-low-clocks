import Collatz.Community.Ledger.TriplingOriginalOffsetImage

/-! # A paid rational period for the original A15 offset

Michael supplied the two scaled clocks at numerators 79 and 29. The
ordinary cycles and the original offset are due to 313, and the paired
calculation supplied the normalized image. The balanced period and its
height-50 refinement use the same free cofactor along each edge. The
constructive and 225 audits checked the boundary and both residual domains.
The two surviving comparisons remain open under the indicated scaling laws.
-/

namespace CollatzConjecture.TriplingOriginalOffsetPaidPeriod

set_option maxRecDepth 4096

private abbrev Invariant (P : ℕ → Prop) := ∀ n, 0<n → (P n ↔ P (shortcutStep n))
private abbrev Scale (P : ℕ → Prop) (j : ℕ) :=
  ∀ x : ℕ, 0<x → Odd x → ¬ 3 ∣ x → (P (3^j*x) ↔ P x)

-- An integer witness carries the integrality of a rational coordinate along a clock.
private def Label (P : ℕ → Prop) (n : ℕ) := ∃ x : ℕ, 11*x=n ∧ P x
private abbrev X (P : ℕ → Prop) (c h e r : ℕ) := Label P (c+2^h*3^e*r)

private theorem label_mul {P : ℕ → Prop} (x : ℕ) : Label P (11*x) ↔ P x := by
  constructor
  · rintro ⟨y,hy,py⟩
    obtain rfl : y=x := by omega
    exact py
  · exact fun px => ⟨x,rfl,px⟩

private theorem label_div {P : ℕ → Prop} {n : ℕ} (hn : 11 ∣ n) :
    Label P n ↔ P (n/11) := by
  obtain ⟨x,rfl⟩ := hn
  simpa using (label_mul (P:=P) x)

private theorem mod_coeff (c a v : ℕ) :
    (c+a*(v%11))%11=(c+a*v)%11 := by
  rw [Nat.add_mod c (a*(v%11)),Nat.add_mod c (a*v),Nat.mul_mod a (v%11),
      Nat.mul_mod a v,Nat.mod_mod]

private theorem integral (c a r z : ℕ) (hz : r%11=z) (hc : (c+a*z)%11=0) :
    11 ∣ c+a*r := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← mod_coeff,hz,hc]

private theorem iter_label {P : ℕ → Prop} (hp : Invariant P) (j x : ℕ) (hx : 0<x) :
    P x ↔ P (shortcutStep^[j] x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    apply (hp x hx).trans
    apply ih
    unfold shortcutStep
    split
    next even => have h := Nat.even_iff.mp even; omega
    next => omega

/-- A fixed numerator clock and its complete residue condition at denominator eleven. -/
private structure Clock (c m o d : ℕ) where
  residue : ℕ
  first : ℕ
  last : ℕ
  positive : 0<first
  source : 11*first=c+2^m*residue
  target : 11*last=d+3^o*residue
  residues : ∀ i : Fin 11, ((c+2^m*i.val)%11=0 → i.val=residue) ∧
    ((d+3^o*i.val)%11=0 → i.val=residue)
  trace : shortcutStep^[m] first=last
  slope : shortcutSlope m first=3^o

private theorem clock_label {P : ℕ → Prop} (hp : Invariant P) {c m o d : ℕ}
    (clock : Clock c m o d) (v : ℕ) :
    Label P (c+2^m*v) ↔ Label P (d+3^o*v) := by
  by_cases good : v%11=clock.residue
  · obtain ⟨t,ht⟩ : ∃ t, v=clock.residue+11*t :=
      ⟨v/11,by simpa only [good] using (Nat.mod_add_div v 11).symm⟩
    have source : c+2^m*v=11*(clock.first+2^m*t) := by
      rw [ht]
      calc
        c+2^m*(clock.residue+11*t) = (c+2^m*clock.residue)+11*(2^m*t) := by ring
        _ = _ := by rw [← clock.source]; ring
    have target : d+3^o*v=11*(clock.last+3^o*t) := by
      rw [ht]
      calc
        d+3^o*(clock.residue+11*t) = (d+3^o*clock.residue)+11*(3^o*t) := by ring
        _ = _ := by rw [← clock.target]; ring
    rw [source,target,label_mul,label_mul]
    have run := iter_label hp m (clock.first+2^m*t) (by have := clock.positive; omega)
    rwa [shortcutIterate_add_pow,clock.trace,clock.slope] at run
  · have residue := clock.residues ⟨v%11,Nat.mod_lt _ (by decide)⟩
    constructor
    · rintro ⟨x,hx,_⟩
      exact (good (residue.1 (by rw [mod_coeff,← hx]; simp))).elim
    · rintro ⟨x,hx,_⟩
      exact (good (residue.2 (by rw [mod_coeff,← hx]; simp))).elim

private theorem ordinary {P : ℕ → Prop} (hp : Invariant P) {c m o d : ℕ}
    (clock : Clock c m o d) (h e r : ℕ) :
    X P c (h+m) e r ↔ X P d h (e+o) r := by
  have run := clock_label hp clock (2^h*3^e*r)
  change Label P (c+2^(h+m)*3^e*r) ↔ Label P (d+2^h*3^(e+o)*r)
  rw [show c+2^(h+m)*3^e*r=c+2^m*(2^h*3^e*r) by rw [pow_add]; ring,
      show d+2^h*3^(e+o)*r=d+3^o*(2^h*3^e*r) by rw [pow_add]; ring]
  exact run

private def scaled79 : Clock (3^10*79) 48 18 7 :=
  ⟨3,76765903163349,105660134,by decide,by decide,by decide,by decide,
   by decide +kernel,by decide +kernel⟩

private def cycle7 : Clock 7 6 2 7 :=
  ⟨9,53,8,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def cycle79 : Clock 79 14 8 79 :=
  ⟨4,5965,2393,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def cycle70 : Clock 70 14 8 70 :=
  ⟨8,11922,4778,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def to79 : Clock 70 5 3 79 :=
  ⟨4,18,17,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def scaled29 : Clock (3^12*29) 48 17 13 :=
  ⟨1,25588635647495,11740016,by decide,by decide,by decide,by decide,
   by decide +kernel,by decide +kernel⟩

private def to13 : Clock 29 50 28 13 :=
  ⟨4,409418147942775,8318833619987,by decide,by decide,by decide,by decide,
   by decide +kernel,by decide +kernel⟩

private def to29 : Clock 70 3 1 29 :=
  ⟨5,10,4,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

private def from29 : Clock 29 2 2 79 :=
  ⟨1,3,8,by decide,by decide,by decide,by decide,by decide +kernel,by decide +kernel⟩

/-- Scale only the positive odd ternary unit represented by the numerator. -/
private theorem licensed {P : ℕ → Prop} {j : ℕ} (law : Scale P j)
    (cop : Nat.Coprime 11 (3^j)) (c v : ℕ) (pos : 0<c) (odd : c%2=1) (unit : c%3≠0) :
    Label P (c+6*v) ↔ Label P (3^j*(c+6*v)) := by
  by_cases ok : 11 ∣ c+6*v
  · obtain ⟨x,hx⟩ := ok
    have xp : 0<x := by have := Nat.lt_of_lt_of_le pos (Nat.le_add_right c (6*v)); omega
    have xo : Odd x := ⟨x/2,by omega⟩
    have xu : ¬3 ∣ x := by rintro ⟨b,hb⟩; omega
    rw [hx,show 3^j*(11*x)=11*(3^j*x) by ring,label_mul,label_mul]
    exact (law x xp xo xu).symm
  · constructor
    · rintro ⟨x,hx,_⟩
      exact (ok ⟨x,hx.symm⟩).elim
    · rintro ⟨x,hx,_⟩
      exact (ok (cop.dvd_of_dvd_mul_left ⟨x,hx.symm⟩)).elim

private theorem scaled48 {P : ℕ → Prop} (hp : Invariant P) {j c o d : ℕ}
    (law : Scale P j) (cop : Nat.Coprime 11 (3^j))
    (pos : 0<c) (odd : c%2=1) (unit : c%3≠0)
    (clock : Clock (3^j*c) 48 o d) (h e r : ℕ) :
    X P c (h+48) (e+1) r ↔ X P d h (e+(1+j+o)) r := by
  let v := 2^h*2^47*3^e*r
  have form : c+2^(h+48)*3^(e+1)*r=c+6*v := by dsimp [v]; rw [pow_add,pow_succ]; ring
  have first := licensed law cop c v pos odd unit
  have rest := clock_label hp clock (2^h*3^(e+(1+j))*r)
  change Label P (c+2^(h+48)*3^(e+1)*r) ↔ Label P (d+2^h*3^(e+(1+j+o))*r)
  rw [form]
  apply first.trans
  rw [show 3^j*(c+6*v)=3^j*c+2^48*(2^h*3^(e+(1+j))*r) by dsimp [v]; simp only [pow_add,pow_one]; ring,
      show d+2^h*3^(e+(1+j+o))*r=d+3^o*(2^h*3^(e+(1+j))*r) by simp only [pow_add]; ring]
  exact rest

private theorem edge79 {P} (hp : Invariant P) (s10 : Scale P 10) (h e r : ℕ) :
    X P 79 (h+54) (e+1) r ↔ X P 79 (h+48) (e+3) r := by
  have esc := scaled48 hp s10 (by decide) (by decide) (by decide) (by decide) scaled79
  exact (esc (h+6) e r).trans ((ordinary hp cycle7 h (e+29) r).trans (esc h (e+2) r).symm)

/-- Seven licensed six-bit moves and three ordinary fourteen-bit moves give a ten-trit period. -/
private theorem balanced {P} (hp : Invariant P) (s10 : Scale P 10) (k r : ℕ) :
    X P 79 (k+50) 6 r ↔ X P 79 (k+50) 16 r := by
  calc
    X P 79 (k+50) 6 r ↔ X P 79 (k+56) 4 r := (edge79 hp s10 (k+2) 3 r).symm
    _ ↔ X P 79 (k+62) 2 r := (edge79 hp s10 (k+8) 1 r).symm
    _ ↔ X P 79 (k+48) 10 r := ordinary hp cycle79 (k+48) 2 r
    _ ↔ X P 79 (k+54) 8 r := (edge79 hp s10 k 7 r).symm
    _ ↔ X P 79 (k+60) 6 r := (edge79 hp s10 (k+6) 5 r).symm
    _ ↔ X P 79 (k+66) 4 r := (edge79 hp s10 (k+12) 3 r).symm
    _ ↔ X P 79 (k+52) 12 r := ordinary hp cycle79 (k+52) 4 r
    _ ↔ X P 79 (k+58) 10 r := (edge79 hp s10 (k+4) 9 r).symm
    _ ↔ X P 79 (k+64) 8 r := (edge79 hp s10 (k+10) 7 r).symm
    _ ↔ X P 79 (k+50) 16 r := ordinary hp cycle79 (k+50) 8 r

private theorem three_cycles {P} (hp : Invariant P) (h e r : ℕ) :
    X P 70 (h+42) e r ↔ X P 70 h (e+24) r :=
  (ordinary hp cycle70 (h+28) e r).trans ((ordinary hp cycle70 (h+14) (e+8) r).trans
    (ordinary hp cycle70 h (e+16) r))

private theorem arm51 {P} (hp : Invariant P) (e r : ℕ) :
    X P 70 0 (e+32) r ↔ X P 79 51 (e+3) r :=
  ((ordinary hp cycle70 42 e r).trans (three_cycles hp 0 (e+8) r)).symm.trans
    (ordinary hp to79 51 e r)

private theorem arm50 {P} (hp : Invariant P) (e r : ℕ) :
    X P 70 13 (e+24) r ↔ X P 79 50 (e+3) r :=
  (three_cycles hp 13 e r).symm.trans (ordinary hp to79 50 e r)

private theorem shift29 {P} (hp : Invariant P) (s12 : Scale P 12) (h e r : ℕ) :
    X P 29 (h+48) (e+1) r ↔ X P 29 (h+50) (e+2) r :=
  (scaled48 hp s12 (by decide) (by decide) (by decide) (by decide) scaled29 h e r).trans
    (ordinary hp to13 h (e+2) r).symm

private theorem arm29 {P} (hp : Invariant P) (s12 : Scale P 12) (e r : ℕ) :
    X P 70 9 (e+24) r ↔ X P 79 50 (e+5) r :=
  (three_cycles hp 9 e r).symm.trans ((ordinary hp to29 48 e r).trans
    ((shift29 hp s12 0 e r).trans ((shift29 hp s12 2 (e+1) r).trans
    (ordinary hp from29 50 (e+3) r))))

private theorem value {P : ℕ → Prop} (c a r z : ℕ) (hr : 0<r) (ha : 0<a)
    (phase : r%11=z) (fits : (c+a*z)%11=0) :
    0<(c+a*r)/11 ∧ 11*((c+a*r)/11)=c+a*r ∧
    (Label P (c+a*r) ↔ P ((c+a*r)/11)) := by
  have div := integral c a r z phase fits
  have eqn := Nat.mul_div_cancel' div
  have pos : 0<c+a*r := Nat.add_pos_right c (Nat.mul_pos ha hr)
  exact ⟨by omega,eqn,label_div div⟩

private theorem quotients {P} (c d a b r z : ℕ) (hr : 0<r) (ha : 0<a) (hb : 0<b)
    (phase : r%11=z) (lower : (c+a*z)%11=0) (upper : (d+b*z)%11=0)
    (path : Label P (c+a*r) ↔ Label P (d+b*r)) :
    P ((c+a*r)/11) ↔ P ((d+b*r)/11) :=
  (value c a r z hr ha phase lower).2.2.symm.trans
    (path.trans (value d b r z hr hb phase upper).2.2)

private theorem middle50 {P} (hp : Invariant P) (s10 : Scale P 10) (r : ℕ)
    (hr : 0<r) (phase : r%11=3) :
    P ((79+2^50*3^6*r)/11) ↔ P ((79+2^50*3^16*r)/11) :=
  quotients 79 79 _ _ r 3 hr (by decide) (by decide) phase (by decide) (by decide)
    (balanced hp s10 0 r)

/-- The thirty-fifth and forty-fifth powers give the same quotient label throughout this phase. -/
theorem paid_period
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (s10 : ∀ x : ℕ,
      0 < x → Odd x → ¬ 3 ∣ x → (P (3^10 * x) ↔ P x))
    (r : ℕ) (hr : 0 < r) (phase : r % 11 = 7) :
    P ((70 + 3^35 * r) / 11) ↔
    P ((70 + 3^45 * r) / 11) := by
  apply quotients 70 70 (3^35) (3^45) r 7 hr (by decide) (by decide) phase
    (by decide) (by decide)
  exact (arm51 hp 3 r).trans ((balanced hp s10 1 r).trans (arm51 hp 13 r).symm)

private abbrev Pair (P : ℕ → Prop) (g u : ℕ) :=
  P ((70+3^g*u)/11) ↔ P ((70+3^(g+10)*u)/11)

private theorem pay13 {P} (hp : Invariant P) (s10 : Scale P 10) (r : ℕ)
    (hr : 0<r) (phase : r%11=3) : Pair P 27 (2^13*r) := by
  have lo := quotients 70 79 (2^13*3^27) (2^50*3^6) r 3 hr (by decide) (by decide)
    phase (by decide) (by decide) (arm50 hp 3 r)
  have hi := quotients 70 79 (2^13*3^37) (2^50*3^16) r 3 hr (by decide) (by decide)
    phase (by decide) (by decide) (arm50 hp 13 r)
  change P ((70+3^27*(2^13*r))/11) ↔ P ((70+3^37*(2^13*r))/11)
  rw [show 3^27*(2^13*r)=(2^13*3^27)*r by ring,
      show 3^37*(2^13*r)=(2^13*3^37)*r by ring]
  exact lo.trans ((middle50 hp s10 r hr phase).trans hi.symm)

private theorem pay9 {P} (hp : Invariant P) (s10 : Scale P 10) (s12 : Scale P 12)
    (r : ℕ) (hr : 0<r) (phase : r%11=4) : Pair P 27 (2^9*r) := by
  have lo := quotients 70 79 (2^9*3^27) (2^50*3^8) r 4 hr (by decide) (by decide)
    phase (by decide) (by decide) (arm29 hp s12 3 r)
  have hi := quotients 70 79 (2^9*3^37) (2^50*3^18) r 4 hr (by decide) (by decide)
    phase (by decide) (by decide) (arm29 hp s12 13 r)
  have same (e : ℕ) : (79+2^50*3^(e+2)*r)/11=(79+2^50*3^e*(9*r))/11 := by
    rw [show 2^50*3^(e+2)*r=2^50*3^e*(9*r) by rw [pow_add]; ring]
  rw [same 6] at lo
  rw [same 16] at hi
  have phase9 : (9*r)%11=3 := by rw [Nat.mul_mod 9 r,phase]
  have mid := middle50 hp s10 (9*r) (Nat.mul_pos (by decide) hr) phase9
  change P ((70+3^27*(2^9*r))/11) ↔ P ((70+3^37*(2^9*r))/11)
  rw [show 3^27*(2^9*r)=(2^9*3^27)*r by ring,
      show 3^37*(2^9*r)=(2^9*3^37)*r by ring]
  exact lo.trans (mid.trans hi.symm)

private abbrev Original (P : ℕ → Prop) := ∀ n : ℕ,
  P ((70+3^18*(1416+2673*n))/11) ↔ P ((70+3^28*(1416+2673*n))/11)
private abbrev Image (P : ℕ → Prop) (p u : ℕ) :=
  P ((70+3^18*(3^(1+8*p)*u))/11) ↔ P ((70+3^28*(3^(1+8*p)*u))/11)

private theorem image_pair {P} (p u : ℕ) : Image P p u ↔ Pair P (19+8*p) u := by
  unfold Image Pair
  rw [show 3^18*(3^(1+8*p)*u)=3^(19+8*p)*u by simp only [pow_add,pow_one]; ring,
      show 3^28*(3^(1+8*p)*u)=3^(19+8*p+10)*u by simp only [pow_add,pow_one]; ring]

private theorem phase_one (u : ℕ) : (2^14*u)%891=472 ↔ u%891=640 := by
  change (16384*u)%891=472 ↔ u%891=640
  constructor
  · intro h
    have eqn : (394*(16384*u))%891=640 := by rw [Nat.mul_mod 394 _,h]
    rw [show 394*(16384*u)=u+891*(7245*u) by ring] at eqn
    simpa using eqn
  · intro h
    rw [Nat.mul_mod 16384 u,h]

private theorem deep_phase (t u : ℕ) (h : (2^(14*(t+2))*u)%891=472) :
    (3^(8*t)*u)%11=7 := by
  have reduced := congrArg (fun n : ℕ => n%11) h
  change (2^(14*(t+2))*u)%891%11=472%11 at reduced
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 891)] at reduced
  have base : 2^14 ≡ 3^8 [MOD 11] := by decide
  have terms : (2^(14*(t+2))*u)%11=(3^(8*(t+2))*u)%11 := by
    simpa only [pow_mul,Nat.ModEq] using ((base.pow (t+2)).mul_right u)
  rw [terms,show 8*(t+2)=16+8*t by omega,pow_add,Nat.mul_assoc,
    Nat.mul_mod (3^16) (3^(8*t)*u)] at reduced
  change (3*((3^(8*t)*u)%11))%11=10 at reduced
  omega

private theorem deep_pair {P} (hp : Invariant P) (s10 : Scale P 10) (t u : ℕ)
    (hu : 0<u) (phase : (2^(14*(t+2))*u)%891=472) : Pair P (19+8*(t+2)) u := by
  have paid := paid_period hp s10 (3^(8*t)*u) (by positivity) (deep_phase t u phase)
  change P ((70+3^(19+8*(t+2))*u)/11) ↔ P ((70+3^(19+8*(t+2)+10)*u)/11)
  rw [show 19+8*(t+2)=35+8*t by omega,show 35+8*t+10=45+8*t by omega,
      pow_add 3 35 (8*t),pow_add 3 45 (8*t),Nat.mul_assoc,Nat.mul_assoc]
  exact paid

private theorem paid_multiple {P} (h z : ℕ)
    (inverse : ∀ i : Fin 11, (2^h*i.val)%11=640%11 → i.val=z)
    (pay : ∀ r : ℕ, 0<r → r%11=z → Pair P 27 (2^h*r))
    (u : ℕ) (hu : 0<u) (phase : u%891=640) (div : 2^h ∣ u) : Pair P 27 u := by
  obtain ⟨r,rfl⟩ := div
  have hr : 0<r := by
    by_contra! bad
    rw [show r=0 by omega,Nat.mul_zero] at hu
    omega
  apply pay r hr
  apply inverse ⟨r%11,Nat.mod_lt _ (by decide)⟩
  have reduced := congrArg (fun n : ℕ => n%11) phase
  change (2^h*r)%891%11=640%11 at reduced
  rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 891)] at reduced
  change (2^h*(r%11))%11=640%11
  have same : (2^h*(r%11))%11=(2^h*r)%11 := by
    simpa only [Nat.zero_add] using mod_coeff 0 (2^h) r
  exact same.trans reduced

private theorem two_depths {P} (hp : Invariant P) (s10 : Scale P 10) (h : ℕ)
    (sub : 2^h ∣ 2^14)
    (paid : ∀ u : ℕ, 0<u → u%891=640 → 2^h ∣ u → Pair P 27 u) :
    Original P ↔ ((∀ u : ℕ, 0<u → ¬2^14 ∣ u → u%891=472 → Pair P 19 u) ∧
      (∀ u : ℕ, 0<u → ¬2^h ∣ u → u%891=640 → Pair P 27 u)) := by
  refine (TriplingOriginalOffsetImage.original_offset_iff_normalized_image hp).trans ?_
  constructor
  · intro image
    constructor
    · intro u hu last phase
      apply (image_pair 0 u).mp
      exact image 0 u hu last (by simpa using phase)
    · intro u hu last phase
      apply (image_pair 1 u).mp
      exact image 1 u hu (fun div => last (dvd_trans sub div)) ((phase_one u).mpr phase)
  · rintro ⟨zero,one⟩ p u hu last phase
    apply (image_pair p u).mpr
    cases p with
    | zero => exact zero u hu last (by simpa using phase)
    | succ p =>
      cases p with
      | zero =>
        have ph := (phase_one u).mp phase
        by_cases div : 2^h ∣ u
        · exact paid u hu ph div
        · exact one u hu div ph
      | succ t => exact deep_pair hp s10 t u hu phase

/-- S10 leaves exactly the indicated depth-zero and depth-one comparisons. -/
theorem original_offset_iff_two_depths
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (s10 : ∀ x : ℕ,
      0 < x → Odd x → ¬ 3 ∣ x → (P (3^10 * x) ↔ P x)) :
    (∀ n : ℕ,
      P ((70 + 3^18 * (1416 + 2673*n)) / 11) ↔
      P ((70 + 3^28 * (1416 + 2673*n)) / 11)) ↔
    ((∀ u : ℕ,
        0 < u →
        ¬ (2^14 ∣ u) →
        u % 891 = 472 →
        (P ((70 + 3^19 * u) / 11) ↔
         P ((70 + 3^29 * u) / 11))) ∧
     (∀ u : ℕ,
        0 < u →
        ¬ (2^13 ∣ u) →
        u % 891 = 640 →
        (P ((70 + 3^27 * u) / 11) ↔
         P ((70 + 3^37 * u) / 11)))) :=
  two_depths hp s10 13 (by decide) (paid_multiple 13 3 (by decide) (pay13 hp s10))

/-- S12 licenses the two 29-centred shifts, reducing the depth-one cutoff. -/
theorem original_offset_iff_two_depths_s12
    {P : ℕ → Prop}
    (hp : ∀ n : ℕ, 0 < n → (P n ↔ P (shortcutStep n)))
    (s10 : ∀ x : ℕ,
      0 < x → Odd x → ¬ 3 ∣ x → (P (3^10 * x) ↔ P x))
    (s12 : ∀ x : ℕ,
      0 < x → Odd x → ¬ 3 ∣ x → (P (3^12 * x) ↔ P x)) :
    (∀ n : ℕ,
      P ((70 + 3^18 * (1416 + 2673*n)) / 11) ↔
      P ((70 + 3^28 * (1416 + 2673*n)) / 11)) ↔
    ((∀ u : ℕ,
        0 < u →
        ¬ (2^14 ∣ u) →
        u % 891 = 472 →
        (P ((70 + 3^19 * u) / 11) ↔
         P ((70 + 3^29 * u) / 11))) ∧
     (∀ u : ℕ,
        0 < u →
        ¬ (2^9 ∣ u) →
        u % 891 = 640 →
        (P ((70 + 3^27 * u) / 11) ↔
         P ((70 + 3^37 * u) / 11)))) :=
  two_depths hp s10 9 (by decide) (paid_multiple 9 4 (by decide) (pay9 hp s10 s12))

#print axioms paid_period
#print axioms original_offset_iff_two_depths
#print axioms original_offset_iff_two_depths_s12

end CollatzConjecture.TriplingOriginalOffsetPaidPeriod
