import Collatz.Community.Ledger.MixedPhaseSixJoint

namespace CollatzConjecture.MixedPhaseSixLateContacts
open Function Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open MixedThreeHelperRank (R)
open MixedPhaseSixContacts (exponent)
open MixedPhaseSixWide (source donor)
open MixedPhaseSixJoint (Contact terminalTestAt)
open PhaseSixDirectReplay (mersenneTest terminalTest)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

structure Cell where
  seed : ℕ
  width : ℕ
  remainder : ℕ
  w : ℕ
  z : ℕ

def period : ℕ := 11534336

def cell (i : Fin 11) : Cell := ![
  ⟨9789, 22, 6, 116795, 7772337⟩,
  ⟨40732, 22, 6, 38131, 4467065⟩,
  ⟨45596, 22, 4, 118003, 2903137⟩,
  ⟨66076, 22, 6, 19699, 5665145⟩,
  ⟨149600, 22, 5, 51347, 3119931⟩,
  ⟨155420, 22, 4, 38131, 6046817⟩,
  ⟨225376, 22, 8, 67731, 876081⟩,
  ⟨296988, 22, 6, 113907, 3998073⟩,
  ⟨341565, 22, 1, 18491, 7527411⟩,
  ⟨349624, 22, 5, 45139, 5349371⟩,
  ⟨34844, 23, 9, 113907, 3601899⟩
] i

def parameter (i : Fin 11) (t : ℕ) := (cell i).seed + period*t

def CofactorPhase (u : ℕ) := u%75497472=1

private def valid (c : Cell) : Prop :=
  c.seed<period ∧ (exponent c.seed-9)%11=c.remainder ∧ 1≤c.width ∧ c.width≤23 ∧
  Nat.powMod 3 (exponent c.seed-9) (2^17)=c.w ∧
  Nat.powMod 3 (7*((exponent c.seed-9)/11)+3) (2^23)=c.z ∧
  mersenneTest 17 c.w ∧ terminalTestAt c.remainder c.width (c.z%2^c.width) ∧
  ¬terminalTest c.remainder (c.z%2^17) ∧ ¬terminalTestAt c.remainder 21 (c.z%2^21) ∧
  ∀ j : Fin 17, c.seed%MixedPhaseSixContacts.stride≠(MixedPhaseSixContacts.cell j).seed

private theorem checked (i : Fin 11) : valid (cell i) := by
  fin_cases i <;> unfold valid mersenneTest terminalTest terminalTestAt <;> decide +kernel

private theorem unit_mod {u d : ℕ} (unit : CofactorPhase u) (div : d∣75497472) (pos : 1<d) :
    u%d=1 := by
  have cong : u ≡ 1 [MOD 75497472] := unit
  have eq : u%d=1%d := cong.of_dvd div
  simpa only [Nat.mod_eq_of_lt pos] using eq

private theorem reduce_unit {n u k : ℕ} (unit : CofactorPhase u) (pos : 1≤k) (lim : k≤23) :
    ((3:ℕ)^n*u)%2^k=3^n%2^k := by
  have mul : 2^k∣(75497472:ℕ) := (Nat.pow_dvd_pow 2 lim).trans (by decide)
  have h := unit_mod unit mul (Nat.one_lt_two_pow (by omega))
  rw [Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod]

private theorem power_shift {n p m : ℕ} (periodic : (3:ℕ)^p ≡ 1 [MOD m]) (t : ℕ) :
    (3:ℕ)^(n+p*t) % m = 3^n % m := by
  change (3:ℕ)^(n+p*t) ≡ 3^n [MOD m]
  rw [pow_add,pow_mul]
  simpa only [one_pow,Nat.mul_one] using (Nat.ModEq.refl (3^n)).mul (periodic.pow t)

private theorem powCert {e m r : ℕ} (eq : Nat.powMod 3 e m=r) : (3:ℕ)^e%m=r := by
  rw [←Nat.powMod_def,eq]

theorem residues (i : Fin 11) (t u : ℕ) (unit : CofactorPhase u) :
    let s := parameter i t
    let a := exponent s
    let g := (a-9)/11
    let c := cell i
    (a-9)%11=c.remainder ∧ ((3:ℕ)^(a-9)*u)%2^17=c.w ∧
      ((3:ℕ)^(7*g+3)*u)%2^23=c.z := by
  let c := cell i
  let a := exponent (parameter i t)
  let a0 := exponent c.seed
  let g := (a-9)/11
  let g0 := (a0-9)/11
  have e : a=a0+622854144*t := by dsimp [a,a0,c,parameter,period,exponent]; ring
  have first : a0≥9 := by dsimp [a0,exponent]; omega
  have gShift : g=g0+56623104*t := by dsimp [g,g0]; rw [e];omega
  have periodW : (3:ℕ)^622854144 ≡ 1 [MOD 2^17] :=
    powCert (by decide +kernel : Nat.powMod 3 622854144 (2^17)=1)
  have periodZ : (3:ℕ)^396361728 ≡ 1 [MOD 2^23] :=
    powCert (by decide +kernel : Nat.powMod 3 396361728 (2^23)=1)
  obtain ⟨_,rem,_,_,w,z,_,_,_,_,_⟩ := checked i
  change (a-9)%11=c.remainder ∧ ((3:ℕ)^(a-9)*u)%2^17=c.w ∧
      ((3:ℕ)^(7*g+3)*u)%2^23=c.z
  change (a0-9)%11=c.remainder at rem
  refine ⟨by rw [e];omega,?_,?_⟩
  · rw [reduce_unit unit (by decide) (by decide),show a-9=(a0-9)+622854144*t by omega,
      power_shift (n:=a0-9) (p:=622854144) (m:=2^17) periodW t]
    exact powCert w
  · rw [reduce_unit unit (by decide) (by decide),show 7*g+3=(7*g0+3)+396361728*t by omega,
      power_shift (n:=7*g0+3) (p:=396361728) (m:=2^23) periodZ t]
    exact powCert z

theorem contact (i : Fin 11) (t u : ℕ) (unit : CofactorPhase u) : Contact 17 (cell i).width (parameter i t) u := by
  obtain ⟨r,w,z⟩ := residues i t u unit
  obtain ⟨_,_,lo,hi,_,_,mer,ter,_,_,_⟩ := checked i
  have odd := unit_mod unit (by decide : 2∣75497472) (by decide)
  change ((3:ℕ)^(exponent (parameter i t)-9)*u)%131072=(cell i).w at w
  dsimp [Contact]
  rw [r,w,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hi),z]
  exact ⟨odd,mer,ter⟩

theorem misses_joint (i : Fin 11) (t u : ℕ) (unit : CofactorPhase u) :
    ¬MixedPhaseSixDirect.Direct (parameter i t) u ∧ ¬Contact 21 21 (parameter i t) u := by
  obtain ⟨r,_,z⟩ := residues i t u unit
  obtain ⟨_,_,_,_,_,_,_,_,old,joint,_⟩ := checked i
  constructor
  · intro yes
    have hit := yes.2.2
    rw [r,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 17≤23)),z] at hit
    exact old hit
  · intro yes
    have hit := yes.2.2
    rw [r,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide : 21≤23)),z] at hit
    exact joint hit

theorem distinct_targets {i j : Fin 11} {t v : ℕ}
    (eq : parameter i t=parameter j v) : i=j := by
  have range (i : Fin 11) := (checked i).1
  have fixed (i : Fin 11) (t : ℕ) : parameter i t%period=(cell i).seed := by
    unfold parameter
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (range i)]
  have same := congrArg (fun n : ℕ => n%period) eq
  rw [fixed,fixed] at same
  have inj : Function.Injective (fun i : Fin 11 => (cell i).seed) := by
    decide +kernel
  exact inj same

theorem no_wide_phase (i : Fin 11) (t : ℕ) (j : Fin 17) (v : ℕ) :
    parameter i t≠MixedPhaseSixContacts.sourceParameter j v := by
  intro same
  have old := (checked i).2.2.2.2.2.2.2.2.2.2 j
  have base : (MixedPhaseSixContacts.cell j).seed<MixedPhaseSixContacts.stride := by
    fin_cases j <;> decide +kernel
  have h := congrArg (fun n : ℕ => n%MixedPhaseSixContacts.stride) same
  change (_+11534336*t)%180224=(_+180224*v)%180224 at h
  change (MixedPhaseSixContacts.cell j).seed<180224 at base
  change (cell i).seed%180224≠(MixedPhaseSixContacts.cell j).seed at old
  omega

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (i : Fin 11) (t u : ℕ)
    (unit : CofactorPhase u) (below : TriplingAgreementBelowWith W P (source (exponent (parameter i t)) u)) :
    Q P (source (exponent (parameter i t)) u) := by
  have mod9 := unit_mod unit (by decide : 9∣75497472) (by decide)
  have pos : 0<u := by omega
  obtain ⟨p,r,cheap⟩ := MixedPhaseSixWide.donor_receipt (parameter i t) u pos mod9
  obtain ⟨_,_,lo,hi,_,_,_,_,_,_,_⟩ := checked i
  exact MixedPhaseSixJoint.of_donor inv (by decide) lo hi (parameter i t) u pos
    (contact i t u unit) (below _ p r cheap)

theorem discounted {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (i : Fin 11) (t u : ℕ)
    (unit : CofactorPhase u) (below : TriplingAgreementBelowWith R P (source (exponent (parameter i t)) u)) :
    Q P (source (exponent (parameter i t)) u) := by
  have mod9 := unit_mod unit (by decide : 9∣75497472) (by decide)
  obtain ⟨_,_,lo,hi,_,_,_,_,_,_,_⟩ := checked i
  exact MixedPhaseSixJoint.family inv (by decide) lo hi (parameter i t) u (by omega) mod9
    (contact i t u unit) below

#print axioms contact
#print axioms misses_joint
#print axioms distinct_targets
#print axioms no_wide_phase
#print axioms original
#print axioms discounted
end CollatzConjecture.MixedPhaseSixLateContacts

namespace CollatzConjecture.MixedPhaseSixLateCriterion
open Function Finset TriplingNineStackedThree
open MixedThreeHelperRank (R Discount Bundle)
open MixedPhaseSixContacts (exponent)
open MixedPhaseSixWide (source)
open MixedPhaseSixLateContacts (parameter CofactorPhase)
open ExactGateIndependentCriterion (frontier Obligation)
open ExactEvenGateCriterion (accepts)
open private shape from Collatz.Community.Ledger.MixedPhaseSixWide
open private covered_payment from Collatz.Community.Ledger.MixedPhaseSixJoint
open private Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxHeartbeats 2100000

def Late (B : ℕ) : Prop := ∃ i : Fin 11, ∃ t u : ℕ, CofactorPhase u ∧ source (exponent (parameter i t)) u=B

def Covered (B : ℕ) : Prop := MixedPhaseSixJoint.Covered B ∨ Late B

private theorem reduce_unit {u d : ℕ} (unit : CofactorPhase u) (div : d∣75497472) (pos : 1<d) :
    u%d=1 := by
  have cong : u ≡ 1 [MOD 75497472] := unit
  have eq : u%d=1%d := cong.of_dvd div
  simpa only [Nat.mod_eq_of_lt pos] using eq

private theorem identify {s t u v : ℕ} (pu : 0<u) (pv : 0<v)
    (ou : u%2=1) (ov : v%2=1) (equal : source (exponent s) u=source (exponent t) v) :
    s=t ∧ u=v := by
  let a:=exponent s
  let b:=exponent t
  have ua := shape (a:=a) (by unfold a exponent;omega) pu
  have vb := shape (a:=b) (by unfold b exponent;omega) pv
  have eq : (2:ℕ)^a*u=2^b*v := by rw [←ua,←vb];exact congrArg (·+12) equal
  have ex : a=b := by
    by_contra different
    rcases lt_or_gt_of_ne different with small|small
    · have shift : (2:ℕ)^b=2^a*(2*2^(b-a-1)) := by
        calc
          _ = 2^(a+(1+(b-a-1))) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
          _ = _ := by rw [pow_add,pow_add]; rfl
      have even := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a)
        (show 2^a*u=2^a*(2*(2^(b-a-1)*v)) by rw [eq,shift];ring)
      omega
    · have shift : (2:ℕ)^a=2^b*(2*2^(a-b-1)) := by
        calc
          _ = 2^(b+(1+(a-b-1))) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
          _ = _ := by rw [pow_add,pow_add]; rfl
      have even := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b)
        (show 2^b*v=2^b*(2*(2^(a-b-1)*u)) by rw [←eq,shift];ring)
      omega
  have same : (2:ℕ)^b*u=2^b*v := by simpa only [ex] using eq
  have other := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) same
  change exponent s=exponent t at ex
  unfold exponent at ex
  exact ⟨by omega,other⟩

theorem outside_joint (i : Fin 11) (t u : ℕ) (unit : CofactorPhase u) :
    ¬MixedPhaseSixJoint.Covered (source (exponent (parameter i t)) u) := by
  have odd := reduce_unit unit (by decide : 2∣75497472) (by decide)
  have pu : 0<u := by omega
  obtain ⟨noDirect,noContact⟩ := MixedPhaseSixLateContacts.misses_joint i t u unit
  rintro ((wide | ⟨s,v,pv,_,test,eq⟩) | ⟨s,v,pv,_,test,eq⟩)
  · obtain ⟨j,w,v,pv,hv,eq⟩ := wide
    have parity : v%2=1 := by
      change v%1179648=1 at hv
      have sub := Nat.mod_mod_of_dvd v (by decide : (2:ℕ)∣1179648)
      rw [hv] at sub
      exact sub.symm
    exact MixedPhaseSixLateContacts.no_wide_phase i t j w (identify pu pv odd parity eq.symm).1
  · obtain ⟨rfl,rfl⟩ := identify pu pv odd test.1 eq.symm
    exact noDirect test
  · obtain ⟨rfl,rfl⟩ := identify pu pv odd test.1 eq.symm
    exact noContact test

theorem previously_open (i : Fin 11) (t u : ℕ) (unit : CofactorPhase u)
    (lo : 2^(4*((exponent (parameter i t)-9)/11)-2)<u)
    (hi : u<2^(4*((exponent (parameter i t)-9)/11)-1)) :
    let B := source (exponent (parameter i t)) u
    Late B ∧ ¬MixedPhaseSixJoint.Covered B ∧
    (∀ k, B=244+288*k → ¬2^19∣56+72*k) ∧ ¬Bundle B ∧ accepts B=false ∧
    ¬HeightThreeTernaryTrade.Bought B ∧ (frontier B).Nonempty := by
  have mod9 := reduce_unit unit (by decide : 9∣75497472) (by decide)
  have odd := reduce_unit unit (by decide : 2∣75497472) (by decide)
  exact ⟨⟨i,t,u,unit,rfl⟩,outside_joint i t u unit,
    MixedPhaseSixDirect.range_open _ u mod9 odd lo hi⟩

def cofactor (i : Fin 11) (t : ℕ) : ℕ := 1+9*2^(4*((exponent (parameter i t)-9)/11)-5)

theorem witnesses (i : Fin 11) (t : ℕ) :
    let B := source (exponent (parameter i t)) (cofactor i t)
    Late B ∧ ¬MixedPhaseSixJoint.Covered B ∧
    (∀ k, B=244+288*k → ¬2^19∣56+72*k) ∧ ¬Bundle B ∧ accepts B=false ∧
    ¬HeightThreeTernaryTrade.Bought B ∧ (frontier B).Nonempty := by
  let h := 4*((exponent (parameter i t)-9)/11)-2
  let y := (2:ℕ)^(h-3)
  have big : 26≤h := by dsimp [h,exponent];omega
  have eq : cofactor i t=1+9*y := by
    have arith : 4*((exponent (parameter i t)-9)/11)-5=h-3 := by dsimp [h]; omega
    unfold cofactor y
    rw [arith]
  have low : (2:ℕ)^h=8*y := by
    calc
      _ = 2^(3+(h-3)) := congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)
      _ = _ := by rw [pow_add]; rfl
  have up : (2:ℕ)^(4*((exponent (parameter i t)-9)/11)-1)=16*y := by
    rw [show 4*((exponent (parameter i t)-9)/11)-1=h+1 by dsimp [h];omega,
      pow_succ,low]
    ring
  have yn : 0<y := Nat.two_pow_pos _
  have div : 75497472 ∣ 9*y := by
    change 9*2^23 ∣ 9*2^(h-3)
    exact Nat.mul_dvd_mul_left 9 (Nat.pow_dvd_pow 2 (by omega))
  have u : CofactorPhase (cofactor i t) := by
    unfold CofactorPhase
    rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
  refine previously_open i t _ u ?_ ?_
  · change (2:ℕ)^h<cofactor i t
    omega
  · omega

theorem cofinal (i : Fin 11) (X : ℕ) : ∃ B, X<B ∧ Late B ∧
    ¬MixedPhaseSixJoint.Covered B ∧ (frontier B).Nonempty := by
  let t := X+12
  let a := exponent (parameter i t)
  let u := cofactor i t
  have big : X+12≤a := by dsimp [a,exponent,parameter,MixedPhaseSixLateContacts.period,t]; omega
  have power : a<(2:ℕ)^a := Nat.lt_two_pow_self
  have pos : 0<u := by dsimp [u,cofactor]; omega
  have up : (2:ℕ)^a≤2^a*u := Nat.le_mul_of_pos_right _ pos
  have addr : source a u+12=2^a*u := shape (by omega) pos
  obtain ⟨fresh,old,_,_,_,_,nonempty⟩ := witnesses i t
  exact ⟨source a u,by omega,fresh,old,nonempty⟩

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    ¬Covered (244+288*k) → TriplingAgreementBelowWith R P (244+288*k) →
    Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem strengthens {P : ℕ→Prop} (old : MixedPhaseSixJoint.Remaining P) : Remaining P :=
  ⟨fun k high no ternary bundle missing => old.1 k high no ternary bundle
      (fun existed => missing (Or.inl existed)),old.2.1,old.2.2⟩

private theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {B : ℕ}
    (yes : Covered B) (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
  rcases yes with former|⟨i,t,u,unit,eq⟩
  · exact covered_payment inv former below
  rw [←eq] at below ⊢
  exact MixedPhaseSixLateContacts.discounted inv i t u unit below

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · exact fun all => strengthens ((MixedPhaseSixJoint.criterion inv).mp all)
  intro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B → Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact ExactGateTypedCriterion.paid inv bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact IndependentParentFrontier.bottom ExactGateIndependentCriterion.refines inv bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  refine ⟨?_,fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩
  intro k high _ tb mix below
  by_cases covered : Covered (244+288*k)
  · exact pay inv covered below
  exact discharge (Or.inl (by omega)) (fun no => p224 k high no tb mix covered) below

#print axioms outside_joint
#print axioms previously_open
#print axioms witnesses
#print axioms cofinal
#print axioms criterion
end CollatzConjecture.MixedPhaseSixLateCriterion
