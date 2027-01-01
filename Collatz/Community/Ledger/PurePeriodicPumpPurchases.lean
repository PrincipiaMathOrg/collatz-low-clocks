import Collatz.Community.Ledger.PurePeriodicPumpCatalogue
import Collatz.Community.Ledger.PureCrossedArbitraryShrink

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1000

namespace CollatzConjecture.PurePumpPhaseGeneral
open PureTernaryGradePhase
open private noCollision from Collatz.Community.Ledger.PureCrossedArbitraryShrink

/-- Clearing the rational center denominator leaves the old fraction
unchanged modulo the retained ternary depth, up to the dyadic multiplier. -/
theorem offsetExists (m s k b u w A G n : ℕ)
    (den : w=3^s*k) (index : s ≤ m) (grow : A≤G) (extra : k∣G-A) :
    ∃ F, w*F=w*A^n*b+u*3^m*(G^n-A^n) ∧
      Nat.ModEq (3^(m-s)) F (A^n*b) := by
  have congruent : Nat.ModEq k A G := (Nat.modEq_iff_dvd' grow).2 extra
  have powered : Nat.ModEq k (A^n) (G^n) := congruent.pow n
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left grow n)).1 powered
  refine ⟨A^n*b+u*3^(m-s)*q, ?_, ?_⟩
  · have power : 3^s*3^(m-s)=3^m := by rw [← pow_add,Nat.add_sub_of_le index]
    calc
      _ = w*A^n*b+u*(3^s*3^(m-s))*(k*q) := by rw [den]; ring
      _ = _ := by rw [power,← hq]
  · change (A^n*b+u*3^(m-s)*q)%3^(m-s) = (A^n*b)%3^(m-s)
    rw [show u*3^(m-s)*q=3^(m-s)*(u*q) by ring, Nat.add_mul_mod_self_left]

private theorem reduceGrade (a j t : ℕ) :
    Nat.ModEq (9*3^j) ((2:ℕ)^(a+66*t)) (2^(a+66*(t%3^j))) := by
  have slope := (stride j).pow (t/3^j)
  have h := slope.mul_left ((2:ℕ)^(a+66*(t%3^j)))
  rw [one_pow,Nat.mul_one,← pow_mul,← pow_add] at h
  have e : a+66*(t%3^j)+66*3^j*(t/3^j) = a+66*t := by
    rw [show a+66*(t%3^j)+66*3^j*(t/3^j) = a+66*(t%3^j+3^j*(t/3^j)) by ring,
      Nat.mod_add_div]
  rwa [e] at h

/-- Equality in the exponent phase recovers equality of the grade residue. -/
theorem preserves (a j t s : ℕ)
    (same : Nat.ModEq (9*3^j) ((2:ℕ)^(a+66*t)) (2^(a+66*s))) :
    t%3^j=s%3^j := by
  have reduced := (reduceGrade a j t).symm.trans (same.trans (reduceGrade a j s))
  have tb := Nat.mod_lt t (by positivity : 0<(3:ℕ)^j)
  have sb := Nat.mod_lt s (by positivity : 0<(3:ℕ)^j)
  by_contra hne
  rcases lt_or_gt_of_ne hne with less | greater
  · exact noCollision a j _ _ less (by omega) reduced
  · exact noCollision a j _ _ greater (by omega) reduced.symm

private theorem leTwoPow (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega

private theorem liftDiv (i j : ℕ) (h : i≤j) : (3:ℕ)^i ∣ 3^j :=
  ⟨3^(j-i), by rw [←pow_add,Nat.add_sub_of_le h]⟩

/-- Lift an exponent phase while retaining the specified coarse grade and
helper residue. The defining coefficient equation is exact. -/
theorem phaseWitnessCoarse (a n bits m F first r coarse : ℕ)
    (mLarge : coarse+2 ≤ m) (rBound : r<243)
    (shift : Nat.ModEq (9*3^coarse) F ((2:ℕ)^(a+bits+66*first))) :
    ∃ start period : ℕ, 0<period ∧ ∀ v : ℕ, ∃ C : ℕ,
      let t := start + period*v
      t%3^coarse=first%3^coarse ∧ C%243=r ∧
      3^(m+n)*C+F=(2:ℕ)^(a+bits+66*t) := by
  let den : ℕ := 3^(m+n)
  let target : ℕ := F+den*r
  let power : ℕ := 3^(m+n+3)
  have modulus : 9*power=3^(m+n+5) := by
    unfold power
    rw [pow_add (3:ℕ) (m+n+3) 2]
    norm_num <;> ring
  have coarseMod : 9*3^coarse=3^(coarse+2) := by rw [pow_add]; ring
  have den0 : Nat.ModEq (9*3^coarse) den 0 := by
    rw [coarseMod]
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.zero_le den)).2
    simpa [den] using liftDiv (coarse+2) (m+n) (by omega)
  have targetPhase : Nat.ModEq (9*3^coarse) target ((2:ℕ)^(a+bits+66*first)) := by
    simpa only [target,Nat.zero_mul,Nat.add_zero] using shift.add (den0.mul_right r)
  have compatible : target%9=2^(a+bits)%9 := by
    have power9 : Nat.ModEq 9 ((2:ℕ)^66) 1 := by decide +kernel
    have first9 := (power9.pow first).mul_left ((2:ℕ)^(a+bits))
    have left := targetPhase.of_dvd (show 9∣9*3^coarse from ⟨_,rfl⟩)
    exact left.trans (by simpa only [one_pow,Nat.mul_one,←pow_mul,←pow_add] using first9)
  obtain ⟨t0,_,phase⟩ := existsProgression (a+bits) (m+n+3) target compatible
  refine ⟨t0+power*target,power,by dsimp [power]; positivity,?_⟩
  intro v
  let t := t0+power*(target+v)
  have equiv : t0+power*target+power*v=t := by dsimp [t]; ring
  rw [equiv]
  have h := phase (target+v)
  change Nat.ModEq (9*power) ((2:ℕ)^(a+bits+66*t)) target at h
  have modulusDiv : 9*3^coarse∣9*power := by
    rw [coarseMod,modulus]
    exact liftDiv (coarse+2) (m+n+5) (by omega)
  have coarsePhase := (h.of_dvd modulusDiv).trans targetPhase
  have residue : t%3^coarse=first%3^coarse := preserves (a+bits) coarse t first coarsePhase
  have lower : target≤a+bits+66*t := by
    have pp : 0<power := by dsimp [power]; positivity
    have hpow : target+v≤power*(target+v) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right (target+v) (show 1≤power by omega)
    dsimp only [t]
    omega
  have height := lower.trans (leTwoPow (a+bits+66*t))
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' height).1 h.symm
  let C := r+243*q
  refine ⟨C,residue,by dsimp [C]; omega,?_⟩
  have hs := Nat.sub_add_cancel height
  rw [hq] at hs
  have per : 9*power=243*den := by
    dsimp [power,den]
    rw [show m+n+3=3+(m+n) by omega,pow_add]
    norm_num <;> ring
  calc
    _ = (9*power)*q+target := by rw [per]; dsimp [C,target,den]; ring
    _ = _ := hs

/-- Version retaining a grade modulo 243 from an unpumped seed. -/
theorem phaseWitnessAt (a n bits m b F first r : ℕ) (mLarge : 7 ≤ m) (rBound : r<243)
    (seed : Nat.ModEq 2187 ((2:ℕ)^(a+66*first)) b)
    (shift : Nat.ModEq 2187 F ((2:ℕ)^bits*b)) :
    ∃ start period : ℕ, 0<period ∧ ∀ v : ℕ, ∃ C : ℕ,
      let t := start + period*v
      t%243=first%243 ∧ C%243=r ∧
      3^(m+n)*C+F=(2:ℕ)^(a+bits+66*t) := by
  have gain := seed.symm.mul_left ((2:ℕ)^bits)
  rw [←pow_add,show bits+(a+66*first)=a+bits+66*first by omega] at gain
  exact phaseWitnessCoarse a n bits m F first r 5 mLarge rBound (shift.trans gain)

theorem phaseWitness (a n bits m b F first : ℕ) (mLarge : 7 ≤ m)
    (seed : Nat.ModEq 2187 ((2:ℕ)^(a+66*first)) b)
    (shift : Nat.ModEq 2187 F ((2:ℕ)^bits*b)) :
    ∃ start period : ℕ, 0<period ∧ ∀ v : ℕ, ∃ C : ℕ,
      let t := start + period*v
      t%243=first%243 ∧ C%243=1 ∧
      3^(m+n)*C+F=(2:ℕ)^(a+bits+66*t) :=
  phaseWitnessAt a n bits m b F first 1 mLarge (by decide) seed shift

#print axioms offsetExists
#print axioms preserves
#print axioms phaseWitnessCoarse
#print axioms phaseWitnessAt
#print axioms phaseWitness
end CollatzConjecture.PurePumpPhaseGeneral

namespace CollatzConjecture.PurePumpBalance

private theorem leTwoPow (n : ℕ) : n ≤ (2:ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos n
    omega

/-- Compare the physical helper numerator with the unpumped numerator on
the common odd denominator. -/
theorem balance (A G r w D b u C F X : ℕ)
    (grow : A≤G)
    (input : G^r*D*C+F=A^r*X)
    (offset : w*F=w*A^r*b+u*D*(G^r-A^r)) :
    G^r*(w*D*C+u*D)+A^r*(w*b)=A^r*(w*X+u*D) := by
  have powOrder := Nat.pow_le_pow_left grow r
  have split : u*D*(G^r-A^r)+u*D*A^r=u*D*G^r := by
    rw [← Nat.mul_add,Nat.sub_add_cancel powOrder]
  calc
    _ = w*(G^r*D*C) + w*A^r*b + (u*D*(G^r-A^r)+u*D*A^r) := by
      rw [split]
      ring
    _ = w*(G^r*D*C+F)+A^r*(u*D) := by rw [Nat.mul_add,offset]; ring
    _ = _ := by rw [input]; ring

/-- Recover the exact dyadic displacement in the original phase and in the
phase after repeating the pump. -/
theorem displacements (h o r p Q X b : ℕ)
    (anchored : Nat.ModEq (2^p) b X)
    (balance : (3^o)^r*Q+(2^h)^r*b=(2^h)^r*X) :
    ∃ z, Q=2^p*(2^h)^r*z ∧ 2^p*(3^o)^r*z+b=X := by
  have pos : 0<(2^h)^r := by positivity
  have le : b≤X := by
    by_contra! no
    have lt := Nat.mul_lt_mul_of_pos_left no pos
    omega
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).1 anchored
  have diff : X=2^p*k+b := by
    have h := Nat.sub_add_cancel le
    rw [hk] at h
    exact h.symm
  have common : (3^o)^r*Q=(2^p*(2^h)^r)*k := by
    have total := balance
    rw [diff,Nat.mul_add] at total
    have shift : (2^h)^r*(2^p*k)=(2^p*(2^h)^r)*k := by ring
    rw [shift] at total
    exact Nat.add_right_cancel total
  have cp : Nat.Coprime (2^p*(2^h)^r) ((3^o)^r) := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have dividend : 2^p*(2^h)^r∣(3^o)^r*Q := ⟨k,common⟩
  obtain ⟨z,hz⟩ := cp.dvd_of_dvd_mul_left dividend
  refine ⟨z,by simpa only [Nat.mul_assoc] using hz,?_⟩
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = (3^o)^r*((2^p*(2^h)^r)*z)+(2^h)^r*b := by ring
    _ = _ := by rw [← hz]; exact balance

/-- Taking (16M) repetitions gives at least the requested factor (M)
whenever the checked gain grows by at least (17/16). -/
theorem enoughRepetitions (A G M : ℕ) (growth : 17*A≤16*G) :
    M*A^(16*M)≤G^(16*M) := by
  have first : (17*A)^16≤(16*G)^16 := Nat.pow_le_pow_left growth 16
  have numeric : 2*16^16≤(17:ℕ)^16 := by decide +kernel
  have twice : 2*A^16≤G^16 := by
    by_contra! bad
    have p : 0<(16:ℕ)^16 := by positivity
    have lt := Nat.mul_lt_mul_of_pos_left bad p
    have scaled := Nat.mul_le_mul_right (A^16) numeric
    rw [mul_pow,mul_pow] at first
    have mid : (16:ℕ)^16*(2*A^16)≤16^16*G^16 := by
      calc
        _ = (2*16^16)*A^16 := by ring
        _ ≤ _ := scaled
        _ ≤ _ := first
    exact (Nat.not_lt_of_ge mid) lt
  have pow := Nat.pow_le_pow_left twice M
  rw [mul_pow,← pow_mul,← pow_mul] at pow
  exact (Nat.mul_le_mul_right _ (leTwoPow M)).trans pow

#print axioms balance
#print axioms displacements
#print axioms enoughRepetitions
end CollatzConjecture.PurePumpBalance

namespace CollatzConjecture.PurePeriodicPumpPhysical
open Function PurePeriodicPumpCatalogue ScaledSignedPeriodicPump

def donorArg (e : Entry) (upper : Bool) (C : ℕ) : ℕ :=
  if mult e upper = 9 then 9*C-1 else C

def referenceArg (upper : Bool) (B : ℕ) : ℕ := if upper then 9*B-1 else B

private theorem castDonor (e : Entry) (upper : Bool) {C : ℕ} (positive : 0<C) :
    den e*(donorArg e upper C : ℤ) = donorInput e upper (den e*C) := by
  have oneOr : mult e upper=1 ∨ mult e upper=9 := by
    unfold mult
    split <;> simp
  rcases oneOr with one | nine
  · simp [donorArg,donorInput,one]
  · simp [donorArg,donorInput,nine,Nat.cast_sub (by omega : 1≤9*C)] <;> ring

private theorem castReference (e : Entry) (upper : Bool) {a : ℕ} (large : 812≤a) :
    den e*(referenceArg upper (2^a-12) : ℤ) =
      referenceInput e upper + (if upper then 9 else 1)*den e*2^a := by
  have h : 16≤(2:ℕ)^a :=
    Nat.pow_le_pow_right (show (2:ℕ)>0 by decide) (show 4≤a by omega)
  cases upper
  · simp [referenceArg,referenceInput,Nat.cast_sub (by omega : 12≤(2:ℕ)^a)] <;> ring
  · simp [referenceArg,referenceInput,Nat.cast_sub (by omega : 1≤9*((2:ℕ)^a-12)),
      Nat.cast_sub (by omega : 12≤(2:ℕ)^a)] <;> ring

/-- The two natural displacement equations fed by the ternary grade stage
realize either contact from its small signed record. -/
theorem contactArm (e : Entry) (upper : Bool) (a n C z : ℕ)
    (ok : ArmValid e upper) (odd : e.w%2=1) (large : 812≤a) (positive : 0<C)
    (input : e.w*3^e.m*C+e.u*3^e.m =
      2^(max 10 (max e.lower.preClock e.upper.preClock))*(2^e.clock)^n*z)
    (unpumped : 2^(max 10 (max e.lower.preClock e.upper.preClock))*(3^e.odd)^n*z+e.w*e.b =
      e.w*2^(a+e.d)+e.u*3^e.m) :
    shortcutStep^[(arm e upper).donorClock+e.clock*n] (donorArg e upper C) =
      shortcutStep^[(arm e upper).referenceClock] (referenceArg upper (2^a-12)) := by
  let p := (arm e upper).preClock
  let l := (arm e upper).donorClock
  let k := (arm e upper).referenceClock
  let K := max 10 (max e.lower.preClock e.upper.preClock)
  let x := donorInput e upper (-(e.u:ℤ)*3^e.m)
  let seed := donorInput e upper (-(e.w:ℤ)*e.b)
  let ref := referenceInput e upper
  let mu := mult e upper
  let gamma : ℤ := if upper then 9 else 1
  unfold ArmValid at ok
  obtain ⟨clockDiff,preBound,refBound,cycle,gain,base,slopeEq⟩ := ok
  change l=k+e.d at clockDiff
  change p≤l at preBound
  change k≤812 at refBound
  change (step (den e))^[e.clock] ((step (den e))^[p] x) =
    (step (den e))^[p] x at cycle
  change slope (den e) e.clock ((step (den e))^[p] x)=3^e.odd at gain
  change (step (den e))^[l] seed=(step (den e))^[k] ref at base
  change slope (den e) l seed*mu*e.w=slope (den e) k ref*gamma*den e at slopeEq
  have pBound : p≤K := by cases upper <;> simp [p,K,arm] <;> omega
  have kBound : k≤a := refBound.trans large
  have hp : (2:ℤ)^p*2^(K-p)=2^K := by rw [←pow_add,Nat.add_sub_of_le pBound]
  have ha : (2:ℤ)^k*2^(a-k)=2^a := by rw [←pow_add,Nat.add_sub_of_le kBound]
  have hl : (2:ℤ)^l*2^(a-k)=2^(a+e.d) := by
    rw [←pow_add,show l+(a-k)=a+e.d by omega]
  let zArm : ℤ := mu*2^(K-p)*z
  let vDonor : ℤ := mu*e.w*2^(a-k)
  let vRef : ℤ := gamma*den e*2^(a-k)
  have inInt : den e*(C:ℤ)+(e.u:ℤ)*3^e.m=(2:ℤ)^K*(2^e.clock)^n*z := by
    dsimp [den,K]
    exact_mod_cast input
  have unInt : (2:ℤ)^K*(3^e.odd)^n*z+(e.w:ℤ)*e.b =
      (e.w:ℤ)*2^(a+e.d)+(e.u:ℤ)*3^e.m := by
    dsimp [K]
    exact_mod_cast unpumped
  have inputEq : den e*(donorArg e upper C:ℤ) = x+2^p*(2^e.clock)^n*zArm := by
    rw [castDonor e upper positive]
    have displaced : (2:ℤ)^p*(2^e.clock)^n*zArm =
        mu*(den e*C+(e.u:ℤ)*3^e.m) := by
      calc
        _ = mu*((2^p*2^(K-p))*(2^e.clock)^n*z) := by dsimp [zArm]; ring
        _ = _ := by rw [hp,←inInt]
    rw [displaced]
    dsimp [x,mu,donorInput]
    ring
  have unpumpEq :
      x+2^p*(slope (den e) e.clock ((step (den e))^[p] x))^n*zArm =
        seed+2^l*vDonor := by
    rw [gain]
    have lhs : (2:ℤ)^p*(3^e.odd)^n*zArm =
        mu*((e.w:ℤ)*2^(a+e.d)+(e.u:ℤ)*3^e.m-(e.w:ℤ)*e.b) := by
      calc
        _ = mu*((2^p*2^(K-p))*(3^e.odd)^n*z) := by dsimp [zArm]; ring
        _ = _ := by rw [hp,show (2:ℤ)^K*(3^e.odd)^n*z =
          (e.w:ℤ)*2^(a+e.d)+(e.u:ℤ)*3^e.m-(e.w:ℤ)*e.b by linarith [unInt]]
    have rhs : (2:ℤ)^l*vDonor = mu*e.w*2^(a+e.d) := by
      calc
        _ = mu*e.w*(2^l*2^(a-k)) := by dsimp [vDonor]; ring
        _ = _ := by rw [hl]
    rw [lhs,rhs]
    dsimp [x,seed,mu,donorInput]
    ring
  have refEq : den e*(referenceArg upper (2^a-12):ℤ) = ref+2^k*vRef := by
    rw [castReference e upper large]
    calc
      _ = ref+gamma*den e*(2^k*2^(a-k)) := by rw [ha]
      _ = _ := by dsimp [vRef]; ring
  have slopeShift : slope (den e) l seed*vDonor=slope (den e) k ref*vRef := by
    calc
      _ = (slope (den e) l seed*mu*e.w)*2^(a-k) := by dsimp [vDonor]; ring
      _ = (slope (den e) k ref*gamma*den e)*2^(a-k) := by rw [slopeEq]
      _ = _ := by dsimp [vRef]; ring
  let d0 := (e.w*3^e.m)/2
  have threeOdd (k : ℕ) : (3:ℕ)^k%2=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ,Nat.mul_mod,ih]
  have denOdd : (e.w*3^e.m)%2=1 := by
    rw [Nat.mul_mod,odd,threeOdd]
  have denEq : den e=2*(d0:ℤ)+1 := by
    have eq : e.w*3^e.m=2*d0+1 := by dsimp [d0]; omega
    unfold den
    exact_mod_cast eq
  let suffix := l-p
  have clockEq : suffix+p=l := by dsimp [suffix]; omega
  have clk : suffix+e.clock*n+p=l+e.clock*n := by omega
  have uEq :
      x+2^p*(slope (2*(d0:ℤ)+1) e.clock ((step (2*(d0:ℤ)+1))^[p] x))^n*zArm =
        seed+2^(suffix+p)*vDonor := by rw [←denEq,clockEq]; exact unpumpEq
  have base' : (step (2*(d0:ℤ)+1))^[suffix+p] seed =
      (step (2*(d0:ℤ)+1))^[k] ref := by rw [←denEq,clockEq]; exact base
  have gain' : slope (2*(d0:ℤ)+1) (suffix+p) seed*vDonor =
      slope (2*(d0:ℤ)+1) k ref*vRef := by rw [←denEq,clockEq]; exact slopeShift
  rw [← clk]
  apply seedContact d0 p e.clock suffix k n _ _ x zArm seed ref vDonor vRef
  · rw [←denEq]; exact cycle
  · rw [←denEq]; exact inputEq
  · exact uEq
  · rw [←denEq]; exact refEq
  · exact base'
  · exact gain'

#print axioms contactArm
end CollatzConjecture.PurePeriodicPumpPhysical

namespace CollatzConjecture.PurePeriodicPumpPurchases
open Function PurePeriodicPumpCatalogue PurePeriodicPumpPhysical
open PurePumpPhaseGeneral PurePumpBalance TriplingNineStackedThree
open PureEvenRow303Price Zero81RankPurchases
open private labels_contact from Collatz.Community.Ledger.PureBelowQuarterOuterTrits

private theorem cancels {d f x y : ℕ} (hf : Nat.Coprime d f)
    (h : Nat.ModEq d (f*x) (f*y)) : Nat.ModEq d x y := by
  have forward (x y : ℕ) (le : x≤y) (hh : Nat.ModEq d (f*x) (f*y)) :
      Nat.ModEq d x y := by
    have div := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left f le)).1 hh
    rw [←Nat.mul_sub_left_distrib] at div
    exact (Nat.modEq_iff_dvd' le).2 (hf.dvd_of_dvd_mul_left div)
  rcases le_total x y with le | le
  · exact forward x y le h
  · exact (forward y x le h.symm).symm

private theorem donorPhase (e : Entry) (C z n : ℕ) (odd : e.w%2=1)
    (safeBase : (e.w*e.safe+e.u)%1024=0) (phase : C%243=e.safe%243)
    (input : e.w*3^e.m*C+e.u*3^e.m =
      2^(max 10 (max e.lower.preClock e.upper.preClock))*(2^e.clock)^n*z) :
    Nat.ModEq 248832 C e.safe := by
  let K := max 10 (max e.lower.preClock e.upper.preClock)
  have hK : 10≤K := le_max_left _ _
  have divisor : 1024∣(2:ℕ)^K :=
    ⟨2^(K-10),by change 2^K=2^10*2^(K-10); rw [←pow_add,Nat.add_sub_of_le hK]⟩
  have prod : Nat.ModEq 1024 (3^e.m*(e.w*C+e.u)) (3^e.m*0) := by
    rw [mul_zero,show (3:ℕ)^e.m*(e.w*C+e.u) = e.w*3^e.m*C+e.u*3^e.m by ring,input]
    exact ((Nat.modEq_iff_dvd' (Nat.zero_le _)).2 (by
      simp only [Nat.sub_zero]
      exact (divisor.mul_right _).mul_right _)).symm
  have removed := cancels (((by decide : Nat.Coprime 1024 3).pow_right _)) prod
  have same : Nat.ModEq 1024 (e.w*C+e.u) (e.w*e.safe+e.u) :=
    removed.trans (show Nat.ModEq 1024 (e.w*e.safe+e.u) 0 from safeBase).symm
  have mul : Nat.ModEq 1024 (e.w*C) (e.w*e.safe) := Nat.ModEq.add_right_cancel' e.u same
  have cop : Nat.Coprime 2 e.w := by
    rw [Nat.prime_two.coprime_iff_not_dvd]
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have phase2 := cancels (show Nat.Coprime 1024 e.w from cop.pow_left 10) mul
  have phase3 : Nat.ModEq 243 C e.safe := phase
  exact Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 1024 243) |>.mp ⟨phase2,phase3⟩

private theorem parentRow (t : ℕ) : (2^(812+66*t)-12)%576=244 := by
  have row := MixedBundleHeight.row t 0
  unfold MixedBundleHeight.parent MixedBundleTrajectory.B MixedBundleTrajectory.a
    MixedBundleHeight.grade at row
  rw [show 11*(73+6*t)+9=812+66*t by omega] at row
  simpa using row

private theorem pay (e : Entry) (t C : ℕ)
    (positive : 0<C) (smaller : C<2^(812+66*t)-12)
    (grade : Nat.ModEq 248832 C e.safe)
    (sr : e.safe%144=91) (s64 : (3*e.safe-1)%64≠0) (sf : e.safe/144%8≠5)
    (s82944 : e.safe%82944≠11035)
    (safeLimit : e.safe<248832)
    (sm : e.safe ∉ [1819,11035,57115,66331,93979,158491,167707,176923,241435])
    (lower : ∃ i j, shortcutStep^[i] (donorArg e false C) =
      shortcutStep^[j] (referenceArg false (2^(812+66*t)-12)))
    (upper : ∃ i j, shortcutStep^[i] (donorArg e true C) =
      shortcutStep^[j] (referenceArg true (2^(812+66*t)-12)))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    let B := 2^(812+66*t)-12
    (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
    (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let B := 2^(812+66*t)-12
  have exactPhase : C%248832=e.safe := by
    change C%248832=e.safe%248832 at grade
    rw [grade,Nat.mod_eq_of_lt safeLimit]
  have row : C%144=91 := by
    have redPhase := grade.of_dvd (by decide : 144∣248832)
    change C%144=e.safe%144 at redPhase
    exact redPhase.trans sr
  have exactSplit := Nat.mod_add_div C 248832
  rw [exactPhase] at exactSplit
  have not64 : ¬64∣3*C-1 := by
    rintro ⟨a,ha⟩
    apply s64
    omega
  have fee : C/144%8≠5 := by omega
  have safe : Safe C := by
    constructor
    · intro h
      have redPhase := grade.of_dvd (by decide : 82944∣248832)
      change C%82944=e.safe%82944 at redPhase
      exact s82944 (redPhase.symm.trans h)
    · change C%248832 ∉ [1819,11035,57115,66331,93979,158491,167707,176923,241435]
      simpa only [exactPhase] using sm
  have unit := (donorRowOf C row not64 fee).2
  have pfees := bothFeesOf C row not64 fee safe
  have bphase : B%576=244 := parentRow t
  have form : B=244+576*(B/576) := by omega
  have pOriginal : EvenCoverActualParent.W B=81000*B := by
    rw [form]; exact HeightThreeNormalForm.price _
  have pSuccessor : ThreeHeightSixRank.W B=4617*B := by
    rw [form]; exact SuccessorExactEvenGate.callerPrice _
  obtain ⟨i,j,hl⟩ := lower
  obtain ⟨k,l,hu⟩ := upper
  have transport (paid : P C ↔ P (9*C-1)) : P B ↔ P (9*B-1) := by
    cases orientation : e.crossed
    · have left : shortcutStep^[i] C=shortcutStep^[j] B := by
        simpa [donorArg,mult,referenceArg,orientation,B] using hl
      have right : shortcutStep^[k] (9*C-1)=shortcutStep^[l] (9*B-1) := by
        simpa [donorArg,mult,referenceArg,orientation,B] using hu
      exact (labels_contact inv left).trans (paid.trans (labels_contact inv right).symm)
    · have left : shortcutStep^[i] (9*C-1)=shortcutStep^[j] B := by
        simpa [donorArg,mult,referenceArg,orientation,B] using hl
      have right : shortcutStep^[k] C=shortcutStep^[l] (9*B-1) := by
        simpa [donorArg,mult,referenceArg,orientation,B] using hu
      exact (labels_contact inv left).trans (paid.symm.trans (labels_contact inv right).symm)
  constructor
  · intro below
    apply transport
    apply below _ positive unit
    rw [pfees.1,pOriginal]
    exact Nat.mul_lt_mul_of_pos_left smaller (by decide)
  · intro below
    apply transport
    apply below _ positive unit
    rw [pfees.2,pSuccessor]
    omega

/-- A valid entry with the specified coarse phase gives an infinite
progression with a helper smaller by any prescribed factor. -/
theorem progressionCoarse (e : Entry) (valid : Valid e) (coarse : ℕ)
    (coarseDepth : e.s+coarse+2≤e.m)
    (coarseSeed : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+e.d+66*e.first)) e.b)
    (M : ℕ) (positive : 0<M) :
    ∃ first period, 0<period ∧ ∀ v, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%3^coarse=e.first%3^coarse ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  unfold Valid at valid
  obtain ⟨_,_,_,_,odd,den,_,_,_,_,_,growth,extra,small,_,anchor,safeBase,
    safeLimit,phase144,phase64,phaseFee,phase82944,phaseSafe,hl,hu⟩ := valid
  let A : ℕ := 2^e.clock
  let G : ℕ := 3^e.odd
  let n := 16*M
  let K := max 10 (max e.lower.preClock e.upper.preClock)
  have grow : A≤G := by omega
  obtain ⟨F,offset,retain⟩ :=
    offsetExists e.m e.s e.cofactor e.b e.u e.w A G n den (by omega) grow extra
  have div : 9*3^coarse∣(3:ℕ)^(e.m-e.s) := by
    refine ⟨3^(e.m-e.s-(coarse+2)), ?_⟩
    rw [show 9*3^coarse=(3:ℕ)^(coarse+2) by rw [pow_add]; ring,
      ←pow_add, Nat.add_sub_of_le (by omega)]
  have shifted : Nat.ModEq (9*3^coarse) F ((2:ℕ)^(e.clock*n)*e.b) := by
    rw [pow_mul]
    exact retain.of_dvd div
  have coarsePower := coarseSeed.symm.mul_left ((2:ℕ)^(e.clock*n))
  rw [←pow_add,show e.clock*n+(812+e.d+66*e.first)=812+e.d+e.clock*n+66*e.first by omega]
    at coarsePower
  obtain ⟨t0,period,periodPos,cert⟩ :=
    phaseWitnessCoarse (812+e.d) (e.odd*n) (e.clock*n) e.m F e.first
      (e.safe%243) coarse (by omega) (Nat.mod_lt _ (by decide)) (shifted.trans coarsePower)
  refine ⟨t0,period,periodPos,?_⟩
  intro v
  let t := t0+period*v
  let a := 812+66*t
  let B := (2:ℕ)^a-12
  obtain ⟨C,grade,phase,coeff⟩ := cert v
  have safe9 : e.safe%9=1 := by omega
  have cp : 0<C := by omega
  have large : 812≤a := by dsimp [a]; omega
  have big : 24≤(2:ℕ)^a := by
    have := Nat.pow_le_pow_right (show (2:ℕ)>0 by decide) (show 5≤a by omega)
    norm_num at this
    omega
  have hcoeff : G^n*3^e.m*C+F=A^n*2^(a+e.d) := by
    change 3^(e.m+e.odd*n)*C+F=2^(812+e.d+e.clock*n+66*t) at coeff
    have ternary : (3:ℕ)^(e.m+e.odd*n)=G^n*3^e.m := by
      rw [pow_add, pow_mul (3:ℕ) e.odd n, mul_comm]
    have dyadic : (2:ℕ)^(812+e.d+e.clock*n+66*t)=A^n*2^(a+e.d) := by
      rw [show 812+e.d+e.clock*n+66*t=e.clock*n+(a+e.d) by dsimp [a]; omega,
        pow_add, pow_mul (2:ℕ) e.clock n]
    rwa [ternary, dyadic] at coeff
  have balanceEq := balance A G n e.w (3^e.m) e.b e.u C F (2^(a+e.d)) grow hcoeff offset
  have kl := hl.2.1
  have ku := hu.2.1
  have kLimit : K≤a+e.d := by
    have ll := hl.1
    have lu := hu.1
    have rl := hl.2.2.1
    have ru := hu.2.2.1
    simp only [arm,Bool.false_eq_true,↓reduceIte] at kl ku ll lu rl ru
    dsimp [K]; omega
  have anchored : Nat.ModEq (2^K) (e.w*e.b) (e.w*2^(a+e.d)+e.u*3^e.m) := by
    have powDiv : 2^K∣(2:ℕ)^(a+e.d) :=
      ⟨2^(a+e.d-K),by rw [←pow_add,Nat.add_sub_of_le kLimit]⟩
    have nul : Nat.ModEq (2^K) (e.w*2^(a+e.d)) 0 :=
      ((Nat.modEq_iff_dvd' (Nat.zero_le _)).2 (by
        simp only [Nat.sub_zero]
        exact powDiv.mul_left _)).symm
    exact (show Nat.ModEq (2^K) (e.w*e.b) (e.u*3^e.m) from anchor).trans
      (by simpa only [Nat.zero_add] using (nul.add (Nat.ModEq.refl (e.u*3^e.m))).symm)
  obtain ⟨z,input,unpumped⟩ :=
    displacements e.clock e.odd n K _ _ _ anchored balanceEq
  have r := enoughRepetitions A G M growth
  have power : 2^a≤2*B := by dsimp [B]; omega
  have coefficient : 2*2^e.d<3^e.m := by
    have temp := Nat.two_pow_pos e.d
    omega
  have slope : M*(A^n*2^e.d)≤G^n*2^e.d := by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ r
  have strict : (G^n*3^e.m)*(M*C)<(G^n*3^e.m)*B := by
    calc
      _ = M*(G^n*3^e.m*C) := by ring
      _ ≤ M*(A^n*2^(a+e.d)) := Nat.mul_le_mul_left _ (by omega)
      _ = (M*(A^n*2^e.d))*2^a := by rw [pow_add]; ring
      _ ≤ (G^n*2^e.d)*2^a := Nat.mul_le_mul_right _ slope
      _ ≤ (G^n*2^e.d)*(2*B) := Nat.mul_le_mul_left _ power
      _ = G^n*(2*2^e.d)*B := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left coefficient (by dsimp [G]; positivity)) (by dsimp [B]; omega)
  have size : M*C<B := by
    by_contra! fails
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ fails)) strict
  have smaller : C<B := (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right C (show 1≤M by omega) : C≤M*C).trans_lt size
  have contactsLower := contactArm e false a n C z hl odd large cp input unpumped
  have contactsUpper := contactArm e true a n C z hu odd large cp input unpumped
  exact ⟨C,grade,cp,size,fun inv =>
    pay e t C cp smaller (donorPhase e C z n odd safeBase phase input)
      phase144 phase64 phaseFee phase82944 safeLimit phaseSafe ⟨_,_,contactsLower⟩
      ⟨_,_,contactsUpper⟩ inv⟩

theorem progression (e : Entry) (valid : Valid e) (M : ℕ) (positive : 0<M) :
    ∃ first period, 0<period ∧ ∀ v, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%243=e.first%243 ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  have conditions := valid
  obtain ⟨_,_,_,_,_,_,_,_,depth,_,_,_,_,_,seed,_⟩ := conditions
  have phase : Nat.ModEq (9*3^5) ((2:ℕ)^(812+e.d+66*e.first)) e.b := by
    change (2:ℕ)^(812+e.d+66*e.first)%2187=e.b%2187
    rwa [←Nat.powMod_def]
  exact progressionCoarse e valid 5 depth phase M positive

theorem everyGrade (j : Fin 243) (M : ℕ) (positive : 0<M) :
    ∃ first period, 0<period ∧ ∀ v, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%243=j.val ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  obtain ⟨e,grade,valid⟩ := everyResidue j
  simpa only [grade] using progression e valid M positive

#print axioms progressionCoarse
#print axioms progression
#print axioms everyGrade
end CollatzConjecture.PurePeriodicPumpPurchases
