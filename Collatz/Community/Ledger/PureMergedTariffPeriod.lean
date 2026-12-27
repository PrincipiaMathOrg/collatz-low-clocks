import Collatz.Community.Ledger.PureSingleOddPumpRows

namespace CollatzConjecture.PureMergedTariffPeriod
open Function PurePeriodicPumpCatalogue PurePeriodicPumpPhysical
open PurePumpPhaseGeneral PurePumpBalance PureTernaryGradePhase
open TriplingNineStackedThree PureEvenRow303Price Zero81RankPurchases
open private cancels pay from Collatz.Community.Ledger.PurePeriodicPumpPurchases

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem leTwoPow (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have := Nat.two_pow_pos k
    omega

private theorem liftDiv (i j : ℕ) (h : i≤j) : (3:ℕ)^i ∣ 3^j :=
  ⟨3^(j-i), by rw [←pow_add,Nat.add_sub_of_le h]⟩

theorem phaseWitnessExact (a n bits m F first r coarse : ℕ)
    (mLarge : coarse+2 ≤ m) (rBound : r<9)
    (targetBound : F+3^(m+n)*r ≤ 66*3^(m+n))
    (shift : Nat.ModEq (9*3^coarse) F ((2:ℕ)^(a+bits+66*first))) :
    ∃ start : ℕ, 3^(m+n) ≤ start ∧ start<2*3^(m+n) ∧ ∀ v : ℕ, ∃ C : ℕ,
      let t := start + 3^(m+n)*v
      t%3^coarse=first%3^coarse ∧ C%9=r ∧
      3^(m+n)*C+F=(2:ℕ)^(a+bits+66*t) := by
  let den : ℕ := 3^(m+n)
  let target : ℕ := F+den*r
  let power : ℕ := 3^(m+n)
  have modulus : 9*power=3^(m+n+2) := by
    unfold power
    rw [pow_add (3:ℕ) (m+n) 2]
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
  obtain ⟨t0,t0Bound,phase⟩ := existsProgression (a+bits) (m+n) target compatible
  change t0<power at t0Bound
  refine ⟨t0+power, by change power≤t0+power; omega,
    by change t0+power<2*power; omega, ?_⟩
  intro v
  let t := t0+power*(1+v)
  have equiv : t0+power+power*v=t := by dsimp [t]; ring
  change ∃ C : ℕ, (t0+power+power*v)%3^coarse=first%3^coarse ∧
    C%9=r ∧ den*C+F=(2:ℕ)^(a+bits+66*(t0+power+power*v))
  rw [equiv]
  have h := phase (1+v)
  change Nat.ModEq (9*power) ((2:ℕ)^(a+bits+66*t)) target at h
  have modulusDiv : 9*3^coarse∣9*power := by
    rw [coarseMod,modulus]
    exact liftDiv (coarse+2) (m+n+2) (by omega)
  have coarsePhase := (h.of_dvd modulusDiv).trans targetPhase
  have residue : t%3^coarse=first%3^coarse := preserves (a+bits) coarse t first coarsePhase
  have lower : target≤a+bits+66*t := by
    have hpow : power≤power*(1+v) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left power (show 1≤1+v by omega)
    change target≤66*power at targetBound
    dsimp only [t]
    omega
  have height := lower.trans (leTwoPow (a+bits+66*t))
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' height).1 h.symm
  let C := r+9*q
  refine ⟨C,residue,by dsimp [C]; omega,?_⟩
  have hs := Nat.sub_add_cancel height
  rw [hq] at hs
  have per : 9*power=9*den := rfl
  calc
    _ = (9*power)*q+target := by rw [per]; dsimp [C,target,den]; ring
    _ = _ := hs

private theorem donorDyadic (e : Entry) (C z n : ℕ) (odd : e.w%2=1)
    (safeBase : (e.w*e.safe+e.u)%1024=0)
    (input : e.w*3^e.m*C+e.u*3^e.m =
      2^(max 10 (max e.lower.preClock e.upper.preClock))*(2^e.clock)^n*z) :
    Nat.ModEq 1024 C e.safe := by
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
  exact cancels (show Nat.Coprime 1024 e.w from cop.pow_left 10) mul

private def Allowed (x : ℕ) : Prop :=
  x=27 ∨ x=91 ∨ x=667 ∨ x=907

private def SafePhase (x : ℕ) : Prop :=
  x%144=91 ∧ (3*x-1)%64≠0 ∧ x/144%8≠5 ∧ x%82944≠11035 ∧
    x ∉ ([1819,11035,57115,66331,93979,158491,167707,176923,241435] : List ℕ)

instance (x : ℕ) : Decidable (SafePhase x) := by unfold SafePhase; infer_instance

private theorem phaseTable : ∀ i : Fin 243,
    ((27+1024*i.val)%9=1 → SafePhase (27+1024*i.val)) ∧
    ((91+1024*i.val)%9=1 → SafePhase (91+1024*i.val)) ∧
    ((667+1024*i.val)%9=1 → SafePhase (667+1024*i.val)) ∧
    ((907+1024*i.val)%9=1 → SafePhase (907+1024*i.val)) := by
  decide +kernel

private theorem mergedSafe (C : ℕ) (phase : C%9=1) (allowed : Allowed (C%1024)) :
    SafePhase (C%248832) := by
  let x := C%248832
  change SafePhase x
  have bound : x < 248832 := Nat.mod_lt _ (by decide)
  have ternary : x%9=1 := by
    change C%248832%9=1
    rw [Nat.mod_mod_of_dvd _ (by decide : 9∣248832)]
    exact phase
  have binary : x%1024=C%1024 := by
    change C%248832%1024=C%1024
    rw [Nat.mod_mod_of_dvd _ (by decide : 1024∣248832)]
  let i : Fin 243 := ⟨x/1024, by omega⟩
  have split := Nat.mod_add_div x 1024
  rw [binary] at split
  change C%1024+1024*i.val=x at split
  rcases allowed with h|h|h|h
  · rw [h] at split
    rw [←split] at ternary
    rw [←split]
    exact (phaseTable i).1 ternary
  · rw [h] at split
    rw [←split] at ternary
    rw [←split]
    exact (phaseTable i).2.1 ternary
  · rw [h] at split
    rw [←split] at ternary
    rw [←split]
    exact (phaseTable i).2.2.1 ternary
  · rw [h] at split
    rw [←split] at ternary
    rw [←split]
    exact (phaseTable i).2.2.2 ternary

theorem progressionExact (e : Entry) (valid : Valid e) (coarse : ℕ)
    (coarseDepth : e.s+coarse+2≤e.m)
    (coarseSeed : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+e.d+66*e.first)) e.b)
    (M n : ℕ) (positive : 0<M)
    (budget : M*(2:ℕ)^(e.clock*n) ≤ 4*3^(e.odd*n))
    (bBound : e.b≤9*3^e.m) (uBound : e.u≤9*e.w)
    (safeResidue : Allowed (e.safe%1024)) :
    ∃ first : ℕ, 3^(e.m+e.odd*n)≤first ∧ first<2*3^(e.m+e.odd*n) ∧
      ∀ v : ℕ, ∃ C : ℕ,
      let t := first+3^(e.m+e.odd*n)*v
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
  have wg : 0<e.w := by omega
  have gp : A^n≤G^n := Nat.pow_le_pow_left grow n
  let D : ℕ := 3^e.m
  have fmul : e.w*F ≤ e.w*(9*(G^n*D)) := by
    rw [offset]
    change e.w*A^n*e.b+e.u*D*(G^n-A^n) ≤ e.w*(9*(G^n*D))
    calc
      _ ≤ e.w*A^n*(9*D)+(9*e.w)*D*(G^n-A^n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ bBound)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ uBound))
      _ = e.w*(9*D)*((G^n-A^n)+A^n) := by ring
      _ = _ := by rw [Nat.sub_add_cancel gp]; ring
  have fBound : F≤9*(G^n*D) := by
    by_contra! bad
    exact (Nat.not_lt_of_ge fmul) (Nat.mul_lt_mul_of_pos_left bad wg)
  have dEq : (3:ℕ)^(e.m+e.odd*n)=G^n*D := by
    rw [pow_add, pow_mul (3:ℕ) e.odd n, mul_comm]
  have targetBound : F+3^(e.m+e.odd*n)*1 ≤ 66*3^(e.m+e.odd*n) := by
    rw [dEq,mul_one]
    omega
  obtain ⟨t0,firstLower,firstUpper,cert⟩ :=
    phaseWitnessExact (812+e.d) (e.odd*n) (e.clock*n) e.m F e.first
      1 coarse (by omega) (by decide) targetBound (shifted.trans coarsePower)
  let period : ℕ := 3^(e.m+e.odd*n)
  refine ⟨t0,firstLower,firstUpper,?_⟩
  intro v
  let t := t0+period*v
  let a := 812+66*t
  let B := (2:ℕ)^a-12
  obtain ⟨C,grade,phase,coeff⟩ := cert v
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
  have r : M*A^n ≤ 4*G^n := by
    simpa only [A, G, ← pow_mul] using budget
  let E := G^n*3^e.m
  have posE : 0<E := by dsimp [E,G]; positivity
  have periodEq : period=E := dEq
  have tLower : period≤t := by
    change period≤t0 at firstLower
    dsimp only [t]
    omega
  have margin : 12*E < (2:ℕ)^a := by
    apply lt_of_lt_of_le ?_ (leTwoPow a)
    dsimp only [a]
    omega
  have slope : M*(A^n*2^e.d)<E := by
    calc
      _ = (M*A^n)*2^e.d := by ring
      _ ≤ (4*G^n)*2^e.d := Nat.mul_le_mul_right _ r
      _ = G^n*(4*2^e.d) := by ring
      _ < E := Nat.mul_lt_mul_of_pos_left small (by dsimp [G]; positivity)
  have sizeBound : M*(A^n*2^e.d)≤E-1 := by omega
  have expSplit : (2:ℕ)^a=B+12 := by dsimp [B]; omega
  have eSplit : E-1+1=E := by omega
  have shrink : (E-1)*2^a < E*B := by
    have h := Nat.add_lt_add_left margin ((E-1)*2^a)
    have lhs : (E-1)*2^a+2^a=E*2^a := by
      calc
        _ = (E-1+1)*2^a := by ring
        _ = _ := by rw [eSplit]
    have rhs : E*2^a=E*B+E*12 := by rw [expSplit,Nat.mul_add]
    rw [lhs, rhs] at h
    omega
  have strict : E*(M*C)<E*B := by
    calc
      _ = M*(G^n*3^e.m*C) := by dsimp [E]; ring
      _ ≤ M*(A^n*2^(a+e.d)) := Nat.mul_le_mul_left _ (by omega)
      _ = (M*(A^n*2^e.d))*2^a := by rw [pow_add]; ring
      _ ≤ (E-1)*2^a := Nat.mul_le_mul_right _ sizeBound
      _ < _ := shrink
  have size : M*C<B := by
    by_contra! fails
    exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ fails)) strict
  have smaller : C<B := (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right C (show 1≤M by omega) : C≤M*C).trans_lt size
  have contactsLower := contactArm e false a n C z hl odd large cp input unpumped
  have contactsUpper := contactArm e true a n C z hu odd large cp input unpumped
  have binary : C%1024=e.safe%1024 := donorDyadic e C z n odd safeBase input
  have allowed : Allowed (C%1024) := binary.symm ▸ safeResidue
  obtain ⟨sr,s64,sf,s82944,sm⟩ := mergedSafe C phase allowed
  let e' : Entry := { e with safe := C%248832 }
  have full : Nat.ModEq 248832 C e'.safe := by
    change C%248832 = C%248832%248832
    rw [Nat.mod_mod]
  exact ⟨C,grade,cp,size,fun inv =>
    pay e' t C cp smaller full sr s64 sf s82944 (Nat.mod_lt _ (by decide)) sm
      ⟨_,_,contactsLower⟩ ⟨_,_,contactsUpper⟩ inv⟩

private theorem seedBounds : ∀ r : Fin 729,
    (PureSingleOddPumpRows.row r).b≤9*3^(PureSingleOddPumpRows.row r).m ∧
    (PureSingleOddPumpRows.row r).u≤9*(PureSingleOddPumpRows.row r).w := by
  decide +kernel

private theorem dyadicBank : ∀ r : Fin 729,
    Allowed ((PureSingleOddPumpRows.row r).safe%1024) := by
  unfold Allowed
  decide +kernel

theorem allGrades (r : Fin 729) (M n : ℕ) (hm : 0<M)
    (budget : M*(2:ℕ)^n ≤ 4*(3:ℕ)^n) :
    ∃ first period : ℕ, 0<period ∧ period≤3^(28+n) ∧ period ≤ first ∧ first<2*period ∧ ∀ v : ℕ, ∃ C : ℕ,
      let t := first+period*v
      let B := 2^(812+66*t)-12
      t%729=r.val ∧ 0<C ∧ M*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let e := PureSingleOddPumpRows.row r
  obtain ⟨valid, depth, seed⟩ := PureSingleOddPumpRows.verified r
  obtain ⟨grade, oneClock, oneOdd, exponentBound⟩ := PureSingleOddPumpRows.shape r
  obtain ⟨bBound,uBound⟩ := seedBounds r
  have congruence : Nat.ModEq (9*3^6) ((2:ℕ)^(812+e.d+66*e.first)) e.b := by
    change (2:ℕ)^(812+e.d+66*e.first)%6561=e.b%6561
    rwa [←Nat.powMod_def]
  have clockEq : e.clock = 1 := oneClock
  have oddEq : e.odd = 1 := oneOdd
  have budget' : M*(2:ℕ)^(e.clock*n) ≤ 4*3^(e.odd*n) := by
    rw [clockEq, oddEq, one_mul]
    exact budget
  obtain ⟨first,firstLower,firstUpper,witnesses⟩ :=
    progressionExact e valid 6 depth congruence M n hm budget' bBound uBound (dyadicBank r)
  let period := (3:ℕ)^(e.m+e.odd*n)
  refine ⟨first, period, by dsimp [period]; positivity, ?_, firstLower, firstUpper, ?_⟩
  · change (3:ℕ)^(e.m+e.odd*n) ≤ 3^(28+n)
    apply Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
    rw [oddEq, one_mul]
    change e.m ≤ 28 at exponentBound
    omega
  · intro v
    obtain ⟨C, grade_eq, rest⟩ := witnesses v
    change (first+period*v)%729=e.first%729 at grade_eq
    exact ⟨C, grade_eq.trans (by rw [grade, Nat.mod_eq_of_lt r.isLt]), rest⟩

#print axioms phaseWitnessExact
#print axioms progressionExact
#print axioms allGrades
end CollatzConjecture.PureMergedTariffPeriod
