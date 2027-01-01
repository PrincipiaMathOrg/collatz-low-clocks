import Collatz.Community.Ledger.PureMergedTariffPeriod

namespace CollatzConjecture.PureCanonicalPumpStart
open Function PurePeriodicPumpCatalogue PurePeriodicPumpPhysical
open PurePumpPhaseGeneral PurePumpBalance PureTernaryGradePhase
open TriplingNineStackedThree PureEvenRow303Price Zero81RankPurchases
open private pay from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private Allowed mergedSafe donorDyadic liftDiv from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxHeartbeats 7000000
set_option maxRecDepth 20000

theorem phaseWitnessCanonical (a n bits m F first r coarse : ℕ)
    (mLarge : coarse+2 ≤ m) (rBound : r<9)
    (targetBound : F+3^(m+n)*r ≤ 9*3^(m+n) ∨ F+3^(m+n)*r ≤ (2:ℕ)^(a+bits))
    (shift : Nat.ModEq (9*3^coarse) F ((2:ℕ)^(a+bits+66*first))) :
    ∃ start : ℕ, start<3^(m+n) ∧ ∀ v : ℕ, ∃ C : ℕ,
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
  refine ⟨t0,t0Bound,?_⟩
  intro v
  let t := t0+power*v
  have h := phase v
  change Nat.ModEq (9*power) ((2:ℕ)^(a+bits+66*t)) target at h
  have modulusDiv : 9*3^coarse∣9*power := by
    rw [coarseMod,modulus]
    exact liftDiv (coarse+2) (m+n+2) (by omega)
  have coarsePhase := (h.of_dvd modulusDiv).trans targetPhase
  have residue : t%3^coarse=first%3^coarse := preserves (a+bits) coarse t first coarsePhase
  have height : target ≤ (2:ℕ)^(a+bits+66*t) := by
    rcases targetBound with residueBound | initialBound
    · change target ≤ 9*power at residueBound
      by_contra! below
      have rem := Nat.mod_eq_of_lt (below.trans_le residueBound)
      have congruence := h
      change (2:ℕ)^(a+bits+66*t) % (9*power) = target % (9*power) at congruence
      rw [rem] at congruence
      rcases lt_or_eq_of_le residueBound with small | equal
      · rw [Nat.mod_eq_of_lt small] at congruence
        exact (Nat.ne_of_lt below) congruence
      · rw [equal,Nat.mod_self] at congruence
        exact (Nat.ne_of_gt (by positivity)) congruence
    · exact initialBound.trans (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' height).1 h.symm
  let C := r+9*q
  refine ⟨C,residue,by dsimp [C]; omega,?_⟩
  have hs := Nat.sub_add_cancel height
  rw [hq] at hs
  have per : 9*power=9*den := rfl
  calc
    _ = (9*power)*q+target := by rw [per]; dsimp [C,target,den]; ring
    _ = _ := hs

theorem progressionCanonical (e : Entry) (valid : Valid e) (coarse : ℕ)
    (coarseDepth : e.s+coarse+2≤e.m)
    (coarseSeed : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+e.d+66*e.first)) e.b)
    (M n : ℕ) (positive : 0<M)
    (budget : M*(2:ℕ)^(e.clock*n) ≤ 4*3^(e.odd*n))
    (bBound : e.b≤9*3^e.m) (uBound : e.u≤6*e.w)
    (mBound : e.m≤510) (oneStep : e.clock=1) (oneOdd : e.odd=1)
    (safeResidue : Allowed (e.safe%1024)) :
    ∃ first : ℕ, first<3^(e.m+e.odd*n) ∧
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
  have dEq : (3:ℕ)^(e.m+e.odd*n)=G^n*D := by
    rw [pow_add, pow_mul (3:ℕ) e.odd n, mul_comm]
  have baseMargin : 12*D < (2:ℕ)^812 := by
    have db := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) mBound
    exact (Nat.mul_le_mul_left 12 db).trans_lt (by decide +kernel)
  have targetBound :
      F+3^(e.m+e.odd*n)*1≤9*3^(e.m+e.odd*n) ∨
      F+3^(e.m+e.odd*n)*1≤(2:ℕ)^(812+e.d+e.clock*n) := by
    rw [dEq,mul_one]
    by_cases hn : n=0
    · right
      have eq : F=e.b := by
        apply Nat.le_antisymm
        · by_contra! bad
          have bad' := Nat.mul_lt_mul_of_pos_left bad wg
          simpa [hn,offset] using bad'
        · by_contra! bad
          have bad' := Nat.mul_lt_mul_of_pos_left bad wg
          simpa [hn,offset] using bad'
      have room : F+D≤12*D := by
        rw [eq]
        change e.b ≤ 9*D at bBound
        omega
      simp only [hn,pow_zero,one_mul,mul_zero,add_zero]
      exact (room.trans baseMargin.le).trans
        (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
    · left
      have ratio : 3*A^n≤2*G^n := by
        cases n with
        | zero => exact (hn rfl).elim
        | succ j =>
          calc
            3*A^(j+1) = 6*A^j := by
              rw [pow_succ, show A=2 by simp [A,oneStep]]
              ring
            _ ≤ 6*G^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow j)
            _ = 2*G^(j+1) := by
              rw [pow_succ, show G=3 by simp [G,oneOdd]]
              ring
      have lin : 9*A^n+6*(G^n-A^n)≤8*G^n := by omega
      have fmul : e.w*F ≤ e.w*(8*(G^n*D)) := by
        rw [offset]
        change e.w*A^n*e.b+e.u*D*(G^n-A^n) ≤ e.w*(8*(G^n*D))
        calc
          _ ≤ e.w*A^n*(9*D)+(6*e.w)*D*(G^n-A^n) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ bBound)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ uBound))
          _ = e.w*D*(9*A^n+6*(G^n-A^n)) := by ring
          _ ≤ e.w*D*(8*G^n) := Nat.mul_le_mul_left _ lin
          _ = _ := by ring
      have fBound : F≤8*(G^n*D) := by
        by_contra! bad
        exact (Nat.not_lt_of_ge fmul) (Nat.mul_lt_mul_of_pos_left bad wg)
      omega
  obtain ⟨t0,firstUpper,cert⟩ :=
    phaseWitnessCanonical (812+e.d) (e.odd*n) (e.clock*n) e.m F e.first
      1 coarse (by omega) (by decide) targetBound (shifted.trans coarsePower)
  let period : ℕ := 3^(e.m+e.odd*n)
  refine ⟨t0,firstUpper,?_⟩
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
  have margin : E*12 < G^n*2^a := by
    have step := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) large
    have lifted := Nat.mul_lt_mul_of_pos_left (baseMargin.trans_le step)
      (show 0<G^n by dsimp [G]; positivity)
    simpa only [E,mul_assoc,mul_left_comm,mul_comm] using lifted
  have slopeGap : M*(A^n*2^e.d)+G^n≤E := by
    have scaled := Nat.mul_le_mul_right (2^e.d) r
    calc
      _ = (M*A^n)*2^e.d+G^n := by ring
      _ ≤ (4*G^n)*2^e.d+G^n := Nat.add_le_add_right scaled _
      _ = G^n*(4*2^e.d+1) := by ring
      _ ≤ E := Nat.mul_le_mul_left _ (by omega)
  have expSplit : (2:ℕ)^a=B+12 := by dsimp [B]; omega
  have budgetPaid : (M*(A^n*2^e.d))*2^a < E*B := by
    have sum := Nat.mul_le_mul_right (2^a) slopeGap
    rw [Nat.add_mul] at sum
    have eq : E*2^a=E*B+E*12 := by rw [expSplit,Nat.mul_add]
    omega
  have strict : E*(M*C)<E*B := by
    calc
      _ = M*(G^n*3^e.m*C) := by dsimp [E]; ring
      _ ≤ M*(A^n*2^(a+e.d)) := Nat.mul_le_mul_left _ (by omega)
      _ = (M*(A^n*2^e.d))*2^a := by rw [pow_add]; ring
      _ < _ := budgetPaid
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

#print axioms phaseWitnessCanonical
#print axioms progressionCanonical
end CollatzConjecture.PureCanonicalPumpStart
