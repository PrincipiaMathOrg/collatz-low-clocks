import Collatz.Community.Ledger.PureAllDyadicTariffs

namespace CollatzConjecture.PureFullTariffPump
open Function PurePeriodicPumpCatalogue PurePeriodicPumpPhysical
open PurePumpPhaseGeneral PurePumpBalance PureTernaryGradePhase
open TriplingNineStackedThree PureEvenRow303Price Zero81RankPurchases
open PureMergedTariffPeriod PureAllDyadicTariffs
open private cancels pay from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private donorDyadic leTwoPow from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 240000

theorem progressionAtSlope (e : Entry) (valid : Valid e) (coarse : ℕ)
    (coarseDepth : e.s+coarse+2≤e.m)
    (coarseSeed : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+e.d+66*e.first)) e.b)
    (M n : ℕ) (positive : 0<M)
    (admitted : M*(2:ℕ)^(e.d+e.clock*n)<3^(e.m+e.odd*n))
    (bBound : e.b≤9*3^e.m) (uBound : e.u≤9*e.w)
    (safeResidue : Full (e.safe%1024)) :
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
    have power : A^n*2^e.d=(2:ℕ)^(e.d+e.clock*n) := by
      dsimp [A]
      rw [←pow_mul, ←pow_add, Nat.add_comm (e.clock*n) e.d]
    rw [power, ←periodEq]
    exact admitted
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
  have allowed : Full (C%1024) := binary.symm ▸ safeResidue
  obtain ⟨sr,s64,sf,s82944,sm⟩ := safe phase allowed
  let e' : Entry := { e with safe := C%248832 }
  have full : Nat.ModEq 248832 C e'.safe := by
    change C%248832 = C%248832%248832
    rw [Nat.mod_mod]
  exact ⟨C,grade,cp,size,fun inv =>
    pay e' t C cp smaller full sr s64 sf s82944 (Nat.mod_lt _ (by decide)) sm
      ⟨_,_,contactsLower⟩ ⟨_,_,contactsUpper⟩ inv⟩


def row1333 : Entry :=
  ⟨3520, 29, 43, 210895223836895, 16165, 6561, 8, 1, true,
    ⟨12, 43, 0⟩, ⟨10, 91, 48⟩, 3, 2, 8443⟩

theorem row1333Valid : Valid row1333 := by decide +kernel

theorem class1333 (M n : ℕ) (positive : 0<M) (admitted : M*2^(43+3*n)<3^(29+2*n)) :
    ∃ first : ℕ, 3^(29+2*n)≤first ∧ first<2*3^(29+2*n) ∧
      ∀ v : ℕ, ∃ C : ℕ,
        let t := first+3^(29+2*n)*v
        let B := 2^(812+66*t)-12
        t%6561=3520 ∧ 0<C ∧ M*C<B ∧
        ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
          (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
          (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  have phase : Nat.ModEq 59049 ((2:ℕ)^(812+43+66*3520)) 210895223836895 := by
    change (2:ℕ)^(812+43+66*3520)%59049=210895223836895%59049
    rw [←Nat.powMod_def]
  exact progressionAtSlope row1333 row1333Valid 8 (by decide) phase
    M n positive admitted (by decide +kernel) (by decide +kernel) (by decide +kernel)

#print axioms progressionAtSlope
#print axioms row1333Valid
#print axioms class1333
end CollatzConjecture.PureFullTariffPump
