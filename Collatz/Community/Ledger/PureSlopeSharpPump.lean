import Collatz.Community.Ledger.PureCanonicalPumpStart

namespace CollatzConjecture.PureSlopeSharpPump
open Function PurePeriodicPumpCatalogue PurePeriodicPumpPhysical
open PurePumpPhaseGeneral PurePumpBalance PureTernaryGradePhase PureCanonicalPumpStart
open TriplingNineStackedThree PureEvenRow303Price Zero81RankPurchases
open private pay from Collatz.Community.Ledger.PurePeriodicPumpPurchases
open private Allowed mergedSafe donorDyadic from Collatz.Community.Ledger.PureMergedTariffPeriod

set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
set_option exponentiation.threshold 900

/-- The exact affine slope suffices under the row's offset and denominator bounds. -/
theorem strictAffineSize (a m d n M F C : ℕ)
    (aMin : 812≤a) (mCap : m≤507) (offset : 3^(m+n)≤F)
    (rowSlope : 4*2^d<3^m) (slope : M*2^(d+n)<3^(m+n))
    (affine : 3^(m+n)*C+F=2^(d+n)*2^a) :
    M*C<2^a-12 := by
  let E : ℕ := 3^(m+n)
  let X : ℕ := 2^a
  let B : ℕ := X-12
  let L : ℕ := M*2^(d+n)
  have hX : 2^812≤X := Nat.pow_le_pow_right (by decide) aMin
  have split : X=B+12 := by
    dsimp only [B]
    have : 12≤(2:ℕ)^812 := by decide +kernel
    omega
  have positive : 0<E := by dsimp [E]; positivity
  change E≤F at offset
  change L<E at slope
  have gap : ∃ g : ℕ, L+g≤E ∧ E*12<g*X+M*F := by
    by_cases big : 12≤M
    · refine ⟨1, by omega, ?_⟩
      have h := Nat.mul_le_mul big offset
      have hpos : 0<X := by dsimp [X]; positivity
      simp only [one_mul]
      rw [mul_comm 12 E] at h
      omega
    · by_cases nSmall : n≤3
      · refine ⟨1, by omega, ?_⟩
        have hE : E≤(3:ℕ)^510 := Nat.pow_le_pow_right (by decide) (by omega)
        have small : (3:ℕ)^510*12 < (2:ℕ)^812 := by decide +kernel
        have h := (Nat.mul_le_mul_right 12 hE).trans_lt (small.trans_le hX)
        simp only [one_mul]
        omega
      · refine ⟨3^n, ?_, ?_⟩
        · have nEq : 3+(n-3)=n := by omega
          have hpow : M*(2:ℕ)^n≤4*3^n := by
            have base : M*(2:ℕ)^3≤4*3^3 := by norm_num <;> omega
            have lt : (2:ℕ)^(n-3)≤3^(n-3) := Nat.pow_le_pow_left (by decide) _
            calc
              _ = M*2^(3+(n-3)) := congrArg (fun k => M*2^k) nEq.symm
              _ = (M*2^3)*2^(n-3) := by rw [pow_add]; ring
              _ ≤ (4*3^3)*3^(n-3) := Nat.mul_le_mul base lt
              _ = 4*3^(3+(n-3)) := by rw [pow_add]; ring
              _ = _ := congrArg (fun k => 4*3^k) nEq
          calc
            L+3^n = (M*2^n)*2^d+3^n := by dsimp [L]; rw [pow_add]; ring
            _ ≤ (4*3^n)*2^d+3^n := Nat.add_le_add_right (Nat.mul_le_mul_right _ hpow) _
            _ = 3^n*(4*2^d+1) := by ring
            _ ≤ 3^n*3^m := Nat.mul_le_mul_left _ (by omega)
            _ = E := by dsimp [E]; rw [pow_add]; ring
        · have hE : (3:ℕ)^m≤3^510 := Nat.pow_le_pow_right (by decide) (by omega)
          have small : (3:ℕ)^510*12 < (2:ℕ)^812 := by decide +kernel
          have bound := (Nat.mul_le_mul_right 12 hE).trans_lt (small.trans_le hX)
          have h := Nat.mul_lt_mul_of_pos_left bound (show 0<(3:ℕ)^n by positivity)
          have eq : E*12=3^n*(3^m*12) := by dsimp [E]; rw [pow_add]; ring
          rw [eq]
          omega
  obtain ⟨g,hg,margin⟩ := gap
  have total : L*X+g*X≤E*X := by
    rw [←Nat.add_mul]
    exact Nat.mul_le_mul_right _ hg
  have wallet : E*X=E*B+E*12 := by rw [split,Nat.mul_add]
  have paid : E*(M*C)+M*F=L*X := by
    calc
      _ = M*(E*C+F) := by ring
      _ = M*(2^(d+n)*X) := by rw [show E*C+F=2^(d+n)*X from affine]
      _ = _ := by dsimp [L]; ring
  have strict : E*(M*C)<E*B := by omega
  change M*C<B
  by_contra! bad
  exact (Nat.not_lt_of_ge (Nat.mul_le_mul_left _ bad)) strict

theorem progressionSlope (e : Entry) (valid : Valid e) (coarse : ℕ)
    (coarseDepth : e.s+coarse+2≤e.m)
    (coarseSeed : Nat.ModEq (9*3^coarse) ((2:ℕ)^(812+e.d+66*e.first)) e.b)
    (M n : ℕ) (positive : 0<M)
    (slope : M*(2:ℕ)^(e.d+n) < 3^(e.m+n))
    (bLower : 3^e.m≤e.b) (bBound : e.b≤9*3^e.m)
    (uLower : e.w≤e.u) (uBound : e.u≤6*e.w)
    (mBound : e.m≤507) (oneStep : e.clock=1) (oneOdd : e.odd=1)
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
    have db := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show e.m≤510 by omega)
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
  have FLower : G^n*D≤F := by
    have multiplied : e.w*(G^n*D) ≤ e.w*F := by
      rw [offset]
      calc
        _ = e.w*A^n*D+e.w*D*(G^n-A^n) := by
          have split : A^n+(G^n-A^n)=G^n := by omega
          calc
            _ = e.w*D*(A^n+(G^n-A^n)) := by rw [split]; ring
            _ = _ := by ring
        _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ bLower)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ uLower))
    by_contra! bad
    exact (Nat.not_lt_of_ge multiplied) (Nat.mul_lt_mul_of_pos_left bad wg)
  have aEq : A=2 := by simp [A,oneStep]
  have gEq : G=3 := by simp [G,oneOdd]
  have denEq : (3:ℕ)^(e.m+n)=G^n*D := by
    rw [gEq,pow_add]
    dsimp only [D]
    ring
  have hScaled : 3^(e.m+n)*C+F=2^(e.d+n)*2^a := by
    calc
      _ = G^n*3^e.m*C+F := by rw [denEq]
      _ = A^n*2^(a+e.d) := hcoeff
      _ = _ := by rw [aEq,pow_add,pow_add]; ring
  have fScaled : 3^(e.m+n)≤F := by
    rw [denEq]
    exact FLower
  have size : M*C<B := strictAffineSize a e.m e.d n M F C
    large mBound fScaled small slope hScaled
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

#print axioms strictAffineSize
#print axioms progressionSlope
end CollatzConjecture.PureSlopeSharpPump
