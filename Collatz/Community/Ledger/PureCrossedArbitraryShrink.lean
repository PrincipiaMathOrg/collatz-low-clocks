import Collatz.Community.Ledger.PureCrossedOddPump
import Collatz.Community.Ledger.MixedBundleHeight
import Collatz.Ledger.ShortcutForkTerminalRuns

/-! Explicit pumped grade progressions for a single pure mixed height-three family. -/

set_option exponentiation.threshold 1000
set_option maxHeartbeats 6000000

namespace CollatzConjecture.PureCrossedOddPumpPhase
open Function TriplingNineStackedThree PureCrossedOddPump

private theorem coordinates (n q y : ℕ)
    (balance : 3^(19+n)*(66+729*q) + 2^n*26525696 = 2^n*(33554432*y)) :
    ∃ z v : ℕ, 0 < z ∧ 2^n*z = 66+729*q ∧
      3^n*z = 12959744+33554432*v ∧ y = 448900792+1162261467*v := by
  have cop : Nat.Coprime (2^n) (3^(19+n)) :=
    ((by decide : Nat.Coprime 2 3).pow_left n).pow_right (19+n)
  have divides : 2^n ∣ 3^(19+n)*(66+729*q) := by
    refine ⟨33554432*y-26525696, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨z, pre⟩ := cop.dvd_of_dvd_mul_left divides
  have positive : 0 < z := by
    by_contra! bad
    have zero : z = 0 := by omega
    simp [zero] at pre
  have scaled : 2^n*(1162261467*(3^n*z)+26525696) = 2^n*(33554432*y) := by
    calc
      _ = 3^(19+n)*(2^n*z) + 2^n*26525696 := by
        rw [pow_add]
        norm_num
        ring
      _ = _ := by rw [← pre]; exact balance
  have normal := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos n) scaled
  let Z := 3^n*z
  change 1162261467*Z+26525696=33554432*y at normal
  have shifted : Z + 33554432*(803739595*Z+18343335) + 20594688 =
      33554432*(23203923*y) := by
    calc
      _ = 23203923*(1162261467*Z+26525696) := by ring
      _ = 23203923*(33554432*y) := by rw [normal]
      _ = _ := by ring
  have rem : Z%33554432 = 12959744 := by omega
  let v := Z/33554432
  have post : Z = 12959744+33554432*v := by
    have h := Nat.mod_add_div Z 33554432
    rw [rem] at h
    exact h.symm
  have scaledY : 33554432*(448900792+1162261467*v) = 33554432*y := by
    calc
      _ = 1162261467*(12959744+33554432*v)+26525696 := by ring
      _ = _ := by rw [← post]; exact normal
  have yf := (Nat.eq_of_mul_eq_mul_left (by decide : 0<(33554432:ℕ)) scaledY).symm
  exact ⟨z,v,positive,pre.symm,post,yf⟩

def exponent (t : ℕ) : ℕ := 812+66*t
def source (t : ℕ) : ℕ := 2^(exponent t)-12

/-- The explicit coefficient equation suffices for the pumped contacts and purchases. -/
theorem gradePurchases (n t C m : ℕ) (positive : 0 < m) (phase9 : C%9=1)
    (phase1024 : C%1024=91)
    (coeff : 3^(25+n)*C + 415*3^(20+n) + 27162312704*2^n = 2^(exponent t+31+n))
    (rate : m*(2147483648*2^n) ≤ 847288609443*3^n)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    0 < C ∧ m*C < source t ∧
      (TriplingAgreementBelowWith EvenCoverActualParent.W P (source t) →
        (P (source t) ↔ P (9*source t-1))) ∧
      (TriplingAgreementBelowWith ThreeHeightSixRank.W P (source t) →
        (P (source t) ↔ P (9*source t-1))) := by
  let q := C/1024
  have donorEq : C = donor q := by
    have h := Nat.mod_add_div C 1024
    rw [phase1024] at h
    exact h.symm
  let y := 2^(exponent t-4)
  have yEq : 16*y = 2^(exponent t) := by
    dsimp [y]
    change 2^4 * 2^(exponent t-4) = 2^(exponent t)
    rw [← pow_add, show 4+(exponent t-4)=exponent t by unfold exponent; omega]
  have powerEq : 2^(exponent t+31+n)=1024*(2^n*(33554432*y)) := by
    dsimp [y]
    change 2^(exponent t+31+n)=2^10*(2^n*(2^25*2^(exponent t-4)))
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    unfold exponent
    omega
  have balance : 3^(19+n)*(66+729*q) + 2^n*26525696 = 2^n*(33554432*y) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(1024:ℕ))
    have pow25 : (3:ℕ)^(25+n)=729*3^(19+n) := by
      rw [show 25+n=6+(19+n) by omega, pow_add] <;> rfl
    have pow20 : (3:ℕ)^(20+n)=3*3^(19+n) := by
      rw [show 20+n=1+(19+n) by omega, pow_add] <;> rfl
    calc
      _ = 3^(25+n)*C + 415*3^(20+n) + 27162312704*2^n := by
        rw [donorEq, pow25, pow20]
        unfold donor
        ring
      _ = _ := coeff.trans powerEq
  obtain ⟨z,v,zPositive,pre,post,yForm⟩ := coordinates n q y balance
  have sourceEq : source t = buyer v := by
    unfold source buyer
    rw [← yEq, yForm]
  have buyerPhase : buyer v %576=244 := by
    have rank := MixedBundleHeight.row t 0
    unfold MixedBundleHeight.parent MixedBundleTrajectory.B MixedBundleTrajectory.a
      MixedBundleHeight.grade at rank
    rw [show 11*(73+6*t)+9=exponent t by unfold exponent; omega] at rank
    rw [← sourceEq]
    simpa [source] using rank
  rw [donorEq, sourceEq]
  have small := size n q v z m positive pre post rate
  have atLeast : donor q ≤ m*donor q := by
    simpa only [Nat.one_mul] using
      (Nat.mul_le_mul_right (donor q) (show 1 ≤ m by omega))
  have smaller : donor q < buyer v :=
    atLeast.trans_lt small
  exact ⟨by unfold donor; omega,small,purchases n q v z zPositive pre post
    (donorEq ▸ phase9) buyerPhase smaller inv⟩

#print axioms gradePurchases
end CollatzConjecture.PureCrossedOddPumpPhase

namespace CollatzConjecture.PureTernaryGradePhase

private theorem factor (j : ℕ) : (9 : ℕ)*3^j=3^(j+2) := by
  rw [pow_add]
  norm_num
  ring

private theorem fixedNine (a t : ℕ) : (2:ℕ)^(a+66*t)%9=2^a%9 := by
  have base : Nat.ModEq 9 ((2:ℕ)^66) 1 := by decide +kernel
  have h := (base.pow t).mul_left (2^a)
  simpa only [Nat.ModEq, one_pow, Nat.mul_one, ← pow_mul, ← pow_add] using h

private theorem split (a j t : ℕ) :
    (2:ℕ)^(a+66*t)%(9*3^j) = 2^a%9 + 9*((2^(a+66*t)/9)%3^j) := by
  let X : ℕ := 2^(a+66*t)
  have h := (Nat.mod_add_div (X%(9*3^j)) 9).symm
  rw [Nat.mod_mod_of_dvd X (dvd_mul_right 9 (3^j)),
    Nat.mod_mul_right_div_self X 9 (3^j)] at h
  have residue : X%9=2^a%9 := fixedNine a t
  rw [residue] at h
  exact h

private theorem noCollision (a j s t : ℕ) (before : s < t) (short : t-s < 3^j) :
    ¬ Nat.ModEq (9*3^j) ((2:ℕ)^(a+66*s)) (2^(a+66*t)) := by
  intro same
  have expOrder : a+66*s ≤ a+66*t := by omega
  have grow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) expOrder
  have hd := (Nat.modEq_iff_dvd' grow).1 same
  have shift : (2:ℕ)^(a+66*t) = 2^(a+66*s)*2^(66*(t-s)) := by
    rw [← pow_add]
    congr 1
    omega
  have diff : (2:ℕ)^(a+66*t)-2^(a+66*s) =
      2^(a+66*s)*(2^(66*(t-s))-1) := by
    simp only [shift, Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [diff, factor] at hd
  have cop : Nat.Coprime (3^(j+2)) (2^(a+66*s)) :=
    ((by decide : Nat.Coprime 3 2).pow_left (j+2)).pow_right (a+66*s)
  have hdiv := cop.dvd_of_dvd_mul_left hd
  have step := two_mul_three_pow_pred_dvd_of_three_pow_dvd_two_pow_sub_one
    (by omega : 0<j+2) (by omega : 0<66*(t-s)) hdiv
  obtain ⟨u, eq⟩ := step
  rw [show j+2-1=j+1 by omega, pow_succ] at eq
  have reduced : 11*(t-s) = 3^j*u := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<(6:ℕ))
    calc
      _ = 66*(t-s) := by ring
      _ = 2*(3^j*3)*u := eq
      _ = _ := by ring
  have hstep : 3^j ∣ 11*(t-s) := ⟨u,reduced⟩
  have cop' : Nat.Coprime (3^j) 11 := (by decide : Nat.Coprime 3 11).pow_left j
  have huge := Nat.le_of_dvd (by omega : 0<t-s) (cop'.dvd_of_dvd_mul_left hstep)
  omega

/-- Every target with the compatible two ternary digits has a grade representative. -/
theorem existsPhase (a j y : ℕ) (compatible : y%9=2^a%9) :
    ∃ t < 3^j, Nat.ModEq (9*3^j) ((2:ℕ)^(a+66*t)) y := by
  let f : Fin (3^j) → Fin (3^j) := fun t =>
    ⟨(2^(a+66*t.val)/9)%3^j,Nat.mod_lt _ (by positivity)⟩
  have injective : Function.Injective f := by
    intro s t eq
    have eqValue := congrArg Fin.val eq
    change ((2^(a+66*(s : ℕ)))/9)%3^j = ((2^(a+66*(t : ℕ)))/9)%3^j at eqValue
    have same : Nat.ModEq (9*3^j) ((2:ℕ)^(a+66*(s : ℕ))) (2^(a+66*(t : ℕ))) := by
      change (2:ℕ)^(a+66*(s : ℕ))%(9*3^j) = 2^(a+66*(t : ℕ))%(9*3^j)
      rw [split, split, eqValue]
    have sBound := s.isLt
    have tBound := t.isLt
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with less | greater
    · exact noCollision a j s t less (by omega) same
    · exact noCollision a j t s greater (by omega) same.symm
  have onto : Function.Surjective f := Finite.surjective_of_injective injective
  obtain ⟨i, eq⟩ := onto ⟨(y/9)%3^j,Nat.mod_lt _ (by positivity)⟩
  have q := congrArg Fin.val eq
  change ((2^(a+66*(i : ℕ)))/9)%3^j = (y/9)%3^j at q
  refine ⟨i,i.isLt,?_⟩
  change (2:ℕ)^(a+66*(i : ℕ))%(9*3^j) = y%(9*3^j)
  rw [split, q, ← compatible]
  have h := (Nat.mod_add_div (y%(9*3^j)) 9).symm
  rw [Nat.mod_mod_of_dvd y (dvd_mul_right 9 (3^j)),
    Nat.mod_mul_right_div_self y 9 (3^j)] at h
  exact h.symm

theorem stride (j : ℕ) : Nat.ModEq (9*3^j) ((2:ℕ)^(66*3^j)) 1 := by
  obtain ⟨s, bound, same⟩ := existsPhase 0 j (2^(66*3^j)) (by
    simpa only [Nat.zero_add] using fixedNine 0 (3^j))
  have zero : s=0 := by
    by_contra positive
    have collide := noCollision 0 j s (3^j) bound (by omega)
    apply collide
    simpa only [Nat.zero_add] using same
  simpa only [zero, Nat.zero_add, Nat.mul_zero, pow_zero] using same.symm

theorem existsProgression (a j y : ℕ) (compatible : y%9=2^a%9) :
    ∃ t < 3^j, ∀ v, Nat.ModEq (9*3^j) ((2:ℕ)^(a+66*(t+3^j*v))) y := by
  obtain ⟨t, bound, matchTarget⟩ := existsPhase a j y compatible
  refine ⟨t,bound,fun v => ?_⟩
  have step := (stride j).pow v
  have shifted := matchTarget.mul step
  rw [one_pow,Nat.mul_one,←pow_mul,←pow_add] at shifted
  rw [show a+66*(t+3^j*v) = a+66*t+66*3^j*v by ring]
  exact shifted

#print axioms existsPhase
#print axioms stride
#print axioms existsProgression
end CollatzConjecture.PureTernaryGradePhase

namespace CollatzConjecture.PureCrossedArbitraryShrink
open TriplingNineStackedThree PureCrossedOddPumpPhase

private def denominator (n : ℕ) : ℕ := 3^(25+n)
private def offset (n : ℕ) : ℕ := 415*3^(20+n)+27162312704*2^n

private theorem twoDominates (k : ℕ) : k ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have positive := Nat.two_pow_pos k
    omega

private theorem ratio (m : ℕ) : m*2^(2*m) ≤ (3:ℕ)^(2*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases zero : m=0
    · subst m
      decide
    have c : 4*(m+1) ≤ 9*m := by omega
    change (m+1)*2^(2*(m+1)) ≤ (3:ℕ)^(2*(m+1))
    rw [show 2*(m+1)=2*m+2 by omega, pow_add, pow_add]
    norm_num
    calc
      _ = (4*(m+1))*2^(2*m) := by ring
      _ ≤ (9*m)*2^(2*m) := Nat.mul_le_mul_right _ c
      _ = 9*(m*2^(2*m)) := by ring
      _ ≤ 9*3^(2*m) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private theorem phaseCompatible (n : ℕ) :
    (offset n+denominator n)%9 = (2:ℕ)^(843+n)%9 := by
  have identity : offset n+denominator n =
      27162312704*2^n+9*(415*3^(18+n)+3^(23+n)) := by
    unfold offset denominator
    rw [show 20+n=2+(18+n) by omega,pow_add,show 25+n=2+(23+n) by omega,pow_add]
    norm_num
    ring
  rw [identity,Nat.add_mul_mod_self_left,pow_add]
  have base : Nat.ModEq 9 27162312704 ((2:ℕ)^843) := by decide +kernel
  exact base.mul_right (2^n)

private theorem donorDyadic (n t C : ℕ)
    (coeff : denominator n*C + offset n = 2^(exponent t+31+n)) :
    C%1024=91 := by
  let X : ℕ := 2^(exponent t+31+n)
  have relation : X=3^(20+n)*(243*C+415)+27162312704*2^n := by
    change 2^(exponent t+31+n)=_
    rw [← coeff]
    unfold denominator offset
    rw [show 25+n=5+(20+n) by omega,pow_add]
    norm_num
    ring
  have divX : 1024 ∣ X := by
    refine ⟨2^(exponent t+21+n),?_⟩
    change 2^(exponent t+31+n) = 2^10*2^(exponent t+21+n)
    rw [← pow_add]
    congr 1
    omega
  have divOffset : 1024 ∣ 27162312704*2^n := dvd_mul_of_dvd_left (by decide) _
  have diff := Nat.dvd_sub divX divOffset
  rw [relation,Nat.add_sub_cancel] at diff
  have cop : Nat.Coprime 1024 (3^(20+n)) := (by decide : Nat.Coprime 1024 3).pow_right _
  obtain ⟨q,hq⟩ := cop.dvd_of_dvd_mul_left diff
  have linear : C+933+1024*(14*C+23)=1024*(59*q) := by
    calc
      _ = 59*(243*C+415) := by ring
      _ = 59*(1024*q) := by rw [hq]
      _ = _ := by ring
  omega

theorem progression (m : ℕ) (hm : 0 < m) :
    ∃ first period : ℕ, 0<period ∧ ∀ v, ∃ C : ℕ,
      let B := source (first+period*v)
      0<C ∧ m*C<B ∧
      ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
        (TriplingAgreementBelowWith EvenCoverActualParent.W P B → (P B ↔ P (9*B-1))) ∧
        (TriplingAgreementBelowWith ThreeHeightSixRank.W P B → (P B ↔ P (9*B-1))) := by
  let n:=2*m
  let Y:=offset n+denominator n
  obtain ⟨t,_,congr⟩ := PureTernaryGradePhase.existsProgression (843+n) (25+n) Y (phaseCompatible n)
  refine ⟨t+denominator n*Y,denominator n,by unfold denominator; positivity,?_⟩
  intro v
  let g:=t+denominator n*(Y+v)
  have geom : t+denominator n*Y+denominator n*v=g := by dsimp [g]; ring
  rw [geom]
  have residue := congr (Y+v)
  change Nat.ModEq (9*denominator n) ((2:ℕ)^(843+n+66*g)) Y at residue
  have exponentEq : 843+n+66*g=exponent g+31+n := by unfold exponent; omega
  rw [exponentEq] at residue
  have lower : Y ≤ exponent g+31+n := by
    have p : 0<denominator n := by unfold denominator; positivity
    have h : Y+v ≤ denominator n*(Y+v) := by
      simpa only [Nat.one_mul] using
        (Nat.mul_le_mul_right (Y+v) (show 1≤denominator n by omega))
    unfold exponent
    dsimp only [g]
    omega
  have height : Y≤2^(exponent g+31+n) := lower.trans (twoDominates _)
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' height).1 residue.symm
  let C:=1+9*q
  have coeff : denominator n*C+offset n=2^(exponent g+31+n) := by
    have hs:=Nat.sub_add_cancel height
    rw [hq] at hs
    calc
      _ = (9*denominator n)*q+Y := by dsimp [C,Y]; ring
      _ = _ := hs
  have rate : m*(2147483648*2^n) ≤ 847288609443*3^n := by
    calc
      _ = 2147483648*(m*2^n) := by ring
      _ ≤ 2147483648*3^n := Nat.mul_le_mul_left _ (ratio m)
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have main {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :=
    gradePurchases n g C m hm (by dsimp [C]; omega) (donorDyadic n g C coeff)
      (by simpa only [denominator,offset,Nat.add_assoc] using coeff) rate inv
  have sanity := @main (fun _ => True) (fun _ => Iff.rfl)
  exact ⟨C,sanity.1,sanity.2.1,fun inv => (main inv).2.2⟩

#print axioms progression
end CollatzConjecture.PureCrossedArbitraryShrink
