import Collatz.Community.Ledger.TriplingClockThirteenResidualCrestReturn
import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.TriplingClockThirteenSevenReceiver
set_option maxHeartbeats 4000000
open Function TriplingClockThirteenResidualCrestReturn TriplingClockThirteenDepthZeroPhaseThreeResidual

private theorem label {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h x : ℕ) : P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem half {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x : ℕ) : P (2*x) ↔ P x := by
  have ev : Even (2*x) := ⟨x,by omega⟩
  simpa [shortcutStep,ev] using hp (2*x)

private theorem remove_twos {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k z : ℕ) : P (2^k*z) ↔ P z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (half hp _).trans ih

private theorem head_step (x : ℕ) (hx : 0 < x) :
    shortcutStep^[3] (27*(8*x)-19) = 81*x-7 := by
  have form : 27*(8*x)-19 = 5+2^3*(27*x-3) := by omega
  rw [form,shortcutIterate_add_pow,
    show shortcutStep^[3] 5=2 by decide,
    show shortcutSlope 3 5=3 by decide]
  omega

private theorem block_step (x : ℕ) (hx : 0 < x) :
    shortcutStep^[3] (8*x-7) = 9*x-7 := by
  have form : 8*x-7 = 1+2^3*(x-1) := by omega
  rw [form,shortcutIterate_add_pow,
    show shortcutStep^[3] 1=2 by decide,
    show shortcutSlope 3 1=9 by decide]
  omega

private theorem blocks_label {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (q r a : ℕ) (pos : 0 < a) :
    P (2^(3*q+r)*a-7) ↔ P (2^r*(9^q*a)-7) := by
  induction q generalizing a with
  | zero => simp
  | succ q ih =>
    have eq : 2^(3*(q+1)+r)*a=8*(2^(3*q+r)*a) := by
      rw [show 3*(q+1)+r=3+(3*q+r) by omega,pow_add]; ring
    rw [eq]
    have reach := label hp 3 (8*(2^(3*q+r)*a)-7)
    rw [block_step _ (by positivity)] at reach
    have e₁ : 9*(2^(3*q+r)*a)=2^(3*q+r)*(9*a) := by ring
    have e₂ : 9^q*(9*a)=9^(q+1)*a := by rw [pow_succ]; ring
    rw [e₁] at reach
    exact reach.trans (e₂ ▸ ih (9*a) (by positivity))

private theorem short_one {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a : ℕ} (h : 5≤a) (o : Odd a) : P (2*a-7) ↔ P (9*a-29) := by
  have mod := Nat.odd_iff.mp o
  have form : 2*a-7=3+2^2*(a/2-2) := by omega
  have out : shortcutStep^[2] (2*a-7)=8+9*(a/2-2) := by
    rw [form,shortcutIterate_add_pow,
      show shortcutStep^[2] 3=8 by decide,
      show shortcutSlope 2 3=9 by decide]
  have e : 9*a-29=2*(8+9*(a/2-2)) := by omega
  have first := label hp 2 (2*a-7)
  rw [out] at first
  rw [e]
  exact first.trans (half hp _).symm

private theorem short_two {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a : ℕ} (h : 2≤a) : P (4*a-7) ↔ P (3*a-5) := by
  have form : 4*a-7=1+2^2*(a-2) := by omega
  have out : shortcutStep^[2] (4*a-7)=3*a-5 := by
    rw [form,shortcutIterate_add_pow,
      show shortcutStep^[2] 1=1 by decide,
      show shortcutSlope 2 1=3 by decide]
    omega
  simpa only [out] using label hp 2 (4*a-7)

def coefficient (q r : ℕ) : ℕ :=
  81 * 9^q * (if r=0 then 1 else if r=1 then 9 else 3)

def intercept (r : ℕ) : ℕ :=
  if r=0 then 7 else if r=1 then 29 else 5

def endpoint (q r m : ℕ) : ℕ := coefficient q r*m-intercept r

private theorem end_label {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {q r m : ℕ} (rsmall : r < 3) (odd : Odd m) :
    P (2^r*(9^q*(81*m))-7) ↔ P (endpoint q r m) := by
  let a := 9^q*(81*m)
  have ao : Odd a := ((by decide : Odd 9).pow).mul ((by decide : Odd 81).mul odd)
  have big : 5≤a := by
    have p : 0 < (9:ℕ)^q := by positivity
    exact (by decide : 5≤81).trans
      ((Nat.le_mul_of_pos_right _ odd.pos).trans (Nat.le_mul_of_pos_left _ p))
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  change P (2^r*a-7) ↔ P (endpoint q r m)
  rcases cases with rfl|rfl|rfl
  · have e : coefficient q 0*m=a := by simp [coefficient,a]; ring
    simp [endpoint,e,intercept]
  · have e : coefficient q 1*m=9*a := by simp [coefficient,a]; ring
    have form : endpoint q 1 m=9*a-29 := by rw [endpoint,e]; rfl
    simpa only [form,pow_one] using short_one hp big ao
  · have e : coefficient q 2*m=3*a := by simp [coefficient,a]; ring
    have form : endpoint q 2 m=3*a-5 := by rw [endpoint,e]; rfl
    simpa only [form,show (2:ℕ)^2=4 by decide] using short_two hp (by omega : 2≤a)

private def payGate (j : ℕ) : ℕ := 118714920242713855990431742+188436971148778297205194752*j

private theorem gate_form (j : ℕ) : payGate j=3*(crestResidualX13 j-1)+1 := by
  unfold payGate crestResidualX13
  omega

private theorem payGate_fits {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ) :
    0 < payGate j ∧ payGate j%9=1 ∧ W (payGate j) < W (residualParent13 j) := by
  have price : W (payGate j) ≤ payGate j := by
    apply hw.2.2
    · unfold extendedTriplingWeight payGate
      split_ifs <;> omega
    · left
      unfold payGate
      omega
    · unfold payGate
      omega
  refine ⟨by unfold payGate; omega, ?_, price.trans_lt
    ((show payGate j < residualParent13 j by unfold payGate residualParent13; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))⟩
  unfold payGate
  omega

theorem parent_agreement_of_width {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {j h q r m k z : ℕ} (_hh : 54≤h) (shape : h=3+3*q+r) (rsmall : r < 3)
    (odd : Odd m) (physical : crestResidualX13 j=2^h*m)
    (exit : endpoint q r m=2^k*z) (zp : 0 < z) (small : 38*z < residualParent13 j)
    (below : TriplingAgreementBelowWith W P (residualParent13 j)) :
    P (residualParent13 j) ↔ P (9*residualParent13 j-1) := by
  have parent : residualParent13 j=96787+147456*crestResidualIndex13 j := by
    unfold residualParent13 crestResidualIndex13; omega
  have single := triplingClockThirteenDepthZeroPhaseThreeSingleLabel hp hw (crestResidualIndex13 j)
    (by rwa [←parent])
  rw [←parent] at single
  apply single.mpr
  rw [show 27*(319+486*crestResidualIndex13 j)=crestResidualX13 j-1 by
    unfold crestResidualIndex13 crestResidualX13; omega]
  have np : (crestResidualX13 j-1)%2=1 := by unfold crestResidualX13; omega
  have c₂ : payGate j=2*(payGate j/2) := by unfold payGate; omega
  have nToC : P (crestResidualX13 j-1) ↔ P (payGate j) := by
    have no : ¬ Even (crestResidualX13 j-1) := by rw [Nat.even_iff]; omega
    have st := hp (crestResidualX13 j-1)
    rw [shortcutStep,ite_eq_right no,show (3*(crestResidualX13 j-1)+1)/2=payGate j/2 by rw [gate_form]] at st
    have back := half hp (payGate j/2)
    rw [←c₂] at back
    exact st.trans back.symm
  obtain ⟨cp,cm,cf⟩ := payGate_fits hw j
  have gateLabel := below _ cp cm cf
  let t := 2^(3*q+r)*m
  have xp : crestResidualX13 j=8*t := by
    rw [physical,shape,show 3+3*q+r=3+(3*q+r) by omega,pow_add]
    simp only [show (2:ℕ)^3=8 by decide,t,mul_assoc]
  have gateUpper : 9*payGate j-1=27*(8*t)-19 := by
    have pos : 0 < crestResidualX13 j := by unfold crestResidualX13; omega
    rw [gate_form]
    omega
  rw [gateUpper] at gateLabel
  have start := label hp 3 (27*(8*t)-19)
  have tp : 0 < t := by dsimp [t]; exact Nat.mul_pos (by positivity) odd.pos
  rw [head_step t tp,show 81*t=2^(3*q+r)*(81*m) by dsimp [t]; ring] at start
  have tail := (blocks_label hp q r (81*m) (Nat.mul_pos (by decide) odd.pos)).trans
    (end_label hp rsmall odd)
  rw [exit] at tail
  have land := TriplingInitialInterval38.initial_interval hp hw below zp
    (small.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact nToC.trans (gateLabel.trans (start.trans
    (tail.trans ((remove_twos hp k z).trans land))))

private theorem affine_mod {a b M u : ℕ} (cop : Nat.Coprime b M) (nonzero : M ≠ 0) :
    ∃ j₀, ∀ t, a+b*(j₀+M*t) ≡ u [MOD M] := by
  obtain ⟨j,_,hj⟩ := Nat.exists_mul_mod_eq_of_coprime
    ((u+M-a%M)%M) cop nonzero
  refine ⟨j,fun t => ?_⟩
  have mult : b*j ≡ u+M-a%M [MOD M] := by simpa [Nat.ModEq] using hj
  have base : a ≡ a%M [MOD M] := by simp [Nat.ModEq]
  have jm := base.add mult
  have hle : a%M ≤ u+M := by have := Nat.mod_lt a (by omega : 0 < M); omega
  rw [show a%M+(u+M-a%M)=u+M by omega] at jm
  rw [show a+b*(j+M*t)=(a+b*j)+(b*t)*M by ring]
  exact Nat.add_mul_modulus_modEq_iff.mpr
    (jm.trans (Nat.add_modulus_modEq_iff.mpr (Nat.ModEq.refl _)))


private theorem coeff_pos (q r : ℕ) : 0 < coefficient q r := by
  unfold coefficient
  split_ifs <;> positivity

private theorem coeff_odd (q r : ℕ) : Odd (coefficient q r) := by
  unfold coefficient
  split_ifs <;> exact ((by decide : Odd 81).mul ((by decide : Odd 9).pow)).mul (by decide)

private theorem int_odd (r : ℕ) : Odd (intercept r) := by
  unfold intercept
  split_ifs <;> decide

private theorem select_multiplier (q r k : ℕ) (hi : 1≤k) :
    ∃ m₀, Odd m₀ ∧ coefficient q r * m₀ ≡ intercept r + 2^k [MOD 2^(k+1)] := by
  have cop : Nat.Coprime (coefficient q r) 2 := by
    rw [Nat.coprime_two_right]
    exact coeff_odd _ _
  obtain ⟨m₀,_,eq⟩ :=
    Nat.exists_mul_mod_eq_of_coprime (intercept r + 2^k)
      (cop.pow_right (k+1)) (by positivity : 2^(k+1) ≠ 0)
  have em : coefficient q r * m₀ ≡ intercept r + 2^k [MOD 2^(k+1)] := eq
  have em2 := em.of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤k+1))
  change coefficient q r * m₀ % 2 = (intercept r + 2^k) % 2 at em2
  rw [Nat.mul_mod, Nat.odd_iff.mp (coeff_odd _ _), one_mul, Nat.mod_mod,
      Nat.add_mod, Nat.odd_iff.mp (int_odd _)] at em2
  have even : 2^k % 2=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hi)
  rw [even] at em2
  exact ⟨m₀,Nat.odd_iff.mpr (by simpa using em2),em⟩

/-- For a positive affine sequence with odd stride, impose any exact height
and a chosen residue on the odd cofactor. -/
private theorem lift_cofactor {a b m₀ : ℕ} (positive : 0 < a) (odd : Odd b)
    (w k : ℕ) :
    ∃ j₀, ∀ t, ∃ m, 0 < m ∧
      a+b*(j₀+2^(w+k)*t) = 2^w*m ∧ m ≡ m₀ [MOD 2^k] := by
  have cop : Nat.Coprime b 2 := by rwa [Nat.coprime_two_right]
  obtain ⟨j₀,hit⟩ := affine_mod (a:=a) (u:=2^w*m₀) (cop.pow_right (w+k))
    (by positivity : 2^(w+k) ≠ 0)
  refine ⟨j₀,fun t => ?_⟩
  let y := a+b*(j₀+2^(w+k)*t)
  have atPower : y ≡ 2^w*m₀ [MOD 2^(w+k)] := hit t
  have lower := atPower.of_dvd (Nat.pow_dvd_pow 2 (by omega : w≤w+k))
  have dvd : 2^w ∣ y := by
    apply Nat.dvd_of_mod_eq_zero
    calc
      y % 2^w = (2^w*m₀)%2^w := lower
      _ = 0 := Nat.mul_mod_right _ _
  obtain ⟨m,e⟩ := dvd
  have factorPos : 0 < 2^w*m := by
    rw [←e]
    exact positive.trans_le (Nat.le_add_right _ _)
  have eq : m ≡ m₀ [MOD 2^k] := by
    rw [e,pow_add] at atPower
    exact Nat.ModEq.mul_left_cancel' (by positivity) atPower
  exact ⟨m, Nat.pos_of_mul_pos_left factorPos,e,eq⟩

/-- Every requested exact receiver valuation occurs along a full subprogression
of the physical shallow residual. -/
theorem physical_exact_width (h q r k : ℕ) (hh : 54≤h)
    (hk : 3≤k) :
    ∃ j₀, ∀ t, ∃ m, Odd m ∧
      39571640080904618663477248 +
        62812323716259432401731584*(j₀+2^(h-54+(k+1))*t) = 2^h*m ∧
      endpoint q r m % 2^(k+1)=2^k := by
  obtain ⟨m₀,mo,main⟩ := select_multiplier q r k (by omega)
  obtain ⟨j₀,hit⟩ :=
    lift_cofactor (a:=2196667297) (b:=3486784401) (by decide) (by decide)
      (m₀:=m₀) (h-54) (k+1)
  refine ⟨j₀,fun t => ?_⟩
  obtain ⟨m,mp,eq,res⟩ := hit t
  have lower := res.of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤k+1))
  have mOdd : Odd m := by
    change m%2=m₀%2 at lower
    exact Nat.odd_iff.mpr (lower.trans (Nat.odd_iff.mp mo))
  refine ⟨m,mOdd,?_,?_⟩
  · have scaled := congrArg (fun z : ℕ => 2^54*z) eq
    rw [←mul_assoc,←pow_add,show 54+(h-54)=h by omega] at scaled
    convert scaled using 1
    ring
  · have p := (res.mul_left (coefficient q r)).trans main
    have big : intercept r ≤ coefficient q r*m := by
      have large : 29 < coefficient q r := by
        unfold coefficient
        have pow : 0 < (9:ℕ)^q := by positivity
        split_ifs <;> omega
      have small : intercept r ≤ 29 := by unfold intercept; split_ifs <;> decide
      exact small.trans (large.le.trans (Nat.le_mul_of_pos_right _ mp))
    have right : intercept r ≤ intercept r+2^k := Nat.le_add_right _ _
    have sub := Nat.ModEq.sub big right p (Nat.ModEq.refl (intercept r))
    rw [Nat.add_sub_cancel_left] at sub
    change endpoint q r m % 2^(k+1) = 2^k % 2^(k+1) at sub
    simpa only [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : (1:ℕ) < 2) (Nat.lt_succ_self k))] using sub

private theorem controlled_growth {q L : ℕ} (pace : 17*q≤100*L) :
    9^q ≤ 2^(3*q+L) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 100 ≠ 0)).mp
  calc
    (9^q)^100 = (9^100)^q := by rw [←pow_mul,←pow_mul,mul_comm q]
    _ ≤ (2^317)^q := Nat.pow_le_pow_left (by decide +kernel) _
    _ = 2^(317*q) := by rw [pow_mul]
    _ ≤ 2^((3*q+L)*100) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(3*q+L))^100 := by rw [pow_mul]

def allowance (r : ℕ) : ℕ := if r=0 then 6 else if r=1 then 8 else 5

set_option maxHeartbeats 2000000 in
theorem width_price {B h q r m L k z : ℕ}
    (shape : h=3+3*q+r) (rsmall : r < 3) (mp : 0 < m)
    (physical : 729*B+8165=8192*(2^h*m))
    (pace : 17*q≤100*L) (width : L+allowance r≤k)
    (exit : endpoint q r m=2^k*z) : 38*z < B := by
  let a := 2^(3*q)*m
  let f : ℕ := if r=0 then 1 else if r=1 then 9 else 3
  have ap : 0 < a := by dsimp [a]; positivity
  have physicalA : 729*B+8165=2^(16+r)*a := by
    rw [physical,shape,show 3+3*q+r=(3+r)+3*q by omega,pow_add]
    dsimp [a]
    rw [show (8192:ℕ)=2^13 by decide,←mul_assoc,←mul_assoc,←pow_add,
      show 13+(3+r)=16+r by omega,mul_assoc]
  have upper : endpoint q r m≤2^L*(81*f*a) := by
    calc
      _ ≤ coefficient q r*m := Nat.sub_le _ _
      _ = (81*f*m)*9^q := by unfold coefficient f; ring
      _ ≤ (81*f*m)*2^(3*q+L) := Nat.mul_le_mul_left _ (controlled_growth pace)
      _ = _ := by rw [pow_add]; dsimp [a]; ring
  have scale : 2^(L+allowance r)*z ≤ 2^L*(81*f*a) := by
    rw [exit] at upper
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) width)).trans upper
  rw [pow_add,mul_assoc] at scale
  have zBound : 2^(allowance r)*z≤81*f*a :=
    Nat.le_of_mul_le_mul_left scale (by positivity)
  have margin : 729*38*(81*f*a) < 729*2^(allowance r)*B := by
    have cases : r=0 ∨ r=1 ∨ r=2 := by omega
    rcases cases with rfl|rfl|rfl
    · change 729*B+8165=65536*a at physicalA
      change 729*38*(81*(1:ℕ)*a) < 46656*B
      rw [←mul_assoc]
      change 2243862*a < 46656*B
      omega
    · change 729*B+8165=131072*a at physicalA
      change 729*38*(81*(9:ℕ)*a) < 186624*B
      rw [←mul_assoc]
      change 20194758*a < 186624*B
      omega
    · change 729*B+8165=262144*a at physicalA
      change 729*38*(81*(3:ℕ)*a) < 23328*B
      rw [←mul_assoc]
      change 6731586*a < 23328*B
      omega
  have cut : (729*2^(allowance r))*(38*z) < (729*2^(allowance r))*B := by
    calc
      _ = (729*38)*(2^(allowance r)*z) := by ring
      _ ≤ (729*38)*(81*f*a) := Nat.mul_le_mul_left _ zBound
      _ < _ := margin
  exact Nat.lt_of_mul_lt_mul_left cut


private theorem nine_mod_eight (q : ℕ) : (9:ℕ)^q%8=1 := by
  have h := (by decide : 9 ≡ 1 [MOD 8]).pow q
  simpa [Nat.ModEq] using h

/-- The odd-block strata lie on the valuation-two side of the previous
crest-fold test. -/
theorem previous_exit_mod_eight {h q r k m : ℕ}
    (shape : h=3+3*q+r) (rsmall : r < 3) (hk : 3≤k)
    (qo : Odd q) (mo : Odd m) (exit : endpoint q r m % 2^(k+1)=2^k) :
    (3^(h-1)*m-1)%8=4 := by
  have pow8 : 8 ∣ (2:ℕ)^k := Nat.pow_dvd_pow 2 hk
  have pow8' : 8 ∣ (2:ℕ)^(k+1) := Nat.pow_dvd_pow 2 (by omega : 3≤k+1)
  have ep : endpoint q r m%8=0 := by
    rw [← Nat.mod_mod_of_dvd _ pow8',exit,Nat.mod_eq_zero_of_dvd pow8]
  have fpos : 0 < (if r=0 then 1 else if r=1 then 9 else 3 : ℕ) := by
    split_ifs <;> decide
  have large : 29 < coefficient q r := by
    unfold coefficient
    have p : 0 < (9:ℕ)^q := by positivity
    exact (by decide : 29 < 81).trans_le
      ((Nat.le_mul_of_pos_right _ p).trans (Nat.le_mul_of_pos_right _ fpos))
  have small : intercept r≤29 := by unfold intercept; split_ifs <;> decide
  have eq : endpoint q r m+intercept r=coefficient q r*m := by
    apply Nat.sub_add_cancel
    exact small.trans (large.le.trans (Nat.le_mul_of_pos_right _ mo.pos))
  have eq8 : coefficient q r*m%8=intercept r%8 := by
    rw [←eq,Nat.add_mod,ep,zero_add,Nat.mod_mod]
  obtain ⟨t,te⟩ := qo
  have hpow : 3^(h-1)=9^(3*t+2)*3^(r+1) := by
    rw [show h-1=2*(3*t+2)+(r+1) by omega,pow_add,pow_mul,
      show (3:ℕ)^2=9 by decide]
  have cases : r=0 ∨ r=1 ∨ r=2 := by omega
  have five : (3^(h-1)*m)%8=5 := by
    rw [hpow]
    rcases cases with rfl|rfl|rfl <;>
      norm_num [coefficient,intercept,Nat.mul_mod,nine_mod_eight] at eq8 ⊢ <;> omega
  omega

#print axioms physical_exact_width
#print axioms width_price
#print axioms previous_exit_mod_eight



/-- At any chosen admissible width all members of one explicit subprogression
admit the same original-parent comparison. -/
theorem paid_at_exact_width (h q r L k : ℕ) (hh : 54≤h) (shape : h=3+3*q+r)
    (rsmall : r < 3) (pace : 17*q≤100*L) (width : L+allowance r≤k) :
    ∃ j₀, ∀ t, let j := j₀+2^(h-54+(k+1))*t
      ∃ m z, Odd m ∧ Odd z ∧ crestResidualX13 j=2^h*m ∧
        endpoint q r m=2^k*z ∧ (Odd q → (3^(h-1)*m-1)%8=4) ∧
        (∀ {P : ℕ→Prop} {W : ℕ→ℕ}, (∀ n, P n ↔ P (shortcutStep n)) →
          TriplingRaisedWeightCompatible W →
          TriplingAgreementBelowWith W P (residualParent13 j) →
          (P (residualParent13 j) ↔ P (9*residualParent13 j-1))) := by
  have hk : 3≤k := by unfold allowance at width; split_ifs at width <;> omega
  obtain ⟨j₀,all⟩ := physical_exact_width h q r k hh hk
  refine ⟨j₀,fun t => ?_⟩
  let j := j₀+2^(h-54+(k+1))*t
  obtain ⟨m,om,phys,modExit⟩ := all t
  let z := 1+2*(endpoint q r m/2^(k+1))
  have f : endpoint q r m=2^k*z := by
    have e := Nat.mod_add_div (endpoint q r m) (2^(k+1))
    rw [modExit] at e
    calc
      _ = 2^k+2^(k+1)*(endpoint q r m/2^(k+1)) := e.symm
      _ = 2^k*z := by
        dsimp [z]
        rw [pow_succ,mul_add,mul_one,mul_assoc]
  have oz : Odd z := ⟨endpoint q r m/2^(k+1),by dsimp [z]; omega⟩
  have physical : crestResidualX13 j=2^h*m := phys
  refine ⟨m,z,om,oz,physical,f,fun qo => previous_exit_mod_eight shape rsmall hk qo om modExit,?_⟩
  intro P W hp hw below
  have b : 729*residualParent13 j+8165=8192*(2^h*m) := by
    rw [←physical]
    unfold residualParent13 crestResidualX13
    omega
  exact parent_agreement_of_width hp hw hh shape rsmall om physical f oz.pos
    (width_price shape rsmall om.pos b pace width f) below

/-- Each residual height at least 54 contains a whole paid progression under
the original compatible rank. -/
theorem paid_at_every_height (h : ℕ) (hh : 54≤h) :
    ∃ j₀ s, 0 < s ∧ ∀ t, let j := j₀+s*t
      ∃ m, Odd m ∧ crestResidualX13 j=2^h*m ∧
        (∀ {P : ℕ→Prop} {W : ℕ→ℕ}, (∀ n, P n ↔ P (shortcutStep n)) →
          TriplingRaisedWeightCompatible W →
          TriplingAgreementBelowWith W P (residualParent13 j) →
          (P (residualParent13 j) ↔ P (9*residualParent13 j-1))) := by
  let q := (h-3)/3
  let r := (h-3)%3
  let L := (17*q+99)/100
  let k := L+allowance r
  have shape : h=3+3*q+r := by dsimp [q,r]; omega
  have rsmall : r < 3 := Nat.mod_lt _ (by decide)
  have pace : 17*q≤100*L := by dsimp [L]; omega
  obtain ⟨j₀,all⟩ := paid_at_exact_width h q r L k hh shape rsmall pace le_rfl
  refine ⟨j₀,2^(h-54+k+1),by positivity,fun t => ?_⟩
  have e : h-54+k+1=h-54+(k+1) := by omega
  rw [e]
  obtain ⟨m,_,om,_,phys,_,_,agree⟩ := all t
  exact ⟨m,om,phys,agree⟩

#print axioms parent_agreement_of_width
#print axioms paid_at_exact_width
#print axioms paid_at_every_height

end CollatzConjecture.TriplingClockThirteenSevenReceiver
