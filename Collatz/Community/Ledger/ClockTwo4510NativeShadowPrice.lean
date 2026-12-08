import Collatz.Community.Ledger.ClockTwo4510NestedExit

namespace CollatzConjecture.ClockTwo4510NativeShadowPrice
open Function
set_option exponentiation.threshold 2048

/-! The signed numerator step, odd count, and backwards interval below are taken
from TriplingSignedShadow. The native matching and price arguments follow them. -/

/-- Numerator shortcut at the fixed odd denominator D. -/
def scaledStep (D x : ℤ) := if x % 2 = 0 then x/2 else (3*x+D)/2

def ones (D : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, x => (if x%2=0 then 0 else 1)+ones D n (scaledStep D x)

theorem ones_le (D x : ℤ) (n : ℕ) : ones D n x ≤ n := by
  induction n generalizing x with
  | zero => simp [ones]
  | succ n ih =>
    have := ih (scaledStep D x)
    rw [ones]
    split <;> omega

private theorem signed_twice (D x : ℤ) (hD : D%2=1) :
    2*scaledStep D x = if x%2=0 then x else 3*x+D := by
  unfold scaledStep
  split <;> omega

/-- Each remaining even departure can at most double the absolute value on reversal. -/
theorem back_interval (D x : ℤ) (n : ℕ) (hD : D%2=1) (hp : 0<D)
    (h : (scaledStep D)^[n] x = -D) :
    -(2:ℤ)^(n-ones D n x)*D ≤ x ∧ x ≤ -D := by
  induction n generalizing x with
  | zero => simpa [ones] using (le_antisymm_iff.mp (show x=-D by simpa using h)).symm
  | succ n ih =>
    rw [iterate_succ_apply] at h
    obtain ⟨hl,hu⟩ := ih _ h
    have hn := ones_le D (scaledStep D x) n
    have H := signed_twice D x hD
    rw [ones]
    by_cases he : x%2=0
    · simp only [he,ite_true,zero_add] at H ⊢
      rw [show n+1-ones D n (scaledStep D x)=(n-ones D n (scaledStep D x))+1 by omega,pow_succ]
      constructor <;> nlinarith
    · simp only [ite_eq_right he] at H ⊢
      rw [show n+1-(1+ones D n (scaledStep D x))=n-ones D n (scaledStep D x) by omega]
      omega

theorem three_pow_odd (k : ℕ) : ((3:ℤ)^k)%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Int.mul_emod,ih]; decide

/-- A signed parent with numerator -A and denominator 3^s. The signed word
ends at -1 and its affine displacement matches the native fixed-point tangent
after l additional laps there and R laps on the target side. -/
def NativeMatch (upper : Bool) (c A s q t l R : ℕ) : Prop :=
  let j := if upper then 2 else 0
  let D := (3:ℤ)^s
  let x := if upper then -(9*(A:ℤ)+D) else -(A:ℤ)
  (scaledStep D)^[t] x = -D ∧
    3^(ones D t x+l+j)*2^R*(3^s*c+A) = 2^(t+l)*3^(R+s)*(q+1)

private theorem gradeBound {i j a b : ℕ} (unit : ¬3∣b)
    (eqn : 3^i*a=3^j*b) : i≤j := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at eqn
      exact False.elim (unit ⟨_,eqn.symm⟩)
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      simp only [pow_succ',Nat.mul_assoc] at eqn
      have sub : 3^i*a=3^j*b := by omega
      have := ih sub
      omega

private theorem tangent {b E l R j d s Q : ℕ} (unit : ¬3∣Q)
    (eqn : 3^(b+l+j)*2^R*d=2^(b+E+l)*3^(R+s)*(3*Q)) :
    2^E*2^(s+1)*Q ≤ 2^j*d := by
  have non : ¬3∣2^(b+E+l)*Q := by
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact (by decide : ¬(3:ℕ)∣2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact unit h
  have form : 3^(b+l+j)*(2^R*d)=3^(R+s+1)*(2^(b+E+l)*Q) := by
    calc
      _ = 3^(b+l+j)*2^R*d := by ring
      _ = _ := eqn
      _ = _ := by rw [pow_succ];ring
  have bound := gradeBound non form
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le bound
  rw [hv,pow_add 3 (b+l+j) v] at form
  have eq : 2^R*d=3^v*(2^(b+E+l)*Q) := by
    exact Nat.mul_left_cancel (by positivity : 0<3^(b+l+j)) (by simpa [Nat.mul_assoc] using form)
  have sm : 2^v≤3^v := Nat.pow_le_pow_left (by decide) _
  have bal : v+(b+E+l)+j=R+E+(s+1) := by omega
  apply Nat.le_of_mul_le_mul_left (c:=2^R) _ (by positivity)
  calc
    2^R*(2^E*2^(s+1)*Q) = 2^(v+(b+E+l)+j)*Q := by rw [bal,pow_add,pow_add];ring
    _ = 2^j*(2^v*(2^(b+E+l)*Q)) := by rw [pow_add,pow_add];ring
    _ ≤ 2^j*(3^v*(2^(b+E+l)*Q)) := by gcongr
    _ = 2^R*(2^j*d) := by rw [←eq];ring
/-- Either orientation of a native match satisfies this lower bound. -/
theorem rationalNativePrice (upper : Bool) (c A s q t l R Q : ℕ)
    (cp : 0<c) (third : q+1=3*Q) (unit : ¬3∣Q)
    (hit : NativeMatch upper c A s q t l R) :
    2^s*(q+1) ≤ 6*3^s*c := by
  let D := (3:ℤ)^s
  let x := if upper then -(9*(A:ℤ)+D) else -(A:ℤ)
  let b := ones D t x
  let E := t-b
  have total : t=b+E := by have := ones_le D x t; dsimp [b,E];omega
  obtain ⟨endpt,matching⟩ := hit
  change (scaledStep D)^[t] x = -D at endpt
  have back := (back_interval D x t (three_pow_odd s) (by dsimp [D];positivity) endpt).1
  change -((2:ℤ)^E)*D ≤ x at back
  change 3^(b+l+(if upper then 2 else 0))*2^R*(3^s*c+A)=2^(t+l)*3^(R+s)*(q+1) at matching
  rw [third,total] at matching
  have budget := tangent unit matching
  have posE : 0<2^E := by positivity
  have oneE : 1≤2^E := posE
  cases upper with
  | false =>
    have row : A≤2^E*3^s := by
      dsimp [x,D] at back
      have h : (A:ℤ) ≤ (2:ℤ)^E*3^s := by linarith
      exact_mod_cast h
    simp only [Bool.false_eq_true,ite_false,pow_zero,one_mul] at budget
    have more : 3^s*c ≤ 2^E*(3^s*c) := by simpa using Nat.mul_le_mul_right (3^s*c) oneE
    have small : 2^(s+1)*Q ≤ 3^s*(c+1) := by
      apply Nat.le_of_mul_le_mul_left (c:=2^E) _ posE
      nlinarith only [budget,row,more]
    have endb : 3^s≤3^s*c := by simpa using Nat.mul_le_mul_left (3^s) cp
    rw [third];rw [pow_succ] at small;nlinarith only [small,endb,Nat.zero_le (3^s*c)]
  | true =>
    have row : 9*A+3^s≤2^E*3^s := by
      dsimp [x,D] at back
      have h : 9*(A:ℤ)+3^s ≤ (2:ℤ)^E*3^s := by linarith
      exact_mod_cast h
    simp only [ite_true,show (2:ℕ)^2=4 by decide] at budget
    have expand : 2^E*(9*c-1)≥9*c-1 := by
      simpa using Nat.mul_le_mul_right (9*c-1) oneE
    have more := Nat.mul_le_mul_right (3^s) expand
    have nc : 9*c-1+1=9*c := by omega
    have small : 9*(2^(s+1)*Q) ≤ 36*3^s*c := by
      apply Nat.le_of_mul_le_mul_left (c:=2^E) _ posE
      nlinarith only [budget,row,more,congrArg (fun z => z*3^s) nc,
        congrArg (fun z => 2^E*(z*3^s)) nc]
    rw [third];rw [pow_succ] at small;nlinarith only [small]

private theorem scaledParent {B A k u v : ℕ}
    (row : 729*B+4370=16384*A) (outer : A=2^(3*336+2)*v)
    (inner : 3^(2*336+4)*v=1+2^(k+2)*u) :
    3^682*B < 2^1026*2^k*u := by
  change A=2^1010*v at outer
  change 3^676*v=1+2^(k+2)*u at inner
  have eq : 3^682*B+4370*3^676=2^1024+2^1026*(2^k*u) := by
    calc
      _ = 3^676*(729*B+4370) := by
        rw [show (3:ℕ)^682=3^676*729 by decide +kernel];ring
      _ = 3^676*(16384*(2^1010*v)) := by rw [row,outer]
      _ = 2^1024*(3^676*v) := by
        rw [show (2:ℕ)^1024=16384*2^1010 by decide +kernel];ring
      _ = _ := by
        rw [inner,pow_add 2 k 2,show (2:ℕ)^1026=2^1024*4 by decide +kernel]
        ring
  have con : 2^1024<4370*3^676 := by decide +kernel
  have sm : 3^682*B+2^1024 < 2^1026*(2^k*u)+2^1024 := by
    calc
      _ < 3^682*B+4370*3^676 := Nat.add_lt_add_left con _
      _ = _ := eq.trans (Nat.add_comm ..)
  simpa only [Nat.add_lt_add_iff_right,Nat.mul_assoc] using sm

private theorem physicalBarrier {B A k u v q s : ℕ} (bound : s≤k+86)
    (row : 729*B+4370=16384*A) (outer : A=2^(3*336+2)*v)
    (inner : 3^(2*336+4)*v=1+2^(k+2)*u) (quarter : 4*q+1=3^k*u) :
    6*3^s*B < 2^s*(q+1) := by
  have sz := scaledParent row outer inner
  have coeff : 24*3^86*2^1026<2^86*3^682 := by decide +kernel
  have sm : 24*3^86*B < 2^86*2^k*u := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^682)
    calc
      _ = (24*3^86)*(3^682*B) := by ring
      _ < (24*3^86)*(2^1026*2^k*u) := Nat.mul_lt_mul_of_pos_left sz (by positivity)
      _ = (24*3^86*2^1026)*(2^k*u) := by ring
      _ ≤ (2^86*3^682)*(2^k*u) := Nat.mul_le_mul_right _ coeff.le
      _ = _ := by ring
  have top : 24*3^(k+86)*B < 2^(k+86)*(3^k*u) := by
    rw [pow_add 3 k 86,pow_add 2 k 86]
    calc
      _ = 3^k*(24*3^86*B) := by ring
      _ < 3^k*(2^86*2^k*u) := Nat.mul_lt_mul_of_pos_left sm (by positivity)
      _ = _ := by ring
  rw [←quarter] at top
  have tq : 6*3^(k+86)*B<2^(k+86)*(q+1) := by
    nlinarith only [top,Nat.zero_le (2^(k+86))]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le bound
  rw [hj,pow_add 3 s j,pow_add 2 s j] at tq
  have poword : 2^j≤3^j := Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  calc
    _ ≤ 3^j*(6*3^s*B) := Nat.mul_le_mul_right _ poword
    _ = 6*(3^s*3^j)*B := by ring
    _ < _ := tq
    _ = _ := by ring

/-- Every native fixed-point match at the physical low row either costs at
least the original parent size or needs denominator depth at least k+87. -/
theorem nativeShadowDenominator (upper : Bool) (c A s q t l R k u v j : ℕ)
    (cp : 0<c) (hk : 2≤k)
    (outer : 820736+839808*j=2^(3*336+2)*v)
    (inner : 3^(2*336+4)*v=1+2^(k+2)*u) (quarter : 4*q+1=3^k*u)
    (hit : NativeMatch upper c A s q t l R) :
    (18445726 + 18874368 * j < c) ∨ (k + 87 ≤ s) := by
  by_cases deep : k + 87 ≤ s
  · exact Or.inr deep
  left
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
  have qr : 4*q+1=9*(3^i*u) := by rw [quarter,hi,pow_add];ring
  have qm : q%9=2 := by clear * - qr; omega
  let Q := (q+1)/3
  have fac : q+1=3*Q := by dsimp [Q];clear * - qm;omega
  have unit : ¬3∣Q := by dsimp [Q];clear * - qm;omega
  have cost := rationalNativePrice upper c A s q t l R Q cp fac unit hit
  have bar := physicalBarrier (s:=s) (by clear * - deep;omega) (B:=18445726+18874368*j)
    (by ring : 729*(18445726+18874368*j)+4370=16384*(820736+839808*j)) outer inner quarter
  apply Nat.lt_of_mul_lt_mul_left (a:=6*3^s)
  exact bar.trans_le cost

-- Original low-row light test from ClockTwo4510NestedExit.
private theorem reject {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (d : n%8=6) (a : n%81≠1) (b : n%81≠64) : W n ≤ n := by
  have ext : extendedTriplingWeight n=n := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%8192≠2031),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%16≠1),
        ite_eq_right (reject (k:=81) (by decide) a : n%4782969≠1),
        ite_eq_right (reject (k:=81) (by decide) b : n%4782969≠4782952),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627759),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627768),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627775),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠0),one_mul]
  exact hw.2.2 n ext (Or.inl (by omega)) (by omega)

/-- On the physical original light lattice an integral signed gate of either orientation
cannot satisfy the strict original rank. -/
theorem integralNativeGateNotCheaper (upper : Bool) {W : ℕ→ℕ}
    (hw : TriplingRaisedWeightCompatible W) (c A q t l R k u v j : ℕ)
    (cp : 0<c) (hk : 2≤k)
    (outer : 820736+839808*j=2^(3*336+2)*v)
    (inner : 3^(2*336+4)*v=1+2^(k+2)*u) (quarter : 4*q+1=3^k*u)
    (trit : (18445726+18874368*j)%81=10)
    (hit : NativeMatch upper c A 0 q t l R) :
    W (18445726+18874368*j) < W c := by
  rcases nativeShadowDenominator upper c A 0 q t l R k u v j cp hk outer inner quarter hit with
    big | deep
  · have cheap := light hw (n:=18445726+18874368*j) (by clear * - j;omega)
      (by clear * - trit;omega) (by clear * - trit;omega)
    exact cheap.trans_lt (big.trans_le ((extendedTriplingWeight_ge c).trans (hw.1 c)))
  · clear * - deep;omega

#print axioms rationalNativePrice
#print axioms nativeShadowDenominator
#print axioms integralNativeGateNotCheaper
end CollatzConjecture.ClockTwo4510NativeShadowPrice
