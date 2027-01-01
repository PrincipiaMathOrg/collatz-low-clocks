import Mathlib.Tactic

namespace CollatzConjecture.OneFamilyCashIntegerTail

def potential (m : ℕ) : ℕ :=
  if 3 ∣ m then 400*m^2 else if 5 ∣ m then 441*m^2 else 450*m^2

theorem potential_double (m : ℕ) : potential (2*m)=4*potential m := by
  have div3 : 3 ∣ 2*m ↔ 3 ∣ m := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    omega
  have div5 : 5 ∣ 2*m ↔ 5 ∣ m := by
    simp only [Nat.dvd_iff_mod_eq_zero]
    omega
  simp only [potential,div3,div5]
  split <;> (try split) <;> ring

theorem potential_le (m : ℕ) : potential m≤450*m^2 := by
  unfold potential
  split <;> (try split) <;> (first | exact le_rfl | omega)

theorem potential_ge (m : ℕ) : 400*m^2≤potential m := by
  unfold potential
  split <;> (try split) <;> (first | exact le_rfl | omega)

theorem potential_at_least_1800 {m : ℕ} (hm : 2≤m) : 1800≤potential m := by
  by_cases same : m=2
  · subst m
    decide
  · have size : 3≤m := by omega
    have square : 9≤m^2 := Nat.pow_le_pow_left size 2
    exact (by omega : 1800≤400*m^2).trans (potential_ge m)

theorem potential_odd_inverse {m n : ℕ} (hm : 2≤m) (move : 3*n=2*m+1) :
    2≤n ∧ 2*potential n≤potential m := by
  have n2 : 2≤n := by omega
  refine ⟨n2,?_⟩
  by_cases small : m<10
  · obtain eq|eq : m=4 ∨ m=7 := by omega
    · have nn : n=3 := by omega
      subst m
      subst n
      decide
    · have nn : n=5 := by omega
      subst m
      subst n
      decide
  · have nonthree : ¬3∣m := by
      simp only [Nat.dvd_iff_mod_eq_zero]
      omega
    have lower : 441*m^2≤potential m := by
      unfold potential
      rw [ite_eq_right nonthree]
      split <;> (first | exact le_rfl | omega)
    have ratio : 10*n≤7*m := by omega
    have square : 100*n^2≤49*m^2 := by
      have bounds := Nat.mul_le_mul ratio ratio
      nlinarith only [bounds]
    calc
      2*potential n ≤ 2*(450*n^2) := Nat.mul_le_mul_left _ (potential_le n)
      _ ≤ 441*m^2 := by omega
      _ ≤ potential m := lower

inductive IntegerTail : ℕ → ℕ → ℕ → ℕ → Prop
  | nil (a : ℕ) : IntegerTail 0 0 a a
  | double {h j a z : ℕ} : IntegerTail h j (2*a) z → IntegerTail (h+1) j a z
  | odd {h j a next z : ℕ} :
      3*next=2*a+1 → IntegerTail h j next z → IntegerTail h (j+1) a z

theorem integer_tail_potential {h j a z : ℕ}
    (halvesOdds : IntegerTail h j a z) (positive : 2≤a) :
    2≤z ∧ 2^j*potential z≤4^h*potential a := by
  induction halvesOdds with
  | nil => exact ⟨positive,by simp⟩
  | @double h j a z tail ih =>
    obtain ⟨zp,bound⟩ := ih (by omega)
    refine ⟨zp,bound.trans_eq ?_⟩
    rw [potential_double,pow_succ]
    ring
  | @odd h j a next z division tail ih =>
    obtain ⟨np,stepBound⟩ := potential_odd_inverse positive division
    obtain ⟨zp,bound⟩ := ih np
    refine ⟨zp,?_⟩
    calc
      2^(j+1)*potential z = 2*(2^j*potential z) := by rw [pow_succ]; ring
      _ ≤ 2*(4^h*potential next) := Nat.mul_le_mul_left _ bound
      _ = 4^h*(2*potential next) := by ring
      _ ≤ 4^h*potential a := Nat.mul_le_mul_left _ stepBound

theorem integer_tail_odds_bound {f h j a z : ℕ}
    (initialBound : a≤2^f) (a2 : 2≤a) (tail : IntegerTail h j a z) :
    j+2≤2*(f+h) := by
  obtain ⟨z2,invariant⟩ := integer_tail_potential tail a2
  have powerBound : 2^j*1800≤450*4^(f+h) := calc
    2^j*1800 ≤ 2^j*potential z := Nat.mul_le_mul_left _ (potential_at_least_1800 z2)
    _ ≤ 4^h*potential a := invariant
    _ ≤ 4^h*(450*a^2) := Nat.mul_le_mul_left _ (potential_le a)
    _ ≤ 4^h*(450*(2^f)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left initialBound _))
    _ = 450*4^(f+h) := by
      have square : (4:ℕ)^f=(2^f)^2 := calc
        (4:ℕ)^f = (2^2)^f := rfl
        _ = (2^f)^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      rw [pow_add,square]
      ring
  have exponent : 2^(j+2)≤2^(2*(f+h)) := by
    rw [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp exponent

/-- The coefficient 2 is attained by arbitrarily long exact integer
tails: the signed negative cycle is 5 → 10 → 7 → 5 in reverse. -/
theorem integer_tail_cycle (r : ℕ) : IntegerTail r (2*r) 5 5 := by
  induction r with
  | zero => exact .nil 5
  | succ r ih =>
    have atSeven : IntegerTail r (2*r+1) 7 5 := .odd (by decide) ih
    have atTen : IntegerTail r (2*r+1+1) 10 5 := .odd (by decide) atSeven
    rw [show 2*(r+1)=2*r+1+1 by omega]
    exact .double atTen

#print axioms integer_tail_cycle
#print axioms potential_odd_inverse
#print axioms integer_tail_potential
#print axioms integer_tail_odds_bound
end CollatzConjecture.OneFamilyCashIntegerTail

namespace CollatzConjecture.OneFamilyCashIntegerTail

/-- Signed dyadic magnitude starts at a / 2^d and ends at the integer z.
Each inverse step lowers the displayed denominator exponent once. -/
inductive FractionPrefix : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (a : ℕ) : FractionPrefix 0 0 0 a a
  | double {f j d a z : ℕ} :
      FractionPrefix f j d a z → FractionPrefix (f+1) j (d+1) a z
  | odd {f j d a next z : ℕ} :
      3*next=a+2^d → FractionPrefix f j d next z →
        FractionPrefix f (j+1) (d+1) a z

theorem prefix_length {f j d a z : ℕ} (trail : FractionPrefix f j d a z) :
    f+j=d := by
  induction trail <;> omega

theorem prefix_positive {f j d a z : ℕ} (trail : FractionPrefix f j d a z) (positive : 0<a) :
    0<z := by
  induction trail with
  | nil => exact positive
  | double _ ih => exact ih positive
  | @odd f j d a next z move rest ih =>
    have scale : 0<(2:ℕ)^d := by positivity
    exact ih (by omega)

theorem prefix_size {f j d a z M : ℕ} (trail : FractionPrefix f j d a z)
    (one : 0<M) (bound : a≤2^d*M) :
    z≤2^f*M := by
  induction trail generalizing M with
  | nil => simpa using bound
  | @double f j d a z rest ih =>
    calc
      z ≤ 2^f*(2*M) := ih (by omega) (by simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm] using bound)
      _ = 2^(f+1)*M := by rw [pow_succ]; ring
  | @odd f j d a next z move rest ih =>
    have scale : 2^d≤2^d*M := Nat.le_mul_of_pos_right _ one
    have two : a≤2*(2^d*M) := bound.trans_eq (by rw [pow_succ]; ring)
    exact ih one (by omega)

theorem prefix_to_one_shape {f j d a z : ℕ} (trail : FractionPrefix f j d a z) :
    a%2=1 → z=1 → a=1 ∧ j≤1 ∧ (d≤1 → j=0) := by
  induction trail with
  | nil => intro _ endOne; exact ⟨endOne,by decide,fun _ => rfl⟩
  | @double f j d a z rest ih =>
    intro aOdd endOne
    obtain ⟨aa,small,limited⟩ := ih aOdd endOne
    exact ⟨aa,small,fun d1 => limited (by omega)⟩
  | @odd f j d a next z move rest ih =>
    intro aOdd endOne
    cases d with
    | zero =>
      cases rest
      simp only [pow_zero] at move
      omega
    | succ d =>
      have doubled : (2:ℕ)^(d+1)=2*2^d := by rw [pow_succ]; ring
      have evenNext : next%2=1 := by omega
      obtain ⟨nn,small,limited⟩ := ih evenNext endOne
      have dd : d=0 := by
        by_contra hd
        have p : 2≤(2:ℕ)^d := by
          obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
          rw [pow_succ]
          have pp : 0<(2:ℕ)^e := by positivity
          omega
        omega
      subst d
      have jj := limited (by decide)
      have aa : a=1 := by omega
      exact ⟨aa,by omega,by omega⟩

theorem normalized_cash_receiver_odds {tau R j : ℕ}
    (margin : R+2≤tau)
    (splitPath : j<tau ∨ ∃ f j₀ h j₁ m z,
      R=f+h ∧ j=j₀+j₁ ∧ FractionPrefix f j₀ tau 1 m ∧ IntegerTail h j₁ m z) :
    j+1≤tau+2*R := by
  rcases splitPath with shortWord | ⟨f,j₀,h,j₁,m,z,halves,odds,initial,tail⟩
  · omega
  have mPos := prefix_positive initial (by decide)
  have size := prefix_size initial (M:=1) (by decide) (by simp only [Nat.mul_one]; exact Nat.succ_le_of_lt (by positivity))
  simp only [Nat.mul_one] at size
  have len := prefix_length initial
  have m2 : 2≤m := by
    by_contra small
    have mOne : m=1 := by omega
    subst m
    have shape := prefix_to_one_shape initial (by decide) rfl
    omega
  have f1 : 1≤f := by
    by_contra noHalves
    have fZero : f=0 := by omega
    simp [fZero] at size
    omega
  have bound := integer_tail_odds_bound size m2 tail
  omega

theorem cash_exponent_inequality {H j : ℕ}
    (fee : (4*196609)*2^(j+H)<3^j) :
    200*H+3917<117*j := by
  cases j with
  | zero =>
    have high : 0<(2:ℕ)^H := by positivity
    simp only [Nat.zero_add,pow_zero] at fee
    omega
  | succ j =>
    have lower : 3*2^(j+1+H+18)<3^(j+1) := calc
      3*2^(j+1+H+18) = (3*2^18)*2^(j+1+H) := by rw [pow_add]; ring
      _ < (4*196609)*2^(j+1+H) := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ < 3^(j+1) := fee
    have lowerDiv : (2:ℕ)^(j+1+H+18)<3^j := by
      have factor : (3:ℕ)^(j+1)=3*3^j := by rw [pow_succ]; ring
      rw [factor] at lower
      exact Nat.lt_of_mul_lt_mul_left lower
    have exactPow := Nat.pow_lt_pow_left lowerDiv (show 200≠0 by decide)
    have rightRatio : (3:ℕ)^200≤2^317 := by decide +kernel
    have exponents : (2:ℕ)^((j+1+H+18)*200)<2^(317*j) := calc
      (2:ℕ)^((j+1+H+18)*200) = (2^(j+1+H+18))^200 := by rw [pow_mul]
      _ < (3^j)^200 := exactPow
      _ = (3^200)^j := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ ≤ (2^317)^j := Nat.pow_le_pow_left rightRatio j
      _ = 2^(317*j) := by rw [pow_mul]
    have orders : (j+1+H+18)*200<317*j :=
      (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp exponents
    omega

theorem normalized_cash_receiver_tau_bound {b a₀ tau R j : ℕ}
    (removed : b=a₀+tau) (margin : a₀+R+20≤b)
    (fee : (4*196609)*2^(j+(a₀+R))<3^j)
    (splitPath : j<tau ∨ ∃ f j₀ h j₁ m z,
      R=f+h ∧ j=j₀+j₁ ∧ FractionPrefix f j₀ tau 1 m ∧ IntegerTail h j₁ m z) :
    200*b+4714<351*tau := by
  have odds := normalized_cash_receiver_odds (by omega) splitPath
  have cash := cash_exponent_inequality fee
  omega

/-- A compatible reverse word on a positive signed dyadic magnitude.
If the exponent reaches zero, the rest is the exact integer tail. -/
inductive DyadicReceiver : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (d a : ℕ) : DyadicReceiver 0 0 d a a
  | double {h j d a z : ℕ} :
      DyadicReceiver h j d a z → DyadicReceiver (h+1) j (d+1) a z
  | odd {h j d a next z : ℕ} :
      3*next=a+2^d → DyadicReceiver h j d next z →
        DyadicReceiver h (j+1) (d+1) a z
  | integer {h j a z : ℕ} : IntegerTail h j a z → DyadicReceiver h j 0 a z

theorem dyadic_receiver_split {H j tau a z : ℕ} (word : DyadicReceiver H j tau a z) :
    H+j<tau ∨ ∃ f j₀ h j₁ m,
      H=f+h ∧ j=j₀+j₁ ∧ FractionPrefix f j₀ tau a m ∧ IntegerTail h j₁ m z := by
  induction word with
  | nil d a =>
    by_cases zero : d=0
    · subst d
      exact .inr ⟨0,0,0,0,a,rfl,rfl,.nil a,.nil a⟩
    · exact .inl (by omega)
  | @double h j d a z rest ih =>
    rcases ih with short|⟨f,j₀,h₁,j₁,m,hh,jj,frac,int⟩
    · exact .inl (by omega)
    · exact .inr ⟨f+1,j₀,h₁,j₁,m,by omega,jj,.double frac,int⟩
  | @odd h j d a next z legal rest ih =>
    rcases ih with short|⟨f,j₀,h₁,j₁,m,hh,jj,frac,int⟩
    · exact .inl (by omega)
    · exact .inr ⟨f,j₀+1,h₁,j₁,m,hh,by omega,.odd legal frac,int⟩
  | @integer h j a z tail =>
    exact .inr ⟨0,0,h,j,a,by simp,by simp,.nil a,tail⟩

theorem dyadic_cash_receiver_tau_bound {b a₀ tau R j z : ℕ}
    (removed : b=a₀+tau) (margin : a₀+R+20≤b)
    (fee : (4*196609)*2^(j+(a₀+R))<3^j)
    (word : DyadicReceiver R j tau 1 z) :
    200*b+4714<351*tau := by
  apply normalized_cash_receiver_tau_bound removed margin fee
  rcases dyadic_receiver_split word with short|long
  · exact .inl (by omega)
  · obtain ⟨f,j₀,h,j₁,m,hEq,jEq,p,t⟩ := long
    exact .inr ⟨f,j₀,h,j₁,m,z,hEq,jEq,p,t⟩

#print axioms prefix_to_one_shape
#print axioms normalized_cash_receiver_odds
#print axioms cash_exponent_inequality
#print axioms normalized_cash_receiver_tau_bound
#print axioms dyadic_receiver_split
#print axioms dyadic_cash_receiver_tau_bound
end CollatzConjecture.OneFamilyCashIntegerTail

namespace CollatzConjecture.OneFamilyCashIntegerTail

def InFiveCycle (m : ℕ) : Prop := m=5 ∨ m=7 ∨ m=10

private theorem double_avoids_cycle {m : ℕ} (off : ¬InFiveCycle m) :
    ¬InFiveCycle (2*m) := by unfold InFiveCycle at *; omega

private theorem inverse_avoids_cycle {m n : ℕ} (off : ¬InFiveCycle m) (move : 3*n=2*m+1) :
    ¬InFiveCycle n := by unfold InFiveCycle at *; omega

private abbrev fullScale : ℕ := 2^9*3^17
private abbrev threeScale : ℕ := 4^17

def offCyclePotential (m : ℕ) : ℕ := if 3∣m then threeScale*m^17 else fullScale*m^17

private theorem off_cycle_double (m : ℕ) :
    offCyclePotential (2*m)=2^17*offCyclePotential m := by
  have div3 : 3∣2*m ↔ 3∣m := by simp only [Nat.dvd_iff_mod_eq_zero]; omega
  simp only [offCyclePotential,div3]
  split <;> rw [mul_pow] <;> ring

private theorem off_cycle_upper (m : ℕ) : offCyclePotential m≤fullScale*m^17 := by
  unfold offCyclePotential
  split
  · exact Nat.mul_le_mul_right _ (by decide)
  · exact le_rfl

private theorem off_cycle_lower {m : ℕ} (pos : 2≤m) :
    fullScale*2^17≤offCyclePotential m := by
  have size : 2^17≤m^17 := Nat.pow_le_pow_left pos 17
  unfold offCyclePotential
  split
  · next div3 =>
      have atLeast : 3≤m := by
        have rem := Nat.dvd_iff_mod_eq_zero.mp div3
        omega
      exact (by decide : fullScale*2^17≤threeScale*3^17).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left atLeast 17))
  · exact Nat.mul_le_mul_left _ size

private theorem off_cycle_odd {m n : ℕ} (pos : 2≤m)
    (off : ¬InFiveCycle m) (move : 3*n=2*m+1) :
    2^9*offCyclePotential n≤offCyclePotential m := by
  by_cases small : m<13
  · have m4 : m=4 := by unfold InFiveCycle at off; omega
    have n3 : n=3 := by omega
    subst m
    subst n
    decide
  · have bound : 13*n≤9*m := by omega
    have raised : 13^17*n^17≤9^17*m^17 := by
      simpa only [mul_pow] using Nat.pow_le_pow_left bound 17
    have ratio : 2^9*n^17≤m^17 := by
      refine Nat.le_of_mul_le_mul_left ?_ (by positivity : (0:ℕ)<9^17)
      calc
        9^17*(2^9*n^17) = (2^9*9^17)*n^17 := by ring
        _ ≤ 13^17*n^17 := Nat.mul_le_mul_right _ (by decide +kernel)
        _ ≤ 9^17*m^17 := raised
    have nonthree : ¬3∣m := by simp only [Nat.dvd_iff_mod_eq_zero]; omega
    have rhs : offCyclePotential m=fullScale*m^17 := by simp [offCyclePotential,nonthree]
    rw [rhs]
    calc
      2^9*offCyclePotential n ≤ 2^9*(fullScale*n^17) :=
        Nat.mul_le_mul_left _ (off_cycle_upper n)
      _ = fullScale*(2^9*n^17) := by ring
      _ ≤ fullScale*m^17 := Nat.mul_le_mul_left _ ratio

theorem off_cycle_integer_tail_potential {h j a z : ℕ}
    (tail : IntegerTail h j a z) (pos : 2≤a) (off : ¬InFiveCycle a) :
    2≤z ∧ 2^(9*j)*offCyclePotential z≤2^(17*h)*offCyclePotential a := by
  induction tail with
  | nil => exact ⟨pos,by simp⟩
  | @double h j a z rest ih =>
    obtain ⟨zp,bound⟩ := ih (by omega) (double_avoids_cycle off)
    refine ⟨zp,bound.trans_eq ?_⟩
    rw [off_cycle_double,show 17*(h+1)=17*h+17 by omega,pow_add]
    ring
  | @odd h j a next z move rest ih =>
    obtain ⟨zp,bound⟩ := ih (by omega) (inverse_avoids_cycle off move)
    refine ⟨zp,?_⟩
    rw [show 9*(j+1)=9*j+9 by omega,pow_add]
    calc
      (2^(9*j)*2^9)*offCyclePotential z =
          2^9*(2^(9*j)*offCyclePotential z) := by ring
      _ ≤ 2^9*(2^(17*h)*offCyclePotential next) := Nat.mul_le_mul_left _ bound
      _ = 2^(17*h)*(2^9*offCyclePotential next) := by ring
      _ ≤ 2^(17*h)*offCyclePotential a := Nat.mul_le_mul_left _ (off_cycle_odd pos off move)

theorem off_cycle_integer_tail_odds_bound {f h j a z : ℕ}
    (size : a≤2^f) (a2 : 2≤a) (off : ¬InFiveCycle a) (tail : IntegerTail h j a z) :
    9*j+17≤17*(f+h) := by
  obtain ⟨zp,invariant⟩ := off_cycle_integer_tail_potential tail a2 off
  have powerBound : fullScale*2^(9*j+17)≤fullScale*2^(17*(f+h)) := calc
    fullScale*2^(9*j+17) = 2^(9*j)*(fullScale*2^17) := by rw [pow_add]; ring
    _ ≤ 2^(9*j)*offCyclePotential z := Nat.mul_le_mul_left _ (off_cycle_lower zp)
    _ ≤ 2^(17*h)*offCyclePotential a := invariant
    _ ≤ 2^(17*h)*(fullScale*a^17) :=
      Nat.mul_le_mul_left _ (off_cycle_upper a)
    _ ≤ 2^(17*h)*(fullScale*(2^f)^17) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 17))
    _ = fullScale*2^(17*(f+h)) := by
      rw [←pow_mul,show 17*(f+h)=17*h+f*17 by ring,pow_add]
      ring
  have numeric := Nat.le_of_mul_le_mul_left powerBound (by positivity : 0<fullScale)
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp numeric

theorem cash_low_tau_forces_five_cycle {b a₀ tau R j z : ℕ}
    (removed : b=a₀+tau) (margin : a₀+R+20≤b)
    (fee : (4*196609)*2^(j+(a₀+R))<3^j)
    (word : DyadicReceiver R j tau 1 z)
    (lowTau : 3042*tau≤1800*b+42075) :
    ∃ f j₀ h j₁ m,
      R=f+h ∧ j=j₀+j₁ ∧ FractionPrefix f j₀ tau 1 m ∧ InFiveCycle m ∧ IntegerTail h j₁ m z := by
  classical
  have cash := cash_exponent_inequality fee
  rcases dyadic_receiver_split word with short|⟨f,j₀,h,j₁,m,hEq,jEq,frac,int⟩
  · omega
  refine ⟨f,j₀,h,j₁,m,hEq,jEq,frac,?_,int⟩
  by_contra off
  have positive := prefix_positive frac (by decide)
  have size := prefix_size frac (M:=1) (by decide)
     (by simp only [Nat.mul_one]; exact Nat.succ_le_of_lt (by positivity))
  simp only [Nat.mul_one] at size
  have length := prefix_length frac
  have m2 : 2≤m := by
    by_contra small
    have mOne : m=1 := by omega
    have shape := prefix_to_one_shape frac (by decide) mOne
    omega
  have f1 : 1≤f := by
    by_contra zero
    have fZero : f=0 := by omega
    simp [fZero] at size
    omega
  have bound := off_cycle_integer_tail_odds_bound size m2 off int
  omega

#print axioms off_cycle_integer_tail_potential
#print axioms off_cycle_integer_tail_odds_bound
#print axioms cash_low_tau_forces_five_cycle
end CollatzConjecture.OneFamilyCashIntegerTail

namespace CollatzConjecture.OneFamilyCashIntegerTail

theorem five_cycle_tail_odds_bound {h j a z : ℕ}
    (onCycle : InFiveCycle a) (tail : IntegerTail h j a z) : j≤2*h+4 := by
  have start : 2≤a ∧ a≤10 := by unfold InFiveCycle at onCycle; omega
  obtain ⟨zp,advance⟩ := integer_tail_potential tail start.1
  have priceBound : potential a≤450*100 :=
    (potential_le a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left start.2 2))
  have cross : 2^j*1800≤4^h*(450*100) := calc
    2^j*1800 ≤ 2^j*potential z := Nat.mul_le_mul_left _ (potential_at_least_1800 zp)
    _ ≤ 4^h*potential a := advance
    _ ≤ 4^h*(450*100) := Nat.mul_le_mul_left _ priceBound
  have strict : (2:ℕ)^j<2^(2*h+5) := by
    rw [pow_add,pow_mul]
    have simplified : (2:ℕ)^j≤25*4^h := by omega
    exact simplified.trans_lt (by
      change 25*4^h<4^h*32
      have pos : 0<(4:ℕ)^h := by positivity
      omega)
  have exponent := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp strict
  omega

theorem cycle_entry_cash_halves_bound {b a₀ tau R j f j₀ h j₁ m z : ℕ}
    (removed : b=a₀+tau) (margin : a₀+R+20≤b)
    (fee : (4*196609)*2^(j+(a₀+R))<3^j)
    (hEq : R=f+h) (jEq : j=j₀+j₁)
    (fractional : FractionPrefix f j₀ tau 1 m) (onCycle : InFiveCycle m)
    (integer : IntegerTail h j₁ m z) :
    200*b+4129+351*f<351*tau := by
  have fracLength := prefix_length fractional
  have tailBound := five_cycle_tail_odds_bound onCycle integer
  have cash := cash_exponent_inequality fee
  omega

#print axioms five_cycle_tail_odds_bound
#print axioms cycle_entry_cash_halves_bound
end CollatzConjecture.OneFamilyCashIntegerTail
