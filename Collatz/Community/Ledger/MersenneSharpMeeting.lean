import Collatz.Community.Ledger.MersenneResidues

/-!
# Necessity at the first possible synchronous meeting of two repunits

If v₂(m)=h, a positive earlier repunit meets X m at h+1 exactly when
Certified h holds. The window through h was ruled out in MersenneResidues.
An index gap r forces 2*r+1 odd steps. The prefix immediately before
the last odd step recovers the certificate, with its extra delay set to zero.
-/
namespace CollatzConjecture.MersenneResidues

/-- At the first possible meeting, size alone determines the odd-step count. -/
theorem sharp_count {m j h a C : ℕ} (hj : 0 < j) (lt : j < m) (val : ExactTwos m h)
    (hc : C < 3^(h+1)) (e : 3^a * X j + C = 3*X m + 2^h) :
    a = 2*(m-j)+1 := by
  have hm : h+1 ≤ m :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_of_dvd (hj.trans lt) val.1)
  have size : 3^m ≤ X m := by
    have nine : 9 ≤ 3^m :=
      Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ m)
    have sq : (3:ℕ)^m * 3^m = 8 * X m + 1 := by
      rw [← pow_two, ← pow_mul, mul_comm m, pow_mul, show (3:ℕ)^2 = 9 by decide, X_eq]
    have := Nat.mul_le_mul_right (3^m) nine
    omega
  have small := (Nat.pow_le_pow_right (by decide : 0 < 3) hm).trans size
  have two : 2^h ≤ X m :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_succ h)).trans small)
  let r := m-j
  have splitX : X m = X r + 3^(2*r) * X j := by
    rw [pow_mul, show (3:ℕ)^2 = 9 by decide, X_eq, ← X_add, Nat.sub_add_cancel lt.le]
  have lower : 2*r < a := by
    by_contra! ha
    have pos : 0 < (2:ℕ)^h := Nat.pow_pos (by decide)
    have := Nat.mul_le_mul_right (X j) (Nat.pow_le_pow_right (by decide : 0 < 3) ha)
    omega
  have upper : a < 2*r+2 := by
    by_contra! ha
    have pos : 0 < X j := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      change 0 < 9*X k+1
      omega
    have tail : 8*X r+1 ≤ 3^(2*r) * X j := by
      rw [← X_eq, pow_mul, show (3:ℕ)^2 = 9 by decide]
      exact Nat.le_mul_of_pos_right _ pos
    have high := Nat.mul_le_mul_right (X j) (Nat.pow_le_pow_right (by decide : 0 < 3) ha)
    rw [pow_add, mul_comm _ (3^2), mul_assoc, show (3:ℕ)^2 = 9 by decide] at high
    omega
  omega

end CollatzConjecture.MersenneResidues


namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def sharpOdds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => if Even x then sharpOdds n (T x) else sharpOdds n (T x) + 1

theorem sharp_succ (n x : ℕ) :
    sharpOdds (n+1) x = sharpOdds n x + if Even (T^[n] x) then 0 else 1 := by
  induction n generalizing x with
  | zero =>
    rw [sharpOdds,sharpOdds,iterate_zero_apply]
    split <;> rfl
  | succ n ih =>
    conv_rhs => lhs; rw [sharpOdds]
    rw [sharpOdds,iterate_succ_apply]
    rw [ih (T x)]
    split_ifs <;> omega

theorem sharp_le (n x : ℕ) : sharpOdds n x ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [sharp_succ];split <;> omega

private theorem odd_twice {x : ℕ} (p : ¬Even x) : 2*T x=3*x+1 := by
  rw [shortcutStep,ite_eq_right p]
  rw [Nat.even_iff] at p
  omega

private theorem even_twice {x : ℕ} (p : Even x) : 2*T x=x := by
  rw [shortcutStep,ite_eq_left p]
  rw [Nat.even_iff] at p
  omega

theorem sharp_affine (n x : ℕ) :
    ∃ C : ℕ, 2^n*T^[n] x=3^(sharpOdds n x)*x+C ∧ C+2^n ≤ 3^n := by
  induction n with
  | zero => exact ⟨0, by simp [sharpOdds]⟩
  | succ n ih =>
    obtain ⟨C,e,p⟩ := ih
    rw [iterate_succ_apply',sharp_succ,pow_succ,pow_succ,mul_assoc]
    by_cases h : Even (T^[n] x)
    · rw [ite_eq_left h,Nat.add_zero,even_twice h]
      exact ⟨C,e,by omega⟩
    rw [ite_eq_right h,pow_succ,odd_twice h]
    refine ⟨3*C+2^n,?_,by omega⟩
    rw [mul_add,mul_one,mul_left_comm (2^n) 3,e]
    ring

theorem last_odd {n x r : ℕ} (eq : sharpOdds n x=r+1) :
    ∃ t q : ℕ, n=t+1+q ∧ sharpOdds t x=r ∧ ¬Even (T^[t] x) ∧
      2^q * T^[n] x = T (T^[t] x) := by
  induction n with
  | zero => simp [sharpOdds] at eq
  | succ n ih =>
    rw [sharp_succ] at eq
    by_cases ev : Even (T^[n] x)
    · rw [ite_eq_left ev,Nat.add_zero] at eq
      obtain ⟨t,q,f,g,a,b⟩ := ih eq
      refine ⟨t,q+1,by omega,g,a,?_⟩
      rw [pow_succ,mul_assoc,iterate_succ_apply',even_twice ev,b]
    · rw [ite_eq_right ev] at eq
      exact ⟨n,0,by omega,by omega,ev,by rw [pow_zero,one_mul,iterate_succ_apply']⟩

end CollatzConjecture.MersenneResidues

namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep

/-- Once the odd count is known, the offset computation returns the exact
    signed difference between the iterate and the reference value. -/
theorem offset_recover {s r : ℕ} {c : ℤ} {z y : ℕ}
    (hz : (3:ℤ)^r*y = (2:ℤ)^s*z+c) (h : sharpOdds s y = r) :
    offset s r c = some ((T^[s] y : ℤ) - z) := by
  induction s generalizing r c y with
  | zero =>
    change 0 = r at h
    subst r
    simp only [pow_zero, one_mul] at hz
    change some c = some ((y:ℤ)-z)
    congr 1
    omega
  | succ s ih =>
    rw [iterate_succ_apply, offset.eq_def]
    simp only
    rw [sharpOdds] at h
    rw [pow_succ', mul_assoc] at hz
    have odd : Odd ((3:ℤ)^r) := (show Odd (3:ℤ) from ⟨1, by decide⟩).pow
    obtain ⟨a, ha⟩ := odd
    have par : (y:ℤ) % 2 = c % 2 := by
      rw [ha, add_mul, mul_assoc] at hz
      omega
    by_cases hy : Even y
    · rw [ite_eq_left hy] at h
      have he := Nat.even_iff.mp hy
      rw [ite_eq_left (show c % 2 = 0 by omega)]
      have step : 2*(T y:ℤ) = y := by
        rw [shortcutStep, ite_eq_left hy]
        omega
      have eq : 2*((3:ℤ)^r*T y) = 3^r*y := by rw [mul_left_comm, step]
      exact ih (by omega : (3:ℤ)^r*T y = (2:ℤ)^s*z+c/2) h
    · rw [ite_eq_right hy] at h
      have ho := mt Nat.even_iff.mpr hy
      rw [ite_eq_right (show c % 2 ≠ 0 by omega)]
      cases r with
      | zero => omega
      | succ j =>
        have step : 2*(T y:ℤ) = 3*y+1 := by
          rw [shortcutStep, ite_eq_right hy]
          omega
        have eq : 2*((3:ℤ)^j*T y) = 3^(j+1)*y+3^j := by
          rw [mul_left_comm, step, pow_succ]
          ring
        exact ih (by omega : (3:ℤ)^j*T y = (2:ℤ)^s*z+(c+3^j)/2) (Nat.succ.inj h)

end CollatzConjecture.MersenneResidues


namespace CollatzConjecture.MersenneResidues
open Function
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
private theorem sharp_halves (h u : ℕ) : T^[h] (2^h*u) = u := by
  induction h with
  | zero => simp
  | succ h ih =>
    have ev : Even (2*(2^h*u)) := ⟨2^h*u, by omega⟩
    have step := even_twice ev
    have st : T (2*(2^h*u)) = 2^h*u := Nat.eq_of_mul_eq_mul_left (by decide) step
    rw [pow_succ',mul_assoc,iterate_succ_apply,st,ih]

theorem sharp_terminal {m h j : ℕ}
    (val : ExactTwos m h) (hj : 0 < j) (lt : j < m)
    (hit : T^[h+1] (X j) = T^[h+1] (X m)) :
    sharpOdds (h+1) (X j) = 2*(m-j)+1 ∧
    ∃ u : ℕ, X m=2^h*u ∧ T^[h] (X m)=u ∧ 2*T^[h+1] (X j)=3*u+1 := by
  obtain ⟨u,hu⟩ := (X_dvd_iff _ _).mpr val.1
  have odd : ¬Even u := by
    rintro ⟨v,hv⟩
    exact val.2 ((X_dvd_iff _ _).mp ⟨v,by rw [hu,hv,pow_succ,mul_assoc,two_mul]⟩)
  have e : T^[h] (X m) = u := by rw [hu,sharp_halves]
  have s : 2*T^[h+1] (X j) = 3*u+1 := by
    rw [hit,iterate_succ_apply',e,odd_twice odd]
  refine ⟨?_,u,hu,e,s⟩
  obtain ⟨C,hC,b⟩ := sharp_affine (h+1) (X j)
  have p : 0 < (2:ℕ)^(h+1) := by positivity
  apply sharp_count hj lt val (by omega : C < 3^(h+1))
  rw [← hC,pow_succ,mul_assoc,s,hu]
  ring

/-- An input-free test of the valuation. The gap r is bounded by
    the available odd departures. Only the time t before the last
    odd departure needs to be tested, with no extra delay parameter. -/
def sharpTest (h : ℕ) : Bool :=
  (List.range (h/2+1)).any fun r =>
    (List.range h).any fun t =>
      let D : ℕ := (2^(h-t)-1)/3
      decide (0 < r ∧ 2*r ≤ t ∧ 3*D+1=2^(h-t) ∧
        offset t (2*r) (-(X r:ℤ))=some (D:ℤ))

theorem test_true {h : ℕ} : sharpTest h = true ↔
    ∃ r t : ℕ, 0 < r ∧ 2*r ≤ t ∧ t < h ∧
      ∃ D : ℕ, 3*D+1=2^(h-t) ∧ offset t (2*r) (-(X r:ℤ))=some (D:ℤ) := by
  simp only [sharpTest,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨r,_,t,b,p,u,d,c⟩
    exact ⟨r,t,p,u,b,_,d,c⟩
  · rintro ⟨r,t,p,u,b,D,d,c⟩
    refine ⟨r,by omega,t,b,p,u,?_⟩
    rw [show (2^(h-t)-1)/3=D by omega]
    exact ⟨d,c⟩

theorem certified_of_test {h : ℕ} (g : sharpTest h = true) : Certified h := by
  obtain ⟨r,t,p,u,b,D,d,c⟩ := test_true.mp g
  have : h < 2^h := Nat.lt_two_pow_self
  exact ⟨r,t,0,h-t,D,p,by omega,by omega,d,by omega,by rw [pow_zero,one_mul]; exact c⟩

/-- The same certificate is necessary for a synchronous meeting at
    the first possible clock. We take s just before the last odd step,
    absorbing all preceding halvings into offset, so e can be zero. -/
theorem test_of_meeting {m h : ℕ} (val : ExactTwos m h)
    (hit : ∃ j : ℕ, 0 < j ∧ j < m ∧ T^[h+1] (X j) = T^[h+1] (X m)) : sharpTest h = true := by
  obtain ⟨j,hj,lt,meet⟩ := hit
  obtain ⟨cnt,u,hu,atH,fin⟩ := sharp_terminal val hj lt meet
  obtain ⟨t,q,time,pre,odd,last⟩ := last_odd cnt
  have bound := sharp_le t (X j)
  have sum : h = t+q := by omega
  have endEq : 3*T^[t] (X j)+1 = 2^q*(3*u+1) := by
    rw [← odd_twice odd,← last,mul_left_comm,fin]
  have qp : 0 < q := by
    by_contra! le
    have no := X_bounded_separation ((X_dvd_iff h m).mpr val.1) lt
      (show t ≤ h by omega) (le_refl h)
    rw [show q=0 by omega,pow_zero,one_mul] at endEq
    exact no (by omega)
  let z := 2^q*u
  have lin : 3*T^[t] (X j)+1 = 3*z+2^q := by
    rw [endEq]
    unfold z
    ring
  let D := T^[t] (X j)-z
  have pos : 0 < (2:ℕ)^q := by positivity
  have ge : z ≤ T^[t] (X j) := by omega
  have d : 3*D+1=2^q := by unfold D; omega
  apply test_true.mpr
  refine ⟨m-j,t,by omega,by omega,by omega,D,by rw [show h-t=q by omega]; exact d,?_⟩
  have scale : (3:ℕ)^(2*(m-j))*X j + X (m-j) = 2^t*z := by
    rw [pow_mul,show (3:ℕ)^2=9 by decide,X_eq,add_comm,← X_add,Nat.sub_add_cancel lt.le,hu]
    rw [sum,pow_add,mul_assoc]
  have scale' : (3:ℤ)^(2*(m-j))*X j + X (m-j) = 2^t*z := by exact_mod_cast scale
  have eq : (3:ℤ)^(2*(m-j))*X j = 2^t*z + -(X (m-j):ℤ) := by omega
  rw [offset_recover eq pre,Option.some.injEq]
  unfold D
  omega

theorem certified_of_meeting {m h : ℕ} (val : ExactTwos m h)
    (hit : ∃ j : ℕ, 0 < j ∧ j < m ∧ T^[h+1] (X j) = T^[h+1] (X m)) : Certified h :=
  certified_of_test (test_of_meeting val hit)

theorem certified_iff_test (h : ℕ) : Certified h ↔ sharpTest h = true := by
  have val : ExactTwos (2^h) h := by
    refine ⟨dvd_refl _,?_⟩
    intro bad
    have a := Nat.le_of_dvd (by positivity : 0 < (2:ℕ)^h) bad
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self h)).not_ge a
  exact ⟨fun c => test_of_meeting val (sharp_meeting val c).2,certified_of_test⟩

theorem sharp_iff {m h : ℕ} (val : ExactTwos m h) :
    (∃ j : ℕ, 0 < j ∧ j < m ∧ T^[h+1] (X j) = T^[h+1] (X m)) ↔ Certified h :=
  ⟨certified_of_meeting val,fun c => (sharp_meeting val c).2⟩

#print axioms sharp_count
#print axioms sharp_terminal
#print axioms offset_recover
#print axioms certified_of_meeting
#print axioms sharp_iff
/-- On bringing a shortcut prefix to denominator 2^L, its leading
    coefficient is odd exactly when the prefix uses all L steps. -/
theorem common_scale {a L : ℕ} (ha : a ≤ L) (x : ℕ) :
    ∃ p c : ℕ, 2^L*T^[a] x=p*x+c ∧ 0 < p ∧ p ≤ 3^L ∧ c ≤ 3^L ∧
      (p%2=1 ↔ a=L) := by
  obtain ⟨d,e,bd⟩ := sharp_affine a x
  let v := 3^(sharpOdds a x)
  let k := 2^(L-a)
  have bound (u : ℕ) (le : u ≤ 3^a) : k*u ≤ 3^L := by
    calc
      _ ≤ 3^(L-a)*3^a := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) le
      _ = _ := by rw [← pow_add,Nat.sub_add_cancel ha]
  have gv : v ≤ 3^a := Nat.pow_le_pow_right (by decide) (sharp_le a x)
  have pos : 0 < (2:ℕ)^a := by positivity
  refine ⟨k*v,k*d,?_,by unfold k v; positivity,bound v gv,bound _ (by omega),?_⟩
  · have sc : 2^L=k*2^a := by unfold k; rw [← pow_add,Nat.sub_add_cancel ha]
    rw [sc,mul_assoc,e,mul_add,mul_assoc k v]
  · by_cases same : a=L
    · have odd : v%2=1 := Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)
      have eq : k=1 := by unfold k;rw [same,Nat.sub_self,pow_zero]
      rw [eq,one_mul,odd]
      exact iff_of_true rfl same
    · obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (show L-a ≠ 0 by omega)
      unfold k
      rw [hw,pow_succ',mul_assoc]
      omega

private theorem leading_parity {m j L p q c d : ℕ}
    (big : L+2 ≤ m) (lt : j < m)
    (pL : p ≤ 3^L) (qL : q ≤ 3^L) (cL : c ≤ 3^L) (dL : d ≤ 3^L) (pos : 0 < q)
    (eq : p*X j+c=q*X m+d) : p%2=q%2 := by
  have scaled : p*9^j+(8*c+q)=q*9^m+(8*d+p) := by
    rw [X_eq,X_eq]
    linarith only [eq]
  have large : 9*3^L < (9:ℕ)^j := by
    by_contra! le
    have u := Nat.mul_le_mul pL le
    have v : 3^L*(9*3^L) = 9*(9:ℕ)^L := by
      rw [mul_left_comm (3^L) 9,← Nat.mul_pow]
    rw [v] at u
    have w := Nat.pow_le_pow_right (by decide : 0 < 9) big
    rw [pow_add] at w
    have t := Nat.le_mul_of_pos_left ((9:ℕ)^m) pos
    have s := Nat.pow_le_pow_left (by decide : 3 ≤ 9) L
    have r : 0 < (9:ℕ)^L := by positivity
    omega
  have front : 8*c+q < 9^j := by omega
  have back : 8*d+p < 9^j := by omega
  have mod := congrArg (· % 9^j) scaled
  have jf : 9^m = 9^(m-j)*9^j := by rw [← pow_add,Nat.sub_add_cancel lt.le]
  rw [jf,← mul_assoc q,Nat.mul_add_mod_self_right,Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt front,Nat.mod_eq_of_lt back] at mod
  omega

/-- Distinct repunits cannot meet at unequal clocks through time m-2. -/
theorem short_synchrony {m j a b : ℕ} (lt : j < m) (big : max a b+2 ≤ m)
    (eq : T^[a] (X j)=T^[b] (X m)) : a=b := by
  obtain ⟨p,c,e,_,pL,cL,pa⟩ := common_scale (le_max_left a b) (X j)
  obtain ⟨q,d,f,pos,qL,dL,qb⟩ := common_scale (le_max_right a b) (X m)
  rw [eq,f] at e
  have par := leading_parity big lt pL qL cL dL pos e.symm
  omega

theorem first_synchrony {m j h a b : ℕ} (val : ExactTwos m h)
    (lt : j < m) (ha : a ≤ h+1) (hb : b ≤ h+1)
    (eq : T^[a] (X j)=T^[b] (X m)) : a=h+1 ∧ b=h+1 := by
  by_cases big : h+3 ≤ m
  · have same := short_synchrony lt (by omega : max a b+2 ≤ m) eq
    have no : ¬a ≤ h := by
      intro le
      exact X_bounded_separation ((X_dvd_iff _ _).mpr val.1) lt le (by omega : b ≤ h) eq
    omega
  have bound := Nat.le_of_dvd (by omega : 0 < m) val.1
  have grow (i : ℕ) : i+3+3 ≤ 2^(i+3) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i.succ+3=i+3+1 by omega,pow_succ]
      omega
  have small : h ≤ 2 := by
    by_contra! bad
    have g := grow (h-3)
    rw [Nat.sub_add_cancel bad] at g
    omega
  have test : ∀ x y : Fin 5, x.val < y.val → ∀ s t : Fin 4,
      T^[s.val] (X x.val) ≠ T^[t.val] (X y.val) := by decide +kernel
  exact False.elim (test ⟨j,by omega⟩ ⟨m,by omega⟩ lt ⟨a,by omega⟩ ⟨b,by omega⟩ eq)

/-- Allowing different clocks on the two starts gives exactly the
    same first-window test as a synchronous meeting. -/
theorem first_window_iff {m h : ℕ} (val : ExactTwos m h) :
    (∃ j a b : ℕ, 0 < j ∧ j < m ∧ a ≤ h+1 ∧ b ≤ h+1 ∧
      T^[a] (X j) = T^[b] (X m)) ↔ Certified h := by
  constructor
  · rintro ⟨j,a,b,p,lt,ha,hb,meet⟩
    obtain ⟨rfl,rfl⟩ := first_synchrony val lt ha hb meet
    exact certified_of_meeting val ⟨j,p,lt,meet⟩
  · intro c
    obtain ⟨j,p,lt,meet⟩ := (sharp_meeting val c).2
    exact ⟨j,h+1,h+1,p,lt,le_rfl,le_rfl,meet⟩

#print axioms short_synchrony
#print axioms first_window_iff

theorem first_window_test {m h : ℕ} (val : ExactTwos m h) :
    (∃ j a b : ℕ, 0 < j ∧ j < m ∧ a ≤ h+1 ∧ b ≤ h+1 ∧
      T^[a] (X j) = T^[b] (X m)) ↔ sharpTest h = true :=
  (first_window_iff val).trans (certified_iff_test h)

#print axioms certified_iff_test
#print axioms first_window_test

/-- A complete finite slice, including the negative answers. -/
theorem clocks_through_64 :
    (List.range 65).filter sharpTest = [4,10,14,18,25,28,46,62] := by
  decide +kernel

#print axioms clocks_through_64
end CollatzConjecture.MersenneResidues
