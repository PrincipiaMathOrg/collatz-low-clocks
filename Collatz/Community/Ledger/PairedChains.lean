import Collatz.Community.Ledger.PairedJointOrder
import Collatz.Community.Ledger.OrbitHorizon

/-!
# A start of prescribed ternary depth reaching a strictly earlier C request
The first C start is larger than the original input, yet the request is
strictly cheaper on the original scale.
-/
namespace CollatzConjecture.PairedChains
open PairedOrbitCover PairedGapTransfer Function
local notation "T" => shortcutStep
set_option maxHeartbeats 4000000
set_option maxRecDepth 55000

private theorem hc_clock (I : ℕ) :
    ∃ k : ℕ, 2^(I+63)*2^k*2^22 ≤ 3^(I+63) ∧
      3^(I+63) < 2^(I+63)*2^k*2^23 ∧ k ≤ I+63 := by
  induction I with
  | zero => exact ⟨14,by decide,by decide,by decide⟩
  | succ I ih =>
    obtain ⟨k,a,b,c⟩ := ih
    rw [show I+1+63=I+63+1 by omega]
    simp only [pow_succ 2 (I+63),pow_succ 3 (I+63)]
    by_cases w : 3^(I+63)*3 < 2^(I+63)*2^k*2*2^23
    · refine ⟨k,?_,?_,c.trans (by omega)⟩
      · rw [Nat.mul_right_comm (2^(I+63)) 2,Nat.mul_right_comm _ 2 (2^22)]
        exact (Nat.mul_le_mul_right 2 a).trans (Nat.mul_le_mul_left _ (by decide : 2 ≤ 3))
      rw [Nat.mul_right_comm (2^(I+63)) 2]
      exact w
    refine ⟨k+1,?_,?_,by omega⟩ <;>
      rw [pow_succ 2 k,← Nat.mul_assoc (2^(I+63)*2) (2^k),Nat.mul_right_comm (2^(I+63)) 2]
    · rw [Nat.mul_assoc _ 2 (2^22),show 2*2^22=2^23 by decide]
      exact Nat.le_of_not_gt w
    have h := Nat.mul_lt_mul_of_pos_right b (by decide : 0<3)
    apply lt_of_lt_of_le h
    rw [Nat.mul_right_comm _ 2 (2^23),Nat.mul_right_comm (2^(I+63)*2^k) 2 (2^23),
      Nat.mul_assoc _ 2 2]
    exact Nat.mul_le_mul_left _ (by decide)

private theorem hc_halves (k x : ℕ) : T^[k] (2^k*x)=x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply]
    have e (y : ℕ) : T (2*y)=y := by
      unfold shortcutStep
      rw [ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide)]
    rw [e,ih]

private theorem hc_odd {i n : ℕ} (h : 2^i ∣ n+1) :
    2^i * (T^[i] n + 1) = 3^i * (n+1) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    obtain ⟨r,e⟩ := h
    rw [pow_succ', Nat.mul_assoc] at e
    have a : T n + 1 = 2^i * (3*r) := by
      unfold shortcutStep
      rw [Nat.mul_left_comm _ 3]
      simp only [Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,pow_succ',pow_succ',Nat.mul_assoc,
      ih (n:=T n) ⟨_,a⟩,a,e]
    ring

private theorem hc_linear (x d : ℕ) (p : d%3≠0) (a : ℕ) :
    ∃ l : ℕ, 3^a ∣ x+d*l := by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨l,y,r⟩ := ih
    have extra : ∃ t : ℕ, 3 ∣ y+d*t := by
      by_cases f : y%3=0
      · exact ⟨0,by omega⟩
      by_cases g : (y+d)%3=0
      · exact ⟨1,by omega⟩
      refine ⟨2,Nat.dvd_of_mod_eq_zero ?_⟩
      by_cases i : y%3=1 <;> by_cases h : d%3=1 <;> omega
    obtain ⟨t,v,h⟩ := extra
    refine ⟨l+3^a*t,v,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,r,mul_left_comm d (3^a),← Nat.mul_add,h,pow_succ,
      Nat.mul_assoc]

private theorem hc_unit (k v : ℕ) (u : v%3≠0) : (2^k*v)%3≠0 := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',Nat.mul_assoc]; omega

private theorem hc_price {a k v : ℕ} (o : 0 < v)
    (lo : 2^a*2^k*32 ≤ 3^a) (hi : 3^a < 2^a*2^k*64) :
    3^a*(2^40*(1184256*v)+1) < 2^a*(2^k*C v+1) ∧
      2^a*(2^k*C v+1) < 3^a*C v := by
  let D := 2^a*2^k
  have p : 0<D := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have l : 2^a ≤ D := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have id : 2^a*(2^k*C v+1)=D*C v+2^a := by unfold D; ring
  rw [id]
  constructor
  · apply lt_of_lt_of_le _ (Nat.le_add_right _ _)
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hi.le)
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by unfold C; omega) p
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ lo)
  rw [Nat.mul_assoc (2^a*2^k) 32]
  apply (Nat.add_le_add_left l _).trans_lt
  rw [←Nat.mul_succ]
  exact Nat.mul_lt_mul_of_pos_left (by unfold C; omega) p

theorem hc (I L : ℕ) :
    ∃ c h r : ℕ, ∀ v, 0<v → factor v=257 → 3^h ∣ v+c →
      ∃ n, 2^40*threshold v < n ∧ n<C v ∧
        3^L ∣ n ∧ 2^(I+67) ∣ n+1 ∧ I<r ∧ r ≤ 2*I+151 ∧
        shortcutStep^[r] n=C v ∧ 3^(I+67)*(n+1)=2^r*C v+2^(I+67) := by
  let a := I+67
  obtain ⟨d,p,q,t⟩ := hc_clock (I+4)
  let k := d+17
  have lo : 2^a*2^k*32 ≤ 3^a := by
    unfold k
    rw [pow_add 2 d,←Nat.mul_assoc,Nat.mul_assoc _ (2^17)]
    exact p
  have hi : 3^a < 2^a*2^k*64 := by
    unfold k
    rw [pow_add 2 d,←Nat.mul_assoc,Nat.mul_assoc _ (2^17)]
    exact q
  let A := 2^(a+k+67)
  let D := 3^a + 2^(a+k)*17 - 2^a
  have ua : A%3≠0 := by simpa using hc_unit (a+k+67) 1 (by decide)
  obtain ⟨c,g⟩ := hc_linear D A ua (a+L)
  refine ⟨c,a+L,k+a,?_⟩
  intro v o factorMin w
  let X := 2^a*(2^k*C v+1)
  obtain ⟨en,ex⟩ := hc_price o lo hi
  have big : 3^a ≤ X :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos (2^40*(1184256*v)))).trans en.le
  have e : X + D = A*v+3^a := by
    have b := Nat.pow_le_pow_left (by decide : 2 ≤ (3:ℕ)) a
    have j : X+2^(a+k)*17=A*v+2^a := by
      unfold X A
      rw [Nat.mul_add,Nat.mul_one,Nat.add_right_comm,←Nat.mul_assoc,←pow_add,
        ←Nat.mul_add,show C v+17=2^67*v by unfold C; omega,pow_add 2 (a+k),Nat.mul_assoc]
    unfold D
    omega
  have div : 3^(a+L) ∣ X-3^a := by
    apply (Nat.dvd_add_iff_left g).mpr
    rw [show X-3^a+(D+A*c)=A*(v+c) by rw [Nat.mul_add]; omega]
    exact dvd_mul_of_dvd_right w _
  obtain ⟨u,j⟩ := div
  let n := 3^L*u
  have m : X=3^a*(n+1) := by
    rw [Nat.mul_succ]
    unfold n
    rw [←Nat.mul_assoc,←pow_add,←j,Nat.sub_add_cancel big]
  have odd : 2^a ∣ n+1 := by
    apply (Nat.Coprime.pow a a (by decide : Nat.Coprime 2 3)).dvd_of_dvd_mul_left
    rw [←m]
    exact Nat.dvd_mul_right _ _
  change _ < X at en
  change X < _ at ex
  rw [m] at en ex
  have lower := Nat.lt_of_mul_lt_mul_left en
  have higher := Nat.lt_of_mul_lt_mul_left ex
  refine ⟨n,by rw [threshold,factorMin]; omega,by omega,Nat.dvd_mul_right _ _,odd,
    by unfold k a; omega,by unfold k a; omega,?_,?_⟩
  have meet : shortcutStep^[a] n = 2^k*C v := by
    have h := hc_odd odd
    rw [←m] at h
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h)
  · rw [iterate_add_apply,meet,hc_halves]
  change 3^a*(n+1)=2^(k+a)*C v+2^a
  rw [←m,pow_add]
  unfold X
  ring

#print axioms hc
end CollatzConjecture.PairedChains


namespace CollatzConjecture.PairedChains
open Function
open PairedOrbitCover (C)
open PairedGapTransfer (threshold band)
local notation "T" => shortcutStep
set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

variable {n x i j k : ℕ}

private theorem c_all_odd (h : 2^i ∣ n+1) :
    2^i * (T^[i] n + 1) = 3^i * (n+1) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    obtain ⟨r,e⟩ := h
    rw [pow_succ', Nat.mul_assoc] at e
    have a : T n + 1 = 2^i * (3*r) := by
      unfold shortcutStep
      rw [Nat.mul_left_comm _ 3]
      simp only [Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,pow_succ',pow_succ',Nat.mul_assoc,
      ih (n:=T n) ⟨_,a⟩,a,e]
    ring

private theorem c_peak {t : ℕ} (b : k ≤ i)
    (h : 2^i * (t+1) = 3^i * (n+1)) :
    3^k*(n+1) ≤ 2^k*(t+1) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le b
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (a:=2) (n:=m) (by decide))
  rw [pow_add,pow_add,Nat.mul_right_comm,Nat.mul_right_comm (3^k),Nat.mul_comm _ (2^m),
    Nat.mul_comm _ (3^m)] at h
  rw [h]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)

private theorem c_bound (k x : ℕ) :
    2^k*(T^[k] x+1) ≤ 3^k*(x+1) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have one : 2*(T x+1) ≤ 3*(x+1) := by
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,pow_succ',pow_succ,Nat.mul_assoc,Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul_left 2 (ih (T x)))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ one

private theorem c_start {v : ℕ} (p : 0<v) :
    T^[67] (C v) + 25 = 3^43*v := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have h := shortcutIterate_add_mul_of_dvd (k:=67)
    (show 2^67 ∣ 2^67 from dvd_refl _) (2^67-17) w
  have b : T^[67] (2^67-17) + 25 = 3^43 := by decide +kernel
  have c : shortcutSlope 67 (2^67-17) = 3^43 := by decide +kernel
  rw [c, Nat.div_self (by decide),Nat.mul_one] at h
  unfold C
  rw [show 2^67*w.succ-17=2^67-17+2^67*w by omega,h]
  omega

/-- No right-ray witness at the schedule price can meet the prescribed
    long odd run in the specified clock range. -/
theorem noC {n i j l v : ℕ} (p : 0<n) (dv : 2^(i+67) ∣ n+1) (a : 3^l ∣ n)
    (clock : j ≤ i+l) (z : 0<v) (price : 2^40*(threshold v - 1) ≤ n) :
    shortcutStep^[j] (C v) ≠ shortcutStep^[i] n := by
  intro e
  have b := Nat.mul_le_mul_right v (band v).1
  unfold threshold at price
  rw [Nat.mul_assoc 4608] at price
  by_cases lt : j ≤ i+7
  · have t := c_peak (show j+60 ≤ i+67 by omega) (c_all_odd dv)
    have meet : T^[i+67] n = T^[j] (T^[67] (C v)) := by
      rw [Nat.add_comm i 67, iterate_add_apply,←e,←iterate_add_apply,
        Nat.add_comm,iterate_add_apply]
    rw [meet, pow_add,pow_add,Nat.mul_comm (2^j),Nat.mul_assoc,Nat.mul_assoc] at t
    have h := t.trans (Nat.mul_le_mul_left (2^60) (c_bound j _))
    rw [Nat.mul_left_comm (2^60)] at h
    have old := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide : 0<3))
    have first := c_start z
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  have start := (Nat.pow_dvd_pow 2 (by omega : i ≤ i+67)).trans dv
  obtain ⟨u,s,h,w⟩ := OrbitHorizon.remainder start
    ((Nat.pow_dvd_pow 3 (by omega : r ≤ l)).trans a) e
  have small : s+1 ≤ 114 := by
    apply Nat.le_of_mul_le_mul_right _ p
    unfold C at h
    omega
  obtain ⟨y,f⟩ := (Nat.pow_dvd_pow 2 (show 8 ≤ r by omega)).trans (Nat.dvd_mul_right _ u)
  unfold C at h
  omega

#print axioms noC
end CollatzConjecture.PairedChains

namespace CollatzConjecture.PairedChains
open PairedOrbitCover (C)
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000

private theorem cc_linear (s h P M : ℕ) :
    ∃ c, ∀ w, 3^h ∣ w+c → 2^s*w+P ≡ M [MOD 3^h] := by
  obtain ⟨q,eq⟩ := (show Odd 3 by exact ⟨1,rfl⟩).pow (n:=h)
  have u : 2*(q+1) ≡ 1 [MOD 3^h] := by
    rw [show 2*(q+1)=3^h*1+1 by omega]
    exact Nat.ModEq.modulus_mul_add
  have t := u.pow s
  rw [mul_pow,one_pow] at t
  let B := P+(3^h-1)*M
  have add : B+M ≡ P [MOD 3^h] := by
    rw [show B+M=3^h*M+P by
      unfold B
      rw [Nat.sub_mul,one_mul]
      have := Nat.le_mul_of_pos_left M (pow_pos (by decide : 0<3) h)
      omega]
    exact Nat.ModEq.modulus_mul_add
  let c := (q+1)^s*B
  have z : 2^s*c+M ≡ P [MOD 3^h] := by
    have b := t.mul_right B
    rw [Nat.mul_assoc,one_mul] at b
    exact (b.add_right _).trans add
  refine ⟨c,?_⟩
  intro w g
  have j := (Nat.modEq_zero_iff_dvd.mpr g).mul_left (2^s)
  rw [Nat.mul_add,Nat.mul_zero] at j
  apply (z.symm.add_left _).trans
  rw [←Nat.add_assoc]
  simpa only [Nat.zero_add] using j.add_right M

private theorem cc_source (A k e l d : ℕ) :
    ∃ c, ∀ w, 0<w → 3^(e+l) ∣ w+c → ∃ u,
      3^e*u=2^k*C w+25 ∧ 3^l ∣ 2^A*u+d := by
  obtain ⟨c,h⟩ := cc_linear (A+k+67) (e+l) (2^A*25+3^e*d) (2^A*(2^k*17))
  refine ⟨c,?_⟩
  intro w p g
  have t := h w g
  have r : 2^A*(2^k*C w+25)+3^e*d ≡ 0 [MOD 3^(e+l)] := by
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl (2^A*(2^k*17)))
    rw [Nat.zero_add]
    have f : C w+17=2^67*w := by unfold C; omega
    convert t using 1
    rw [pow_add,pow_add]
    calc
      _ = 2^A*2^k*(C w+17)+(2^A*25+3^e*d) := by ring
      _ = _ := by rw [f]; ring
  have m := Nat.modEq_zero_iff_dvd.mp r
  rw [pow_add] at m
  have y : 3^e ∣ 2^k*C w+25 := by
    apply (Nat.Coprime.pow e A (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_right (3^e) d)).mpr
    exact (Nat.dvd_mul_right (3^e) (3^l)).trans m
  obtain ⟨u,b⟩ := y
  rw [b,Nat.mul_left_comm,←Nat.mul_add] at m
  exact ⟨u,b.symm,Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<3) e) m⟩

private theorem cc_laps (a u : ℕ) (p : 0<u) :
    shortcutStep^[11*a] (C (2048^a*u))=C (2187^a*u) := by
  induction a generalizing u with
  | zero => rfl
  | succ a ih =>
    have step (t : ℕ) (pos : 0<t) : shortcutStep^[11] (C (2048*t))=C (2187*t) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have g := shortcutIterate_add_mul_of_dvd (k:=11)
        (show 2^11 ∣ 2^67*2048 by decide) (2^67*2048-17) s
      have b : shortcutStep^[11] (2^67*2048-17)=2^67*2187-17 := by decide +kernel
      have c : shortcutSlope 11 (2^67*2048-17)=2187 := by decide +kernel
      unfold C
      rw [b,c] at g
      rw [show 2^67*(2048*s.succ)-17 = 2^67*2048-17+2^67*2048*s by omega,g]
      omega
    rw [Nat.mul_succ,Function.iterate_add_apply,pow_succ',Nat.mul_assoc,
      step _ (Nat.mul_pos (pow_pos (by decide) _) p),Nat.mul_left_comm,ih _ (by omega),
      pow_succ,Nat.mul_assoc]

private theorem cc_exit (u : ℕ) (p : 0<u) :
    shortcutStep^[67] (C u)=3^43*u-25 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have g := shortcutIterate_add_mul_of_dvd (k:=67)
    (show 2^67 ∣ 2^67 by decide) (2^67-17) s
  have b : shortcutStep^[67] (2^67-17)=3^43-25 := by decide +kernel
  have c : shortcutSlope 67 (2^67-17)=3^43 := by decide +kernel
  rw [b,c] at g
  unfold C
  rw [show 2^67*s.succ-17 = 2^67-17+2^67*s by omega,g]
  omega

private theorem cc_halves (k x : ℕ) : shortcutStep^[k] (2^k*x)=x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply]
    have e (y : ℕ) : shortcutStep (2*y)=y := by
      unfold shortcutStep
      rw [ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide)]
    rw [e,ih]

private theorem cc_large {a u w : ℕ} (p : 0<w)
    (e : 3^(43+7*(a+1))*u=2^(a+12)*C w+25) :
    256*w < 2^(11*(a+1))*u := by
  have b := Nat.mul_le_mul (show 3^43 ≤ 2^69 by decide)
    (Nat.pow_le_pow_left (show 3^7 ≤ 2^12 by decide) (a+1))
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add] at b
  have z := Nat.mul_le_mul_left (2^(a+12)) (show 2^66*w ≤ C w by unfold C; omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^(43+7*(a+1)))
  apply (Nat.mul_le_mul_right _ b).trans_lt
  rw [←Nat.mul_assoc,show (256:ℕ)=2^8 by decide,←pow_add,
    show 69+12*(a+1)+8=11*(a+1)+(a+12+66) by omega,pow_add 2 (11*(a+1)),
    pow_add 2 (a+12) 66,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (3^_),e]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)

private theorem cc_hit {a u w : ℕ} (p : 0<u)
    (e : 3^(43+7*(a+1))*u=2^(a+12)*C w+25) :
    shortcutStep^[12*a+90] (C (2^(11*(a+1))*u))=C w := by
  rw [show 12*a+90=a+12+(67+11*(a+1)) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply shortcutStep 67 (11*(a+1)),pow_mul 2 11,
    show 2^11=2048 by decide,cc_laps _ _ p,
    cc_exit _ (Nat.mul_pos (pow_pos (by decide) _) p),←Nat.mul_assoc,
    show (2187:ℕ)=3^7 by decide,←pow_mul,←pow_add,e,Nat.add_sub_cancel,cc_halves]

/-- A full ternary progression of target indices lifts to a prescribed
    source residue. The clock is fixed and every tariff strictly drops. -/
theorem cc_force (a l d : ℕ) : ∃ c, ∀ w, 0<w → 3^(43+7*(a+1)+l) ∣ w+c →
    ∃ v, 3^l ∣ v+d ∧ 2^(11*(a+1)) ∣ v ∧ 256*w<v ∧
      shortcutStep^[12*a+90] (C v) = C w := by
  obtain ⟨c,h⟩ := cc_source (11*(a+1)) (a+12) (43+7*(a+1)) l d
  refine ⟨c,?_⟩
  intro w p g
  obtain ⟨u,e,t⟩ := h w p g
  have o : 0<u := Nat.pos_of_mul_pos_left (by omega : 0<3^(43+7*(a+1))*u)
  exact ⟨_,t,Nat.dvd_mul_right _ _,cc_large p e,cc_hit o e⟩
#print axioms cc_force
end CollatzConjecture.PairedChains

/-! Ordinary C→B contacts with freely chosen trits and arbitrarily deep C laps. -/
namespace CollatzConjecture.PairedChains
open PairedOrbitCover (B C)
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
variable {a u : ℕ}

private theorem cb_laps (a u : ℕ) (p : 0<u) :
    T^[11*a] (C (2048^a*u))=C (2187^a*u) := by
  induction a generalizing u with
  | zero => rfl
  | succ a ih =>
    have step (t : ℕ) (pos : 0<t) : T^[11] (C (2048*t))=C (2187*t) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have g := shortcutIterate_add_mul_of_dvd (k:=11)
        (show 2^11 ∣ 2^67*2048 by decide) (2^67*2048-17) s
      have b : T^[11] (2^67*2048-17)=2^67*2187-17 := by decide +kernel
      have c : shortcutSlope 11 (2^67*2048-17)=2187 := by decide +kernel
      unfold C
      rw [b,c] at g
      rw [show 2^67*(2048*s.succ)-17 = 2^67*2048-17+2^67*2048*s by omega,g]
      omega
    rw [Nat.mul_succ,Function.iterate_add_apply,pow_succ',Nat.mul_assoc,
      step _ (Nat.mul_pos (pow_pos (by decide) _) p),Nat.mul_left_comm,ih _ (by omega),
      pow_succ,Nat.mul_assoc]

private theorem cb_exit43 (u : ℕ) (p : 0<u) :
    T^[67] (C u)=3^43*u-25 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have g := shortcutIterate_add_mul_of_dvd (k:=67)
    (show 2^67 ∣ 2^67 by decide) (2^67-17) s
  have b : T^[67] (2^67-17)=3^43-25 := by decide +kernel
  have c : shortcutSlope 67 (2^67-17)=3^43 := by decide +kernel
  rw [b,c] at g
  unfold C
  rw [show 2^67*s.succ-17 = 2^67-17+2^67*s by omega,g]
  omega

private theorem cb_lift {b : ℕ} (odd : b%2=1) (k c : ℕ) :
    ∃ x, x<2^k ∧ 2^k ∣ b*x+c := by
  induction k with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨x,h,r,e⟩ := ih
    by_cases o : 2 ∣ r
    · refine ⟨x,by rw [pow_succ]; omega,?_⟩
      rw [e,pow_succ]
      exact Nat.mul_dvd_mul (dvd_refl _) o
    refine ⟨x+2^k,by rw [pow_succ]; omega,?_⟩
    rw [Nat.mul_add,Nat.add_right_comm,e,Nat.mul_comm b,← Nat.mul_add,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) (by omega)

private theorem cb_odd3 (k : ℕ) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem cb_priced {p : ℕ} (o : 0<u)
    (e : 3^(43+7*a)*u+(5*2^(a+4)-25)=2^(a+4)*(2^63*p)) :
    0<p ∧ p≤4*(2^(11*a)*u) ∧
      T^[a+4+(67+11*a)] (C (2^(11*a)*u)) = B p := by
  have f : 0 < 3^(43+7*a)*u := Nat.mul_pos (pow_pos (by decide) _) o
  have w : 0 < p := by
    by_contra h
    rw [show p=0 by omega,Nat.mul_zero,Nat.mul_zero] at e
    omega
  have k : 16 ≤ 2^(a+4) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_add_left 4 a)
  refine ⟨w,?_,?_⟩
  · have z : 3^(43+7*a)*u ≤ 2^(a+4)*(2^63*(4*(2^(11*a)*u))) := by
      have g := Nat.mul_le_mul (show 3^43 ≤ 2^69 by decide)
        (Nat.pow_le_pow_left (show 3^7 ≤ 2^12 by decide) a)
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add] at g
      apply (Nat.mul_le_mul_right u g).trans_eq
      rw [show 69+12*a = a+4+(63+(2+11*a)) by omega,
        pow_add 2 (a+4),pow_add 2 63,pow_add 2 2,show 2^2=4 by decide]
      ring
    have y : 2^63*p ≤ 2^63*(4*(2^(11*a)*u))+5 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (a+4))
      rw [←e,Nat.mul_add,Nat.mul_comm _ 5]
      omega
    omega
  have half (k x : ℕ) : T^[k] (2^k*x)=x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply]
      have b (y : ℕ) : T (2*y)=y := by
        rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide)]
      rw [b,ih]
  have who : 3^(43+7*a)*u-25=2^(a+4)*(B p) := by
    unfold B
    rw [Nat.mul_sub,Nat.mul_comm _ 5]
    omega
  rw [Function.iterate_add_apply,Function.iterate_add_apply T 67 (11*a),pow_mul 2 11,
    show 2^11=2048 by decide,cb_laps _ _ o,cb_exit43 _ (Nat.mul_pos (pow_pos (by decide) _) o),
    ←Nat.mul_assoc,show (2187:ℕ)=3^7 by decide,←pow_mul,←pow_add,who,half]

private theorem cb_start (A l d N : ℕ) :
    ∃ u, N < 2^A*u ∧ 3^l ∣ 2^A*u+d := by
  induction A with
  | zero =>
    have h := Nat.le_mul_of_pos_left (N+d+1) (pow_pos (by decide : 0<(3:ℕ)) l)
    exact ⟨3^l*(N+d+1)-d,by rw [pow_zero,one_mul]; omega,N+d+1,by rw [pow_zero,one_mul]; omega⟩
  | succ A ih =>
    obtain ⟨u,o,h⟩ := ih
    by_cases b : 2 ∣ u
    · obtain ⟨k,rfl⟩ := b
      exact ⟨k,by rw [pow_succ,Nat.mul_assoc]; exact o,
        by rw [pow_succ,Nat.mul_assoc]; exact h⟩
    have odd := cb_odd3 l
    have e : 2*((u+3^l)/2)=u+3^l := by omega
    refine ⟨(u+3^l)/2,?_,?_⟩ <;> rw [pow_succ,Nat.mul_assoc,e,Nat.mul_add]
    · exact o.trans_le (Nat.le_add_right _ _)
    rw [Nat.add_right_comm]
    exact Nat.dvd_add h (Nat.dvd_mul_left _ _)

/-- Specify the trit residue, a lower bound for the index, and the
    number of entire eleven-step turns before the terminal B meeting. -/
theorem cb (a l d N : ℕ) : ∃ v p : ℕ, N < v ∧ 3^l ∣ v+d ∧ 0 < v ∧
    2^(11*(a+1)) ∣ v ∧ 0 < p ∧ p ≤ 4*v ∧ shortcutStep^[12*a+83] (C v) = B p := by
  let t := a+1
  obtain ⟨u,o,g⟩ := cb_start (11*t) l d N
  obtain ⟨x,_,p,e⟩ := cb_lift (cb_odd3 (43+7*t+l)) (t+4+63)
    (3^(43+7*t)*u+(5*2^(t+4)-25))
  let w := u+3^l*x
  let v := 2^(11*t)*w
  have large : N < v := o.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  have pos : 0 < v := (Nat.zero_le N).trans_lt large
  have eq : 3^(43+7*t)*w+(5*2^(t+4)-25)=2^(t+4)*(2^63*p) := by
    unfold w
    rw [Nat.mul_add,←Nat.mul_assoc,←pow_add,Nat.add_comm _ (3^_*x),Nat.add_assoc]
    rw [pow_add 2 (t+4),Nat.mul_assoc _ (2^63)] at e
    exact e
  obtain ⟨po,up,hit⟩ := cb_priced (Nat.pos_of_mul_pos_left pos) eq
  rw [show t+4+(67+11*t)=12*a+83 by unfold t; omega] at hit
  refine ⟨v,p,large,?_,pos,Nat.dvd_mul_right _ _,po,up,hit⟩
  unfold v w
  rw [Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm _ (3^l)]
  exact Nat.dvd_add g (Nat.dvd_mul_right _ _)

#print axioms cb
end CollatzConjecture.PairedChains

/-!
# Arbitrary finite sequences of actual calls at the joint H and J prices

Each prescribed depth a buys a full horizon 11(a+1). Contact with the
next request is a forward equality, including the last purchase at B.
-/
namespace CollatzConjecture.PairedChains
open PairedOrbitCover PairedGapTransfer Function
local notation "T" => shortcutStep
set_option maxHeartbeats 4500000
set_option maxRecDepth 45000

def FirstWindow (I L n : ℕ) : Prop := ∀ i j, i ≤ I → j ≤ i+L →
    (∀ x, T^[j] x=T^[i] n → n≤x) ∧
    (∀ p, 0<p → 2^40*p≤n → T^[j] (B p) ≠ T^[i] n) ∧
    (∀ v, 0<v → 2^40*(threshold v-1)≤n → T^[j] (C v) ≠ T^[i] n)

structure Window (a v p : ℕ) : Prop where
  pos : 0<v
  deep : 2^(11*(a+1)) ∣ v
  fee : factor v=257
  price : 0<p ∧ p≤4*v
  paid : Hit (C v) (threshold v)
  excludes : ∀ i j x, j ≤ i → i≤11*(a+1) →
    (x<C v ∨ ∃ q, 0<q ∧ q≤2^61*v ∧ x=B q) →
    T^[j] x ≠ T^[i] (C v)

def clock (b : ℕ) : List ℕ → ℕ
  | [] => 12*b+83
  | a::rest => clock b rest + (12*a+90)

def Trace (b p : ℕ) : List ℕ → ℕ → Prop
  | [],v => Window b v p ∧ T^[12*b+83] (C v) = B p
  | a::rest,v => Window a v p ∧ ∃ w, 256*w<v ∧ threshold w < threshold v ∧
    T^[12*a+90] (C v) = C w ∧ Trace b p rest w

theorem Trace.entry {b p v : ℕ} {depths : List ℕ} (h : Trace b p depths v) :
    Window (depths.headD b) v p := by
  cases depths <;> exact h.1

theorem Trace.run {b p v : ℕ} {depths : List ℕ} (h : Trace b p depths v) :
    T^[clock b depths] (C v) = B p := by
  induction depths generalizing v with
  | nil => exact h.2
  | cons a ds ih =>
    obtain ⟨w,_,_,g,e⟩ := h.2
    rw [clock,iterate_add_apply,g,ih e]

private theorem window {a v p r : ℕ} (o : 0<v) (h : 2^(11*(a+1)) ∣ v)
    (price : 0<p ∧ p≤4*v) (hit : T^[r] (C v)=B p) : Window a v p := by
  have d : 2048∣v := (Nat.pow_dvd_pow 2 (by omega : 11 ≤ 11*(a+1))).trans h
  have f : factor v=257 := by unfold factor; split_ifs <;> omega
  refine ⟨o,h,f,price,.inr ⟨p,price.1,by rw [threshold,f]; omega,⟨r,0,hit⟩⟩,?_⟩
  intro i j x l g m
  obtain ⟨z,e⟩ := h
  have q := Nat.pos_of_mul_pos_left (e ▸ o : 0<2^(11*(a+1))*z)
  exact fun eq => PairedSignedLift.horizon e q g l m eq.symm

/-- All finite lists are realized above any size and even with the first
    C index fixed modulo any prescribed power of three. -/
theorem realize (b : ℕ) (depths : List ℕ) (l d N : ℕ) :
    ∃ v p, N<v ∧ 3^l ∣ v+d ∧ Trace b p depths v := by
  induction depths generalizing l d with
  | nil =>
    obtain ⟨v,p,m,t,o,g,u,y,e⟩ := cb b l d N
    exact ⟨v,p,m,t,window o g ⟨u,y⟩ e,e⟩
  | cons a ds ih =>
    obtain ⟨c,t⟩ := cc_force a l d
    obtain ⟨w,p,m,r,h⟩ := ih (43+7*(a+1)+l) c
    obtain ⟨v,f,g,z,e⟩ := t w h.entry.pos r
    have step : T^[clock b (a::ds)] (C v) = B p := by
      rw [clock,iterate_add_apply,e,h.run]
    have old := h.entry
    have q := old.price
    have u := window (by omega : 0<v) g (by omega : 0<p ∧ p≤4*v) step
    have y : threshold w < threshold v := by
      rw [threshold,threshold,u.fee,old.fee]
      omega
    exact ⟨v,p,by omega,f,u,w,z,y,e,h⟩

/-- Both requests succeed on a single unbounded family with a prescribed
    number of intervening, strictly cheaper J requests. At the first
    step the numerical value *increases* and the actual price decreases. -/
theorem nested (I L N b : ℕ) (depths : List ℕ) :
    ∃ n v p r, N<n ∧ 1<n ∧ FirstWindow I L n ∧
      2^40*threshold v<n ∧ n<C v ∧ I<r ∧ r≤2*I+151 ∧
      T^[r] n=C v ∧ Trace b p depths v ∧
      T^[clock b depths+r] n=B p ∧ 0<p ∧ 2^40*p≤n ∧
      Hit n (n/2^40+1) ∧ Hit (C v) (threshold v) := by
  obtain ⟨c,h,r,g⟩ := hc I L
  obtain ⟨v,p,m,t,e⟩ := realize b depths h c N
  have u := e.entry
  obtain ⟨n,lo,hi,a,o,rr,kk,k,_⟩ := g v u.pos u.fee t
  have w := lo
  rw [threshold,u.fee] at w
  have q := u.price
  have z : T^[clock b depths+r] n=B p := by rw [iterate_add_apply,k,e.run]
  refine ⟨n,v,p,r,by omega,by omega,?_,lo,hi,rr,kk,k,e,z,q.1,by omega,
    .inr ⟨p,q.1,by omega,⟨_,0,z⟩⟩,u.paid⟩
  intro i j f l
  have near := (Nat.pow_dvd_pow 2 (by omega : i+67≤I+67)).trans o
  exact ⟨fun _ y => OrbitHorizon.minimal
      ((Nat.pow_dvd_pow 2 (by omega : i ≤ i+67)).trans near) a l y,
    fun _ he ep => OrbitHorizon.no_affordable
      ((Nat.pow_dvd_pow 2 (by omega : i+63 ≤ i+67)).trans near) a l he ep,
    fun _ he ep => noC (by omega) near a l he ep⟩

private theorem posS (r x : ℕ) : 0<shortcutSlope r x := by
  rw [shortcutSlope_eq_three_pow]
  exact Nat.pow_pos (by decide)

private theorem deepFactor {v a : ℕ} (h : 2^(11*(a+1)) ∣ v) : factor v=257 := by
  have d : 2048∣v := (Nat.pow_dvd_pow 2 (by omega : 11≤11*(a+1))).trans h
  unfold factor
  split_ifs <;> omega

private theorem affineC {v : ℕ} (pv : 0<v) (r d : ℕ) :
    T^[r] (C (v+2^r*d)) = T^[r] (C v) + 2^67*(shortcutSlope r (C v)*d) := by
  have e : C (v+2^r*d)=C v+2^r*(2^67*d) := by
    unfold C
    rw [Nat.mul_add,Nat.mul_left_comm (2^67) (2^r)]
    omega
  rw [e,shortcutIterate_add_pow]
  ring

/-- Exact chain membership extends to a complete arithmetic progression
    with fixed clocks. Both the first C index and the final B index vary. -/
theorem Trace.lift {b p v : ℕ} {depths : List ℕ} (h : Trace b p depths v) :
    ∃ A D : ℕ, 0<A ∧ 0<D ∧ ∀ t, Trace b (p+D*t) depths (v+A*t) := by
  induction depths generalizing v with
  | nil =>
    let r := 12*b+83
    let S := shortcutSlope r (C v)
    have y := h.entry
    have v₀ := y.pos
    have pp := y.price
    have g : T^[r] (C v)=B p := h.2
    have s₀ : 0<S := posS _ _
    have le : S*4 ≤ 2^r := by
      have e := shortcutSlope_mul_le_shortcutIterate r (C v)
      rw [g] at e
      apply Nat.le_of_mul_le_mul_right _ (by unfold B; omega : 0<B p)
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (by unfold C B; omega : 4*B p ≤ C v)).trans e
    refine ⟨2^r,16*S,Nat.two_pow_pos _,by omega,?_⟩
    intro t
    have eq : T^[r] (C (v+2^r*t))=B (p+16*S*t) := by
      rw [affineC v₀,g]
      unfold B S
      rw [Nat.mul_add,Nat.mul_assoc 16]
      omega
    have dv : 2^(11*(b+1)) ∣ v+2^r*t :=
      Nat.dvd_add y.deep (dvd_mul_of_dvd_left
        (Nat.pow_dvd_pow 2 (by unfold r; omega)) _)
    have k := Nat.mul_le_mul_right t le
    have wt : 0<p+16*S*t ∧ p+16*S*t≤4*(v+2^r*t) := by
      rw [Nat.mul_assoc 16,Nat.mul_add 4]
      rw [Nat.mul_right_comm S 4] at k
      omega
    exact ⟨window (by omega) dv wt eq,eq⟩
  | cons a ds ih =>
    let r := 12*a+90
    let S := shortcutSlope r (C v)
    obtain ⟨w,lo,_,g,e⟩ := h.2
    obtain ⟨A,D,o,u,t⟩ := ih e
    have m := h.entry
    have v₀ := m.pos
    have w₀ := e.entry.pos
    have s₀ : 0<S := posS _ _
    have le : S*256 ≤ 2^r := by
      have i := shortcutSlope_mul_le_shortcutIterate (12*a+90) (C v)
      rw [g] at i
      apply Nat.le_of_mul_le_mul_right _ (by unfold C; omega : 0<C w)
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (by unfold C; omega : 256*C w ≤ C v)).trans i
    refine ⟨2^r*A,D*S,Nat.mul_pos (Nat.two_pow_pos r) o,Nat.mul_pos u s₀,?_⟩
    intro q
    have child := t (S*q)
    rw [←Nat.mul_assoc D] at child
    let z := w+A*(S*q)
    let V := v+2^r*A*q
    have link : T^[r] (C V)=C z := by
      unfold V z
      rw [Nat.mul_assoc (2^r),affineC v₀,show T^[r] (C v)=C w from g,Nat.mul_left_comm S A]
      unfold C
      rw [Nat.mul_add]
      omega
    have gap : 256*z<V := by
      have j := Nat.mul_le_mul_right (A*q) le
      rw [Nat.mul_right_comm S 256,Nat.mul_left_comm S A] at j
      unfold V z
      rw [Nat.mul_add,Nat.mul_assoc (2^r)]
      omega
    have deep : 2^(11*(a+1)) ∣ V := Nat.dvd_add m.deep
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by unfold r; omega)) _) _)
    have ap := child.entry
    have price : 0<p+D*S*q ∧ p+D*S*q ≤ 4*V := by
      have w' : 0<p+D*S*q ∧ p+D*S*q≤4*z := ap.price
      omega
    have next : T^[clock b ds+r] (C V)=B (p+D*S*q) := by rw [iterate_add_apply,link]; exact child.run
    have top := window (by omega : 0<V) deep price next
    have cheap : threshold z < threshold V := by
      have zm : factor z=257 := ap.fee
      rw [threshold,threshold,zm,top.fee]
      omega
    exact ⟨top,z,gap,cheap,link,child⟩

#print axioms Trace.lift

structure Family (I L b : ℕ) (depths : List ℕ) (r n v p : ℕ) : Prop where
  large : 1<n
  before : FirstWindow I L n
  odd_run : 2^(I+67) ∣ n+1
  trits : 3^L ∣ n
  cheap : 2^40*threshold v<n
  rises : n<C v
  late : I<r
  time : r ≤ 2*I+151
  step : T^[r] n=C v
  trace : Trace b p depths v
  terminal : T^[clock b depths+r] n=B p
  cost : 0<p ∧ 2^40*p≤n

private theorem first_window {I L n : ℕ} (p : 0<n)
    (o : 2^(I+67) ∣ n+1) (a : 3^L ∣ n) : FirstWindow I L n := by
  intro i j f l
  have near := (Nat.pow_dvd_pow 2 (by omega : i+67≤I+67)).trans o
  exact ⟨fun _ y => OrbitHorizon.minimal
      ((Nat.pow_dvd_pow 2 (by omega : i ≤ i+67)).trans near) a l y,
    fun _ he ep => OrbitHorizon.no_affordable
      ((Nat.pow_dvd_pow 2 (by omega : i+63 ≤ i+67)).trans near) a l he ep,
    fun _ he ep => noC p near a l he ep⟩

private theorem hc_step {n n' r v v' g D : ℕ} (p : 0<v)
    (eq : 3^g*(n+1)=2^r*C v+2^g) (e : 3^g*(n'+1)=2^r*C v'+2^g)
    (z : v'=v+3^g*D) : n'=n+2^(r+67)*D := by
  have f : C v'=C v+2^67*(3^g*D) := by rw [z]; unfold C; rw [Nat.mul_add]; omega
  apply Nat.add_right_cancel (m:=1)
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(3:ℕ)) (n:=g))
  rw [e,f,Nat.add_right_comm n,Nat.mul_add (3^g),eq,pow_add]
  ring

theorem affine (I L N b : ℕ) (depths : List ℕ) :
    ∃ r n A v D p E, N<n ∧ 0<A ∧ 0<D ∧ 0<E ∧
      ∀ t, Family I L b depths r (n+A*t) (v+D*t) (p+E*t) := by
  obtain ⟨c,h,r,g⟩ := hc I L
  obtain ⟨v,p,m,t,e⟩ := realize b depths h c N
  obtain ⟨n,lo,_,_,_,_,_,_,start⟩ := g v e.entry.pos e.entry.fee t
  obtain ⟨d,u,do',uo,f⟩ := e.lift
  let D := 3^h * d
  let A := 2^(r+67) * D
  let W := 3^h*3^(I+67)
  have od : 0<D := Nat.mul_pos (by exact Nat.pow_pos (by decide)) do'
  have ow : 0<W := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have a := lo
  rw [threshold,e.entry.fee] at a
  refine ⟨r,n,A,v,d*W,p,u*W,by omega,Nat.mul_pos (Nat.two_pow_pos _) od,
    Nat.mul_pos do' ow,Nat.mul_pos uo ow,?_⟩
  intro x
  have trace := f (W*x)
  rw [←Nat.mul_assoc u W,←Nat.mul_assoc d W] at trace
  have eq : v+d*W*x = v+3^(I+67)*(D*x) := by unfold D W; ring
  have trit : 3^h ∣ v+d*W*x+c := by
    rw [Nat.add_right_comm]
    apply Nat.dvd_add t
    rw [Nat.mul_comm d W, Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _
  have y := trace.entry
  obtain ⟨n',low,up,b₁,b₂,rr,tt,meet,fin⟩ := g _ y.pos y.fee trit
  have ident := hc_step e.entry.pos start fin eq
  rw [←Nat.mul_assoc] at ident
  change n'=n+A*x at ident
  subst n'
  have w := low
  rw [threshold,y.fee] at w
  have pp := y.price
  refine ⟨by omega,first_window (by omega) b₂ b₁,b₂,b₁,low,up,rr,tt,meet,trace,?_,by omega⟩
  rw [iterate_add_apply,meet,trace.run]

open PairedOrbitProgressions (Both)

/-- Every prescribed list of delays is achieved on a full progression.
    Both ordinary covers hold simultaneously at all three displayed
    parameters n, v and p, as well as the nested J contacts. -/
theorem simultaneous (I L N b : ℕ) (depths : List ℕ) :
    ∃ r n A v D p E, N<n ∧ 0<A ∧ 0<D ∧ 0<E ∧ ∀ t,
      Family I L b depths r (n+A*t) (v+D*t) (p+E*t) ∧
        Both (n+A*t) ∧ Both (v+D*t) ∧ Both (p+E*t) := by
  obtain ⟨r,n,A,v,D,p,E,m,oa,od,oe,f⟩ := affine I L N b depths
  have good : ∀ z ∈ [(n,A),(v,D),(p,E)], 0<z.2 := by
    intro z u
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl
    · exact oa
    · exact od
    · exact oe
  obtain ⟨l,q,oq,u⟩ := PairedOrbitProgressions.simultaneous _ good 1 1 (by decide) (by decide)
  refine ⟨r,n+A*(1+l),A*q,v+D*(1+l),D*q,p+E*(1+l),E*q,by omega,
    Nat.mul_pos oa oq,Nat.mul_pos od oq,Nat.mul_pos oe oq,?_⟩
  intro t
  have eq (y z : ℕ) : y+z*(1+l)+z*q*t=y+z*(1+1*(l+q*t)) := by ring
  rw [eq,eq,eq]
  exact ⟨f _,u t (n,A) (by simp),u t (v,D) (by simp),u t (p,E) (by simp)⟩

#print axioms nested
#print axioms affine
#print axioms simultaneous
end CollatzConjecture.PairedChains

/-!
# Height or delay, at unrestricted visitor clocks
The last i+l steps of any arrival at the all-odd root force a large
value if the first i steps of that root are odd and 3^l divides it.
-/
namespace CollatzConjecture.PairedCeiling
open Function PairedOrbitCover PairedGapTransfer PairedChains
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxRecDepth 45000
set_option maxHeartbeats 4000000
variable {n x i j k l p r R : ℕ}

private theorem slope (k x : ℕ) : 0 < S k x ∧ S k x ∣ 3^k := by
  induction k generalizing x with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (T x)
    rw [shortcutSlope,pow_succ']
    split
    · exact ⟨by omega,Nat.mul_dvd_mul (by decide) b⟩
    exact ⟨by omega,Nat.mul_dvd_mul (dvd_refl _) b⟩

private theorem bounds (k x : ℕ) :
    S k x * (x+1) ≤ 2^k * (T^[k] x + 1) ∧
    2^k * (T^[k] x + 1) ≤ S k x * x + 3^k := by
  induction k generalizing x with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    have h := ih (T x)
    have b := Nat.le_of_dvd (Nat.pow_pos (by decide)) (slope k (T x)).2
    have small := Nat.mul_le_mul_left (S k (T x))
      (show (if Even x then 1 else 3) * (x+1) ≤ 2*(T x+1) by
        unfold shortcutStep; simp only [Nat.even_iff]; split <;> omega)
    have big := Nat.mul_le_mul_left (S k (T x))
      (show 2*T x ≤ (if Even x then 1 else 3) * x + 1 by
        unfold shortcutStep; simp only [Nat.even_iff]; split <;> omega)
    rw [Nat.mul_left_comm, Nat.mul_left_comm _ 2] at small
    rw [Nat.mul_left_comm, Nat.mul_add, Nat.mul_left_comm _ (if Even x then 1 else 3),
        Nat.mul_one] at big
    rw [shortcutSlope,pow_succ',pow_succ',iterate_succ_apply]
    simp only [Nat.mul_assoc]
    omega

private theorem all_odd (h : 2^i ∣ n+1) :
    2^i * (T^[i] n + 1) = 3^i * (n+1) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    obtain ⟨r,e⟩ := h
    rw [pow_succ', Nat.mul_assoc] at e
    have a : T n + 1 = 2^i * (3*r) := by
      unfold shortcutStep
      rw [Nat.mul_left_comm _ 3]
      simp only [Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,pow_succ',pow_succ',Nat.mul_assoc,
      ih (n:=T n) ⟨_,a⟩,a,e]
    ring

private theorem block (i : ℕ) (h : x < 2^l * r) :
    2^i * (T^[i+l] x + 1) < S (i+l) x * r + 3^i := by
  induction l generalizing x r with
  | zero =>
    simp only [pow_zero,one_mul] at h
    simp only [Nat.add_zero]
    apply lt_of_le_of_lt (bounds i x).2
    have := Nat.mul_lt_mul_of_pos_left h (slope i x).1
    omega
  | succ l ih =>
    have c : T x < 2^l * ((if Even x then 1 else 3)*r) := by
      rw [pow_succ',Nat.mul_assoc] at h
      rw [Nat.mul_left_comm]
      unfold shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    rw [Nat.add_succ i l, iterate_succ_apply,shortcutSlope,Nat.mul_comm (if Even x then 1 else 3),
      Nat.mul_assoc]
    exact ih c

/-- The affine correction at each step of 2x+1 is exactly one. -/
private theorem raw (x j : ℕ) (h : ∀ t, t<j → T^[t] x ≤ R) :
    (6*R+3+j)*(S j x*(2*x+1)) ≤ (6*R+3)*(2^j*(2*T^[j] x+1)) := by
  induction j generalizing x with
  | zero => simp [shortcutSlope]
  | succ j ih =>
    let c := if Even x then (1:ℕ) else 3
    have f : 2*(2*T x+1)=c*(2*x+1)+1 := by
      unfold c shortcutStep
      simp only [Nat.even_iff]
      split <;> omega
    have small : c*(2*x+1) ≤ 6*R+3+j := by
      have o : x≤R := h 0 (by omega)
      unfold c
      split <;> omega
    have m : (6*R+3+(j+1))*(c*(2*x+1)) ≤ (6*R+3+j)*(2*(2*T x+1)) := by
      rw [f,←Nat.add_assoc _ j,Nat.succ_mul,Nat.mul_succ (6*R+3+j)]
      omega
    have b := ih (T x) fun t y => by
      rw [←iterate_succ_apply]
      exact h _ (by omega)
    rw [iterate_succ_apply,pow_succ',shortcutSlope]
    change _*(c*S j (T x)*(2*x+1)) ≤ _
    calc
      _ = S j (T x)*((6*R+3+(j+1))*(c*(2*x+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ m
      _ = 2*((6*R+3+j)*(S j (T x)*(2*T x+1))) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 b
      _ = _ := by ring

private theorem forceSlope (h : 2^i ∣ n+1) (d : 3^l ∣ n)
    (e : T^[i+l] x=T^[i] n) : 2^l*3^i*n ≤ S (i+l) x*x := by
  have m : S (i+l) x ∣ 3^i*n := by
    apply Nat.dvd_trans (slope (i+l) x).2
    rw [pow_add]
    exact Nat.mul_dvd_mul (dvd_refl _) d
  obtain ⟨u,f⟩ := m
  have lo : 2^l*u ≤ x := by
    by_contra! lt
    have b := block i lt
    rw [e,all_odd h,Nat.mul_add,f,Nat.mul_one] at b
    omega
  rw [Nat.mul_assoc,f,Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ lo

/-- A clock bound from the height bound, on the entire final window. -/
theorem height (h : 2^i ∣ n+1) (d : 3^l ∣ n)
    (e : T^[i+l] x=T^[i] n) (low : ∀ t, t < i+l → T^[t] x ≤ R) :
    (i+l)*n < 6*R+3 := by
  have m : 0<2^l*3^i := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
  have y : 2*(2^l*3^i*n) ≤ S (i+l) x*(2*x+1) := by
    rw [Nat.mul_add,Nat.mul_left_comm (S _ _) 2]
    exact (Nat.mul_le_mul_left 2 (forceSlope h d e)).trans (Nat.le_add_right _ _)
  have z : 2^(i+l)*(2*T^[i+l] x+1) < 2*(2^l*3^i*(n+1)) := by
    calc
      _ < 2^(i+l)*(2*(T^[i] n+1)) :=
        Nat.mul_lt_mul_of_pos_left (by rw [e]; omega) (Nat.two_pow_pos _)
      _ = 2*2^l*(2^i*(T^[i] n+1)) := by rw [pow_add]; ring
      _ = _ := by rw [all_odd h]; ring
  have b := (Nat.mul_le_mul_left (6*R+3+(i+l)) y).trans (raw x _ low)
  have a := b.trans_lt (Nat.mul_lt_mul_of_pos_left z (by omega : 0<6*R+3))
  have k : (6*R+3+(i+l))*n < (6*R+3)*(n+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2*(2^l*3^i))
    calc
      _ = (6*R+3+(i+l))*(2*(2^l*3^i*n)) := by ring
      _ < _ := a
      _ = _ := by ring
  rw [Nat.add_mul,Nat.mul_succ] at k
  omega

/-- There is no upper bound on j. Every long visitor must exceed M*n
    somewhere in its final window, even if it closes a shorter call. -/
theorem peak {M : ℕ} (big : 3 ≤ n) (h : 2^i ∣ n+1) (d : 3^(6*M+1) ∣ n)
    (clock : i+(6*M+1) ≤ j) (e : T^[j] x=T^[i] n) :
    ∃ t<j, M*n<T^[t] x := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le clock
  rw [iterate_add_apply] at e
  by_contra! low
  have q := height h d e (R:=M*n) (fun t g => by
    rw [←iterate_add_apply]
    exact low _ (by omega))
  have b := Nat.mul_le_mul_right n (show 6*M+1 ≤ i+(6*M+1) by omega)
  rw [Nat.succ_mul,Nat.mul_assoc] at b
  omega

#print axioms height
#print axioms peak

/-- No finite height ceiling on the visitor can replace the unbounded
    meeting search. The same examples have an explicit chain of hits. -/
theorem escape {I M b r v : ℕ} {depths : List ℕ}
    (h : Family I (6*M+1) b depths r n v p)
    (early : i ≤ I)
    (eligible : x < n ∨
      (∃ q, 0<q ∧ 2^40*q≤n ∧ x=B q) ∨
      (∃ w, 0<w ∧ 2^40*(threshold w-1)≤n ∧ x=C w))
    (hit : T^[j] x=T^[i] n) :
    ∃ t<j, M*n<T^[t] x := by
  have g := h.odd_run
  have a : 2^i ∣ n+1 := (Nat.pow_dvd_pow 2 (by omega : i ≤ I+67)).trans g
  have k : 3 ≤ n := by
    have q := h.cost
    omega
  by_cases near : j ≤ i+(6*M+1)
  · obtain ⟨left,ray,right⟩ := h.before i j early near
    rcases eligible with e|⟨q,y,c,rfl⟩|⟨w,y,c,rfl⟩
    · exact False.elim (e.not_ge (left _ hit))
    · exact False.elim (ray q y c hit)
    · exact False.elim (right w y c hit)
  exact peak k a h.trits (by omega) hit

#print axioms escape
end CollatzConjecture.PairedCeiling
