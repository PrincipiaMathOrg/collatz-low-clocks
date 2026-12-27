import Collatz.Community.Ledger.PairedRightTrit

/-!
# A unit progression with an exact early price

For the first i steps of m the competing clock is completely free.
Only its odd count is capped. The same index occurs in both visitor
families at the exact clocks stated in the classification.
-/
namespace CollatzConjecture.UnitPrice
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 3600000
set_option maxRecDepth 38000

variable {m i j x k d p u e q : ℕ}

/-- Select the shortest trailing segment containing exactly i odd inputs. -/
theorem tail_cut (h : i < O j x) :
    ∃ u l : ℕ, u+l=j ∧ 0 < O u x ∧ O l (T^[u] x)=i ∧
      ((l=0 ∧ i=0) ∨ (0 < i ∧ T^[u] x%2=1)) := by
  by_cases z : i=0
  · exact ⟨j,0,rfl,by omega,by subst i; rfl,.inl ⟨rfl,z⟩⟩
  suffices step : ∀ l y, i ≤ O l y →
      ∃ u r : ℕ, u+r=l ∧ O r (T^[u] y)=i ∧ T^[u] y%2=1 by
    obtain ⟨a,b,c,w,g⟩ := step j x h.le
    refine ⟨a,b,c,?_,w,.inr ⟨by omega,g⟩⟩
    rw [←c,shortcutOddCount_iterate_add,w] at h
    omega
  intro l
  induction l with
  | zero => intro y f;change i ≤ 0 at f;omega
  | succ l ih =>
    intro y f
    rw [shortcutOddCount_succ_mod] at f
    by_cases big : i ≤ O l (T y)
    · obtain ⟨u,r,e₁,e₂,e₃⟩:=ih (T y) big
      exact ⟨u+1,r,by omega,by rw [Function.iterate_succ_apply,e₂],
        by rw [Function.iterate_succ_apply,e₃]⟩
    exact ⟨0,l+1,by omega,by rw [Function.iterate_zero_apply,shortcutOddCount_succ_mod];omega,
      by rw [Function.iterate_zero_apply];omega⟩

theorem primary_odd (dv : 2^(i+67) ∣ m+1) : m%2=1 := by
  have a : 2 ∣ m+1 := dvd_trans (show 2 ∣ 2^(i+67) by
    rw [show i+67=i+66+1 by omega,pow_succ];exact dvd_mul_left _ _) dv
  omega

theorem primary_count (dv : 2^(i+67) ∣ m+1) : O i m=i := by
  obtain ⟨w,g⟩ := dvd_trans (pow_dvd_pow 2 (show i ≤ i+67 by omega)) dv
  have po : 0 < w := by by_contra! h; rw [show w=0 by omega,mul_zero] at g;omega
  rw [show m=2^i*w-1 by omega,shortcutOddCount_two_pow_mul_sub_one i po]

theorem terminal {a : ℕ} (pos : 1 ≤ a) (bd : a ≤ 2^e)
    (eq : x+a=2^e*(m+1)) (odd : x%2=1) (hm : 2 ≤ m) :
    ∃ y, 0 < y ∧ y < 2^(e+1) ∧ y%2=1 ∧ a%2=1 ∧
      y+a=2^(e+1) ∧ x=2^e*(m-1)+y := by
  have even : (2^e*(m+1))%2=0 := by
    cases e with
    | zero => simp at bd; simp at eq;omega
    | succ n => rw [pow_succ', mul_assoc];omega
  have a1 : a%2=1 := by omega
  have f : 2^e*(m+1)=2^e*(m-1)+2^(e+1) := by
    rw [pow_succ,←mul_add,show m-1+2=m+1 by omega]
  rw [pow_succ] at f ⊢
  exact ⟨2^e*2-a,by omega,by omega,by omega,a1,by omega,by omega⟩

def index (m : ℕ) := 1+2^301*((m-1)/3^190)

theorem price (big : 2 ≤ m) (h : 3^190 ∣ m-1) :
    0 < index m ∧ m < 2*index m ∧ index m < m := by
  have eq := Nat.mul_div_cancel' h
  unfold index
  omega

theorem front (big : 2 ≤ m) (h : 3^190 ∣ m-1)
    (kd : (k,d,u)=(63,5,362) ∨ (k,d,u)=(67,17,366))
    (base : T^[u] (2^k-d)=5 ∧ O u (2^k-d)=190) :
    T^[u] (2^k*index m-d)=4*m+1 ∧ O u (2^k*index m-d)=190 := by
  have lead : 2^k*index m-d=(2^k-d)+2^u*(4*((m-1)/3^190)) := by
    unfold index
    rcases kd with eq|eq <;> simp only [Prod.mk.injEq] at eq <;>
      obtain ⟨rfl,rfl,rfl⟩:=eq <;> omega
  rw [lead,shortcutOddCount_add_pow,shortcutIterate_add_two_pow_mul,base.1,base.2]
  have eq:=Nat.mul_div_cancel' h
  constructor <;> omega

theorem follow (dv : 2^(i+67) ∣ m+1) (ip : 0 < i)
    (pre : T^[u] x=4*m+1 ∧ O u x=190) :
    T^[i+(u+2)] x=T^[i] m ∧ O (i+(u+2)) x=i+190 := by
  have o := primary_odd dv
  have c := primary_count dv
  have e : T (4*m+1) = 6*m+2 := by
    rw [shortcutStep_of_mod_two_eq_one (by omega)];omega
  have g : T (6*m+2)=3*m+1 := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega)];omega
  have r : T (3*m+1)=T m := by
    rw [shortcutStep_of_mod_two_eq_zero (by omega),shortcutStep_of_mod_two_eq_one o]
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero ip.ne'
  rw [shortcutOddCount_succ_mod,o] at c
  constructor
  · rw [show l+1+(u+2) = (l+3)+u by omega,Function.iterate_add_apply,pre.1,
        Function.iterate_succ_apply, e, Function.iterate_succ_apply,g,
        Function.iterate_succ_apply,r,Function.iterate_succ_apply]
  rw [show l+1+(u+2) = u+(l+3) by omega,shortcutOddCount_iterate_add,
      pre.1,pre.2,shortcutOddCount_succ_mod,e,shortcutOddCount_succ_mod,g,
      shortcutOddCount_succ_mod,r]
  omega

#print axioms tail_cut
#print axioms price
#print axioms follow
end CollatzConjecture.UnitPrice

/-!
# Inverse intercepts in the initial odd run

The positive intercept a evolves by the shortcut for 3a−1. Reversing
one odd step decreases the number of remaining factors of three by
one. Reversing an even step doubles a. This gives both the floor and
the exclusion of the two signed starts through that run.
-/
namespace CollatzConjecture.UnitPrice

local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

def S (a : ℕ) : ℕ := if a%2=0 then a/2 else (3*a-1)/2

def signCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, a => a%2 + signCount j (S a)

variable {m i j x p : ℕ}

private theorem peel {r n : ℕ} (d : 2^(r+1) ∣ n) :
    n/2^r = 2*(n/2^(r+1)) := by
  obtain ⟨y,e⟩ := d
  rw [e, Nat.mul_div_cancel_left y (by positivity), pow_succ, mul_assoc,
    Nat.mul_div_cancel_left _ (by positivity)]

theorem reverse (dv : 2^(i+67) ∣ m+1) (meet : T^[j] x = T^[i] m)
    (le : O j x ≤ i) :
    ∃ a e r : ℕ, 1 ≤ a ∧ a≤2^e ∧ e+O j x=j ∧ r+O j x=i ∧
      x+a=2^e*(3^r*((m+1)/2^r)) ∧ S^[j] a=1 ∧ signCount j a=O j x := by
  induction j generalizing x with
  | zero =>
    have d : 2^i ∣ m+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dv
    have de := Nat.mul_div_cancel' d
    have pos : 0<(m+1)/2^i := Nat.pos_of_ne_zero (by
      intro bad
      rw [bad,mul_zero] at de
      omega)
    have eq := shortcutIterate_two_pow_mul_sub_one_add_one i pos
    rw [de,Nat.add_sub_cancel] at eq
    change x=T^[i] m at meet
    exact ⟨1,0,i,by decide,by decide,rfl,by change i+0=i; rfl,
      by rw [meet,eq,pow_zero,one_mul],rfl,rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply] at meet
    rw [shortcutOddCount_succ_mod] at le ⊢
    obtain ⟨a,e,r,ha,ab,el,rl,eq,last,cnt⟩ := ih meet (by omega)
    by_cases even : x%2=0
    · have tx := two_mul_shortcutStep_of_mod_two_eq_zero even
      have sa : S (2*a)=a := by unfold S; split <;> omega
      refine ⟨2*a,e+1,r,by omega,by rw [pow_succ]; omega,by omega,by omega,?_,?_,?_⟩
      · rw [pow_succ, mul_comm (2^e) 2, mul_assoc, ← eq]
        omega
      · rw [Function.iterate_succ_apply,sa,last]
      · rw [signCount,sa,cnt]
        omega
    · have tx := two_mul_shortcutStep_of_mod_two_eq_one (n:=x) (by omega)
      obtain ⟨r₀,rfl⟩ : ∃ u, r=u+1 := ⟨r-1,by omega⟩
      have d : 2^(r₀+1) ∣ m+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dv
      let w := 2^e*(3^r₀*((m+1)/2^r₀))
      have tw : 2*(T x+a)=3*w := by
        rw [eq]
        unfold w
        rw [peel d,pow_succ]
        ring
      have aw : 3*(w-x)=2*a+1 := by omega
      have sa : S (w-x)=a := by unfold S; split <;> omega
      refine ⟨w-x,e,r₀,by omega,by omega,by omega,by omega,?_,?_,?_⟩
      · change x+(w-x)=w
        omega
      · rw [Function.iterate_succ_apply,sa,last]
      · rw [signCount,sa,cnt]
        omega

private theorem coeff_floor {a e r : ℕ} (dv : 2^(i+67) ∣ m+1)
    (hr : r≤ i) (ab : a≤2^e) (eq : x+a=2^e*(3^r*((m+1)/2^r))) :
    2^e*m ≤ x := by
  have d : 2^r ∣ m+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dv
  have h := Nat.mul_le_mul_right ((m+1)/2^r) (Nat.pow_le_pow_left (by decide : 2≤3) r)
  rw [Nat.mul_div_cancel' d] at h
  have L := Nat.mul_le_mul_left (2^e) h
  rw [mul_add,mul_one,←eq] at L
  omega

theorem floor (dv : 2^(i+67) ∣ m+1) (meet : T^[j] x=T^[i] m)
    (le : O j x ≤ i) : m ≤ x := by
  obtain ⟨a,e,r,_,ab,_,rl,eq,_⟩ := reverse dv meet le
  have f := coeff_floor dv (r:=r) (by omega) ab eq
  exact (Nat.le_mul_of_pos_left m (by positivity)).trans f

private theorem no_cycle {d l : ℕ} (hl : 1≤l) (hd : d≠1) (loop : S^[l] d=d)
    (endpt : S^[j] d=1) : False := by
  have q : S^[l*j] d = d := by rw [Function.iterate_mul, Function.iterate_fixed loop]
  have e : l*j=(l-1)*j+j := by rw [← Nat.succ_mul, show (l-1).succ=l by omega]
  rw [e,Function.iterate_add_apply,endpt,Function.iterate_fixed (by decide : S 1=1)] at q
  exact hd q.symm

private theorem exclude {k d : ℕ} (pd : 0<d) (hk : k≤67) (hd : d<2^k)
    (dv : 2^(i+67) ∣ m+1) (hp : 0<p) (pm : p ≤ m)
    (meet : T^[j] (2^k*p-d)=T^[i] m) (le : O j (2^k*p-d)≤ i) :
    S^[j] d=1 := by
  obtain ⟨a,e,r,ha,ab,_,rl,eq,last,_⟩ := reverse dv meet le
  have f := coeff_floor dv (r:=r) (by omega) ab eq
  have g := Nat.mul_le_mul_left (2^k) pm
  have pos : 2^k≤2^k*p := Nat.le_mul_of_pos_right _ hp
  have t : 2^e < 2^k := Nat.lt_of_mul_lt_mul_right (a:=m) (by
    omega)
  have D : 2^k ∣ (m+1)/2^r := by
    have dd : 2^(r+k) ∣ m+1 := dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dv
    obtain ⟨u,du⟩ := dd
    rw [du,pow_add,mul_assoc,Nat.mul_div_cancel_left _ (by positivity)]
    exact dvd_mul_right _ _
  have ds : 2^k ∣ 2^k*p-d+a := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right D _) _
  have w : 2^k*p+a=2^k*p-d+a+d := by omega
  have modx := congrArg (fun z => z % 2^k) w
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), zero_add,
    Nat.mod_mod,Nat.mod_eq_of_lt (show a<2^k by omega), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd ds, zero_add, Nat.mod_mod,Nat.mod_eq_of_lt hd] at modx
  exact modx ▸ last

theorem noB (dv : 2^(i+67) ∣ m+1) (hp : 0<p) (pm : p ≤ m)
    (meet : T^[j] (2^63*p-5)=T^[i] m) (le : O j (2^63*p-5)≤ i) : False :=
  no_cycle (l:=3) (by decide) (by decide : (5:ℕ)≠1) (by decide)
    (exclude (by decide) (by decide) (by decide) dv hp pm meet le)

theorem noC (dv : 2^(i+67) ∣ m+1) (hp : 0<p) (pm : p ≤ m)
    (meet : T^[j] (2^67*p-17)=T^[i] m) (le : O j (2^67*p-17)≤ i) : False :=
  no_cycle (l:=11) (by decide) (by decide : (17:ℕ)≠1) (by decide)
    (exclude (by decide) (by decide) (by decide) dv hp pm meet le)

theorem signCount_one (k : ℕ) : signCount k 1=k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [signCount,show S 1=1 by decide,ih]; omega

theorem three (h : S^[j] 3=1) : 3 ≤ j ∧ signCount j 3+2=j := by
  rcases j with _|_|_|j
  · contradiction
  · contradiction
  · contradiction
  · simp only [signCount,show S 3=4 by decide,show S 4=2 by decide,
      show S 2=1 by decide,signCount_one]
    omega

#print axioms reverse
#print axioms floor
#print axioms noB
#print axioms noC
#print axioms three
end CollatzConjecture.UnitPrice

/-!
# Finite price test on the unit progression

The positive orbit is checked until it reaches {1,2} with a slope
margin protecting the whole remaining tail. The negative test stops
at 1, or on overspending its even budget. Timeout leaves a candidate
alive, so the finite fuel makes no assumption about negative orbits.
-/
namespace CollatzConjecture.UnitPrice
open Function
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000


private def screen : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, e, a =>
    if a = 1 then e == 0
    else if a%2 = 0 then e != 0 && screen n (e-1) (S a)
    else screen n e (S a)

private def Winner (k c u q e a : ℕ) : Prop :=
  c=1 ∧ q=190 ∧ e=2 ∧ a=3 ∧ ((k=63 ∧ u=362) ∨ (k=67 ∧ u=366))

private instance (k c u q e a : ℕ) : Decidable (Winner k c u q e a) := by
  unfold Winner
  infer_instance

private def row (k c u q y : ℕ) : Bool :=
  let e := y.log2
  let a := 2^(e+1)-y
  q == 0 || y%2 == 0 || decide (2^k*3^q ≤ 2^(u+e)) || !screen 170 e a ||
    decide (Winner k c u q e a)

private def scan (k c : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, t, r, y => decide (0 < y ∧ y≤2 ∧ 2*2^k*3^r ≤ 2^t)
  | n+1, t, r, y =>
    row k c t r y && scan k c n (t+1) (r+y%2) (if y%2=0 then y/2 else (3*y+1)/2)

private theorem b1 : scan 63 1 420 0 0 (2^63*1-5) = true := by decide +kernel
private theorem b2 : scan 63 2 420 0 0 (2^63*2-5) = true := by decide +kernel
private theorem c1 : scan 67 1 420 0 0 (2^67*1-17) = true := by decide +kernel
private theorem c2 : scan 67 2 420 0 0 (2^67*2-17) = true := by decide +kernel

theorem start63 : T^[362] (2^63-5)=5 ∧ O 362 (2^63-5)=190 := by decide +kernel

theorem start67 : T^[366] (2^67-17)=5 ∧ O 366 (2^67-17)=190 := by decide +kernel

private theorem ones (j : ℕ) : signCount j 1 = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [signCount,show S 1=1 by rfl,ih]
    omega

private theorem allowed {a e i : ℕ} (n : ℕ) (p : S^[i+e] a=1)
    (h : signCount (i+e) a=i) : screen n e a = true := by
  induction n generalizing i e a with
  | zero => rfl
  | succ n ih =>
    rw [screen]
    split
    · subst a
      rw [ones] at h
      exact beq_iff_eq.mpr (by omega)
    obtain ⟨j,r⟩ := Nat.exists_eq_succ_of_ne_zero (show i+e≠0 by
      intro z
      rw [z,iterate_zero_apply] at p
      contradiction)
    rw [r,iterate_succ_apply] at p
    rw [r,signCount] at h
    have bound (u z : ℕ) : signCount u z ≤ u := by
      induction u generalizing z with
      | zero => exact Nat.le_refl _
      | succ u hu =>
        rw [signCount]
        have := hu (S z)
        omega
    split
    · have := bound j (S a)
      rw [Bool.and_eq_true,bne_iff_ne]
      refine ⟨by omega,ih (i:=i) ?_ ?_⟩
      · rwa [show i+(e-1)=j by omega]
      rw [show i+(e-1)=j by omega]
      omega
    refine ih (i:=i-1) ?_ ?_
    · rwa [show i-1+e=j by omega]
    rw [show i-1+e=j by omega]
    omega

private theorem row_ok {k c u q y a e : ℕ}
    (ch : row k c u q y = true)
    (odd : 0<q) (endp : y+a=2^(e+1))
    (ha : 1 ≤ a ∧ a≤2^e) (bit : a%2=1)
    (test : ∃ i, S^[i+e] a=1 ∧ signCount (i+e) a=i)
    (slope : 2^(u+e) < 2^k*3^q) : Winner k c u q e a := by
  have b := endp
  rw [pow_succ] at b
  have z : y.log2=e := (Nat.log2_eq_iff (by omega)).mpr ⟨by omega,by omega⟩
  obtain ⟨i,p,h⟩ := test
  have s := allowed 170 p h
  unfold row at ch
  simp only [z,show 2^(e+1)-y=a by omega, s, Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq, Bool.not_true, Bool.false_eq_true] at ch
  rcases ch with (((u|u)|u)|u)|u
  · omega
  · omega
  · exact (slope.not_ge u).elim
  · exact u.elim
  · exact u

private theorem tail (y i : ℕ) (p : 0<y) (b : y≤2) :
    3^(O i y) ≤ 2^i*2 := by
  have g (k : ℕ) : 0<T^[k] y ∧ T^[k] y≤2 := by
    induction k with
    | zero => exact ⟨p,b⟩
    | succ k ih =>
      rw [iterate_succ_apply']
      rcases (show T^[k] y=1 ∨ T^[k] y=2 by omega) with u|u
      · rw [u,shortcutStep_one]; omega
      rw [u,shortcutStep_two]; omega
  have t := shortcutSlope_mul_le_shortcutIterate i y
  rw [shortcutSlope_eq_three_pow] at t
  exact (Nat.le_mul_of_pos_right _ p).trans (t.trans (Nat.mul_le_mul_left _ (g i).2))

private theorem scan_ok {k c n t r y u q e a : ℕ}
    (ch : scan k c n t r y = true)
    (odd : 0<q) (count : r+O u y=q)
    (endp : T^[u] y + a=2^(e+1)) (ha : 1 ≤ a ∧ a≤2^e) (bit : a%2=1)
    (test : ∃ i, S^[i+e] a=1 ∧ signCount (i+e) a=i)
    (slope : 2^(t+u+e) < 2^k*3^q) : Winner k c (t+u) q e a := by
  induction n generalizing t r y u with
  | zero =>
    rw [scan,decide_eq_true_eq] at ch
    have h : 2^k*3^q ≤ 2^(t+u+e) := by
      calc
        _ = 2^k*3^r*3^(O u y) := by rw [←count,pow_add,mul_assoc]
        _ ≤ 2^k*3^r*(2^u*2) := Nat.mul_le_mul_left _ (tail _ _ ch.1 ch.2.1)
        _ = 2*2^k*3^r*2^u := by ring
        _ ≤ 2^t*2^u := Nat.mul_le_mul_right _ ch.2.2
        _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact (slope.not_ge h).elim
  | succ n ih =>
    rw [scan,Bool.and_eq_true,←shortcutStep_eq_ite_mod] at ch
    cases u with
    | zero =>
      rw [shortcutOddCount] at count
      rw [iterate_zero_apply] at endp
      subst q
      exact row_ok ch.1 odd endp ha bit test slope
    | succ u =>
      simp only [shortcutOddCount, Nat.even_iff] at count
      rw [iterate_succ_apply] at endp
      rw [show t+(u+1)=t+1+u by omega] at slope ⊢
      refine ih ch.2 ?_ endp slope
      split at count <;> omega

theorem rows {k d c u q e a : ℕ}
    (kd : (k,d)=(63,5) ∨ (k,d)=(67,17)) (hc : c=1 ∨ c=2) (odd : 0<q)
    (count : O u (2^k*c-d)=q) (endp : T^[u] (2^k*c-d) + a=2^(e+1))
    (ha : 1 ≤ a ∧ a≤2^e) (bit : a%2=1)
    (test : ∃ i, S^[i+e] a=1 ∧ signCount (i+e) a=i)
    (slope : 2^(u+e) < 2^k*3^q) :
    c=1 ∧ q=190 ∧ e=2 ∧ a=3 ∧ ((k=63 ∧ u=362) ∨ (k=67 ∧ u=366)) := by
  have ch : scan k c 420 0 0 (2^k*c-d) = true := by
    simp only [Prod.mk.injEq] at kd
    rcases kd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hc with rfl|rfl
    · exact b1
    · exact b2
    · exact c1
    · exact c2
  have h := scan_ok (u:=u) ch odd (by simpa using count) endp ha bit test (by simpa using slope)
  rw [zero_add] at h
  exact h

#print axioms rows
#print axioms start63
#print axioms start67
end CollatzConjecture.UnitPrice

namespace CollatzConjecture.UnitPrice

local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem positive_prefix {m u e x y q : ℕ} (big : 2 ≤ m) (d : 3^q ∣ m-1)
    (_o : 0<q) (count : O u x=q) (eq : T^[u] x=2^e*(m-1)+y)
    (lo : 0<y) (hi : y<2^(e+1)) :
    ∃ b : ℕ, 0 < b ∧ x=2^(u+e)*((m-1)/3^q)+b ∧ O u b=q ∧
      T^[u] b=y ∧ 3^q*b<2^(u+e+1) ∧ b*(m+1)<2*x := by
  let w := (m-1)/3^q
  have wm : w*3^q=m-1 := Nat.div_mul_cancel d
  have wp : 0 < w := by
    by_contra bad
    have hw : w=0 := Nat.eq_zero_of_not_pos bad
    rw [hw,zero_mul] at wm
    omega
  have ep : T^[u] x=y+3^(O u x)*(2^e*w) := by
    rw [eq,count,←wm]
    ring
  obtain ⟨b,bp,xb,hb,aff⟩ := PairedRightTrit.«prefix» ep lo
  have xa : x=2^(u+e)*w+b := by rw [xb,pow_add]; ring
  have slope : shortcutSlope u x=shortcutSlope u b := by
    rw [xb,shortcutSlope_add_pow]
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,count] at slope
  have cb : O u b=q := by
    rcases lt_trichotomy (O u b) q with h|h|h
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) h).ne slope.symm).elim
    · exact h
    · exact ((Nat.pow_lt_pow_right (by decide : 1 < (3:ℕ)) h).ne slope).elim
  rw [count] at aff
  have ub : 3^q*b<2^(u+e+1) := by
    calc
      3^q*b ≤ 2^u*y := aff
      _ < 2^u*2^(e+1) := Nat.mul_lt_mul_of_pos_left hi (by positivity)
      _ = _ := by rw [←pow_add]; congr 1
  refine ⟨b,bp,xa,cb,hb,ub,?_⟩
  have price := Nat.mul_lt_mul_of_pos_right ub wp
  rw [pow_succ] at price
  have wm' : w*3^q+1=m := by omega
  calc
    b*(m+1) = (3^q*b)*w+2*b := by rw [←wm']; ring
    _ < (2^(u+e)*2)*w+2*b := Nat.add_lt_add_right price _
    _ = 2*x := by rw [xa]; ring


/-- The positive remainder of either visitor can only have its first or
second positive index. -/
theorem residue_index {k d b q n p x w : ℕ}
    (visitor : (k = 63 ∧ d = 5) ∨ (k = 67 ∧ d = 17))
    (pos : 0 < b) (size : b < 2^(k+1)) (odds : 0 < q)
    (small : 3^q*b < 2^(n+1)) (start : 2^k*p = d+x)
    (split : x = 2^n*w+b) (ww : Even w) :
    ∃ c : ℕ, (c = 1 ∨ c = 2) ∧ b = 2^k*c-d := by
  have three : 3 ≤ 3^q := by
    simpa using (Nat.pow_le_pow_right (n := 3) (by decide) (show 1 ≤ q by omega))
  have bound := (Nat.mul_le_mul_right b three).trans_lt small
  obtain ⟨v, hv⟩ := ww
  have terms : 2^k*p = 2^(n+1)*v+(d+b) := by
    rw [start,split,hv,pow_succ]; ring
  have divide (i : ℕ) (a : i ≤ k) (h : i ≤ n+1) : 2^i ∣ d+b := by
    apply (Nat.dvd_add_iff_right ((Nat.pow_dvd_pow 2 h).trans (Nat.dvd_mul_right _ v))).mpr
    rw [←terms]
    exact (Nat.pow_dvd_pow 2 a).trans (Nat.dvd_mul_right _ p)
  have wide : k ≤ n+1 := by
    by_contra! short
    have z := divide (n+1) (by omega) (by omega)
    have zd := Nat.le_of_dvd (show 0 < d+b by omega) z
    by_cases large : 5 ≤ n+1
    · have h := Nat.pow_le_pow_right (n := 2) (by decide) large
      have hd : d ≤ 17 := by rcases visitor with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
      norm_num at h
      omega
    · have hn : n ≤ 3 := by omega
      rcases visitor with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
        interval_cases n <;> norm_num at z bound <;> omega
  obtain ⟨c, hc⟩ := divide k (le_refl _) wide
  refine ⟨c, ?_, by omega⟩
  rcases visitor with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    norm_num at size hc <;> omega




private theorem one_orbit_clock (u : ℕ) (odd : Odd (shortcutStep^[u] 1)) :
    u = 2 * shortcutOddCount u 1 := by
  induction u using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    have z : shortcutStep^[1] 1 = 2 := by decide
    rw [z] at odd
    exact (by decide : ¬ Odd (2:ℕ)) odd |>.elim
  | more n ih _ =>
    have z : shortcutStep^[2] 1 = 1 := by decide
    have c : shortcutOddCount 2 1 = 1 := by decide
    rw [show n+2=2+n by omega, shortcutOddCount_iterate_add, z, c]
    rw [Function.iterate_add_apply, z] at odd
    have := ih odd
    omega

/-- An odd endpoint for the positive remainder forces the visitor to start at least at m. -/
theorem no_x_lt {m u e x q b : ℕ} (big : 2 ≤ m) (d : 3^q ∣ m-1)
    (xb : x=2^(u+e)*((m-1)/3^q)+b) (hb : 0<b) (price : b*(m+1)<2*x)
    (count : shortcutOddCount u b=q) (odd : Odd (shortcutStep^[u] b)) : m ≤ x := by
  by_contra! h
  have beq : b=1 := by
    by_contra! ne
    have b2 : 2 ≤ b := by omega
    have := Nat.mul_le_mul_right (m+1) b2
    omega
  subst b
  have eq := one_orbit_clock u odd
  rw [count] at eq
  have pow_le : 3^q ≤ 2^(u+e) := by
    calc
      3^q ≤ (2^2)^q := Nat.pow_le_pow_left (by decide) q
      _ = 2^u := by rw [←pow_mul, eq]
      _ ≤ 2^(u+e) := Nat.pow_le_pow_right (by decide) (by omega)
  have p := Nat.mul_le_mul_right ((m-1)/3^q) pow_le
  rw [Nat.mul_div_cancel' d] at p
  omega



/-- Both visitors have one of two positive representatives, and the
    coefficient in the price formula is strictly below one. -/
theorem positive_visitor {m u e x q b k delta p : ℕ}
    (visitor : (k=63 ∧ delta=5) ∨ (k=67 ∧ delta=17))
    (big : 2 ≤ m) (modd : Odd m) (d : 3^q ∣ m-1) (qo : 0<q)
    (pp : 0<p) (pm : p ≤ m) (form : x=2^k*p-delta)
    (bp : 0<b) (xb : x=2^(u+e)*((m-1)/3^q)+b)
    (small : 3^q*b<2^(u+e+1)) (price : b*(m+1)<2*x) :
    (∃ c : ℕ, (c=1 ∨ c=2) ∧ b=2^k*c-delta) ∧ 2^(u+e) < 2^k*3^q := by
  let w := (m-1)/3^q
  have wm : 3^q*w=m-1 := Nat.mul_div_cancel' d
  have wp : 0 < w := by
    by_contra bad
    rw [Nat.eq_zero_of_not_pos bad,mul_zero] at wm
    omega
  have ww : Even w := by
    rw [Nat.even_iff]
    have od : Odd ((3:ℕ)^q) := (show Odd (3:ℕ) by decide).pow
    have mo := congrArg (fun n : ℕ => n%2) wm
    change (3^q*w)%2=(m-1)%2 at mo
    rw [Nat.mul_mod,Nat.odd_iff.mp od,one_mul,Nat.mod_mod] at mo
    obtain ⟨v,hv⟩ := modd
    omega
  have dk : delta ≤ 2^k := by rcases visitor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have start : 2^k*p=delta+x := by
    have := dk.trans (Nat.le_mul_of_pos_right _ pp)
    omega
  have atmost := Nat.mul_le_mul_left (2^k) pm
  have bound : b < 2^(k+1) := by
    by_contra! no
    have := Nat.mul_le_mul_right (m+1) no
    rw [pow_succ] at this
    nlinarith
  obtain ⟨c,hc,bc⟩ := residue_index visitor bp bound qo small start xb ww
  refine ⟨⟨c,hc,bc⟩,?_⟩
  have c1 : 0 < c := by omega
  have ck : 2^k ≤ 2^k*c := Nat.le_mul_of_pos_right _ c1
  have add : 2^k*p=2^(u+e)*w+2^k*c := by
    change x=2^(u+e)*w+b at xb
    omega
  have gm : 2^k*(m-1)+2^k=2^k*m := by
    conv => rhs; rw [show m=(m-1)+1 by omega]
    ring
  have prod : 2^(u+e)*w ≤ (2^k*3^q)*w := by
    rw [Nat.mul_assoc,wm]
    omega
  have cap := Nat.le_of_mul_le_mul_right prod wp
  apply lt_of_le_of_ne cap
  intro equal
  have th : 3 ∣ 3^q := by
    simpa using Nat.pow_dvd_pow 3 (show 1 ≤ q by omega)
  have contra : 3 ∣ (2:ℕ)^(u+e) := by rw [equal]; exact dvd_mul_of_dvd_right th _
  exact (by decide : ¬(3 ∣ (2:ℕ))) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow contra)

#print axioms positive_prefix
#print axioms no_x_lt
#print axioms positive_visitor
end CollatzConjecture.UnitPrice

namespace CollatzConjecture.UnitPrice
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1024

variable {m i j x k d p D : ℕ}

/-- Equality at the primary clock gives exact positive and negative
    descriptions at the same intermediate odd input. -/
theorem shape (big : 2 ≤ m) (dv : 2^(i+67) ∣ m+1) (meet : T^[j] x=T^[i] m)
    (more : i < O j x) :
    ∃ u e y a : ℕ, u+(i+e)=j ∧ 0 < O u x ∧ O u x+i=O j x ∧
      T^[u] x=2^e*(m-1)+y ∧ 0< y ∧ y<2^(e+1) ∧ y%2=1 ∧
      y+a=2^(e+1) ∧ 1≤ a ∧ a≤2^e ∧ a%2=1 ∧
      S^[i+e] a=1 ∧ signCount (i+e) a=i := by
  obtain ⟨u,l,eq,o,c,bit⟩:=tail_cut more
  have w : T^[l] (T^[u] x) = T^[i] m := by
    rw [←Function.iterate_add_apply,add_comm,eq,meet]
  obtain ⟨a,e,r,h₁,h₂,h₃,h₄,h₅,f,g⟩:=reverse dv w c.le
  have rz : r=0 := by omega
  rw [rz,pow_zero,pow_zero,Nat.div_one,one_mul] at h₅
  have ob : T^[u] x%2=1 := by
    rcases bit with ⟨n,z⟩|b
    · rw [n,Function.iterate_zero_apply] at w
      rw [w,z,Function.iterate_zero_apply]
      exact primary_odd dv
    exact b.2
  obtain ⟨y,p,q,t,b,s,z⟩:=terminal h₁ h₂ h₅ ob big
  have el : i+e=l := by omega
  refine ⟨u,e,y,a,by omega,o,?_,z,p,q,t,s,h₁,h₂,b,?_,?_⟩
  · rw [←eq,shortcutOddCount_iterate_add,c]
  · rw [el,f]
  rw [el,g,c]

theorem no_smaller (big : 2 ≤ m) (dv : 2^(i+67) ∣ m+1) (h : 3^D ∣ m-1)
    (meet : T^[j] x=T^[i] m) (cap : O j x≤ i+D) : m≤ x := by
  rcases le_or_gt (O j x) i with le|gt
  · exact floor dv meet le
  obtain ⟨u,e,y,_,_,o,c,w,lo,hi,bit,_⟩:=shape big dv meet gt
  have div := dvd_trans (pow_dvd_pow 3 (by omega : O u x≤ D)) h
  obtain ⟨b,bp,xb,z,r,_,val⟩:=positive_prefix big div o rfl w lo hi
  exact no_x_lt big div xb bp val z (Nat.odd_iff.mpr (by rw [r,bit]))

/-- The two prices are rigid even though j was not fixed beforehand. -/
theorem rigid (kind : (k=63 ∧ d=5) ∨ (k=67 ∧ d=17))
    (big : 2 ≤ m) (dv : 2^(i+67) ∣ m+1) (h : 3^D ∣ m-1)
    (pp : 0<p) (pm : p ≤ m) (hx : x=2^k*p-d)
    (meet : T^[j] x=T^[i] m) (cap : O j x≤ i+D) :
    p=index m ∧ 0< i ∧ O j x=i+190 ∧
      ((k=63 ∧ j=i+364) ∨ (k=67 ∧ j=i+368)) := by
  have more : i < O j x := by
    by_contra! small
    subst x
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact noB dv pp pm meet small
    exact noC dv pp pm meet small
  obtain ⟨u,e,y,a,clk,o,c,w,lo,hi,_,endp,ha,ea,ao,g,t⟩:=shape big dv meet more
  have div := dvd_trans (pow_dvd_pow 3 (by omega : O u x≤ D)) h
  obtain ⟨b,bp,xb,z,r,sm,val⟩:=positive_prefix big div o rfl w lo hi
  obtain ⟨⟨v,hv,eb⟩,slope⟩ := positive_visitor kind big (Nat.odd_iff.mpr (primary_odd dv))
    div o pp pm hx bp xb sm val
  have kd : (k,d)=(63,5) ∨ (k,d)=(67,17) := by simpa only [Prod.mk.injEq] using kind
  rw [eb] at z r xb
  obtain ⟨vv,cnt,ee,aa,cl⟩:=rows kd hv o z (r ▸ endp : T^[u] (2^k*v-d)+a=2^(e+1))
    ⟨ha,ea⟩ ao ⟨i,g,t⟩ slope
  rw [aa] at g
  have f := (three g).1
  refine ⟨?_,by omega,by omega,by omega⟩
  rw [ee,cnt,vv] at xb
  unfold index
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [show u=362 by omega] at xb
    omega
  rw [show u=366 by omega] at xb
  omega

theorem spectrum_B (big : 2 ≤ m) (dv : 2^(i+67) ∣ m+1)
    (h : 3^D ∣ m-1) (large : 190 ≤ D) (pp : 0<p) (pm : p ≤ m) :
    T^[j] (2^63*p-5)=T^[i] m ∧ O j (2^63*p-5)≤ i+D ↔
      p=index m ∧ 0< i ∧ j=i+364 := by
  constructor
  · rintro ⟨meet,cap⟩
    obtain ⟨eq,o,_,k⟩:=rigid (k:=63) (d:=5) (by decide) big dv h pp pm rfl meet cap
    exact ⟨eq,o,by omega⟩
  rintro ⟨rfl,o,rfl⟩
  have a := front big (dvd_trans (pow_dvd_pow 3 large) h)
    (k:=63) (d:=5) (u:=362) (by decide) start63
  obtain ⟨z,c⟩:=follow dv o a
  exact ⟨z,c.le.trans (by omega)⟩

theorem spectrum_C (big : 2 ≤ m) (dv : 2^(i+67) ∣ m+1)
    (h : 3^D ∣ m-1) (large : 190 ≤ D) (pp : 0<p) (pm : p ≤ m) :
    T^[j] (2^67*p-17)=T^[i] m ∧ O j (2^67*p-17)≤ i+D ↔
      p=index m ∧ 0< i ∧ j=i+368 := by
  constructor
  · rintro ⟨meet,cap⟩
    obtain ⟨eq,o,_,k⟩:=rigid (k:=67) (d:=17) (by decide) big dv h pp pm rfl meet cap
    exact ⟨eq,o,by omega⟩
  rintro ⟨rfl,o,rfl⟩
  have a := front big (dvd_trans (pow_dvd_pow 3 large) h)
    (k:=67) (d:=17) (u:=366) (by decide) start67
  obtain ⟨z,c⟩:=follow dv o a
  exact ⟨z,c.le.trans (by omega)⟩

#print axioms no_smaller
#print axioms rigid
#print axioms spectrum_B
#print axioms spectrum_C
end CollatzConjecture.UnitPrice

namespace CollatzConjecture.UnitPrice
open Function
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 2000000

private theorem exact_high {m u e x y D : ℕ}
    (big : 2 ≤ m) (d : 3^D ∣ m-1) (pos : 0<D) (count : O u x=D)
    (eq : T^[u] x=2^e*(m-1)+y) (lo : 0<y) (hi : y<2^(e+1)) :
    ∃ r, r < u ∧ T^[r] x%2=1 ∧ D*(m-1)<6*T^[r] x := by
  obtain ⟨b,pb,xb,_⟩ := positive_prefix big d pos count eq lo hi
  have strict : 2^(u+e)*(m-1) < 3^D*x := by
    rw [xb,Nat.mul_add,Nat.mul_left_comm (3^D),Nat.mul_div_cancel' d]
    exact Nat.lt_add_of_pos_right (by positivity)
  let K := D*(m-1)/2
  by_contra! no
  have h := PairedRightTrit.portion (k:=u) (l:=0) (y:=x) (M:=K) (by
    intro r h odd
    have := no r h odd
    unfold K
    omega)
  rw [Nat.add_zero,shortcutSlope_eq_three_pow,count,eq] at h
  have den : (m-1+2)*K ≤ (m-1)*(K+D) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm (m-1) D]
    unfold K
    omega
  have top : 2^e*(m-1)+y ≤ 2^e*(m-1+2) := by
    rw [Nat.mul_add]
    rw [pow_succ] at hi
    omega
  apply (Nat.mul_lt_mul_of_pos_right strict (show 0<K+D by omega)).not_ge
  calc
    _ ≤ 2^u*(2^e*(m-1)+y)*K := h
    _ ≤ 2^u*(2^e*(m-1+2))*K := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ top)
    _ = 2^(u+e)*((m-1+2)*K) := by rw [pow_add]; ring
    _ ≤ 2^(u+e)*((m-1)*(K+D)) := Nat.mul_le_mul_left _ den
    _ = _ := by rw [Nat.mul_assoc]

theorem high_strict {m u e x y D : ℕ}
    (big : 2 ≤ m) (d : 3^D ∣ m-1) (pos : 0<D) (count : D < O u x)
    (eq : T^[u] x=2^e*(m-1)+y) (lo : 0<y) (hi : y<2^(e+1)) :
    ∃ r, 0 < r ∧ r < u ∧ T^[r] x%2=1 ∧ D*(m-1)<6*T^[r] x := by
  have h := count
  obtain ⟨k,l,f,p,o⟩ := PairedRightTrit.cut h
  have endp : T^[l] (T^[k] x) = 2^e*(m-1)+y := by
    rw [←iterate_add_apply,Nat.add_comm l,f,eq]
  obtain ⟨r,t,a,b⟩ := exact_high big d pos o endp lo hi
  exact ⟨r+k,by omega,by omega,by rw [iterate_add_apply]; exact a,
    by rw [iterate_add_apply]; exact b⟩

/-- Any such arrival pays a height cost at an actual odd input.
There is no visitor clock cap or upper bound on its odd count. -/
theorem high {m u e x y D : ℕ}
    (big : 2 ≤ m) (d : 3^D ∣ m-1) (pos : 0<D) (count : D ≤ O u x)
    (eq : T^[u] x=2^e*(m-1)+y) (lo : 0<y) (hi : y<2^(e+1)) :
    ∃ r, r < u ∧ T^[r] x%2=1 ∧ D*(m-1)<6*T^[r] x := by
  rcases count.eq_or_lt with h|h
  · exact exact_high big d pos h.symm eq lo hi
  obtain ⟨r,_,a⟩ := high_strict big d pos h eq lo hi
  exact ⟨r,a⟩

#print axioms high_strict
#print axioms high
end CollatzConjecture.UnitPrice

/-!
# Arbitrarily large unit centers with a later affordable visit

The two residue conditions on w are compatible. Writing A=I+67 and
m=2^A w−1, an odd run and a run of halvings land exactly on B(p).
The meeting is outside the first I steps of the center.
-/
namespace CollatzConjecture.UnitPrice

private theorem common (A D u v N : ℕ) :
    ∃ w a b : ℕ, N < w ∧ w=u+2^A*a ∧ w=v+3^D*b := by
  obtain ⟨z,h,g⟩ := Nat.chineseRemainder
    (Nat.Coprime.pow A D (by decide : Nat.Coprime 2 3)) u v
  let w := z+2^A*3^D*(u+v+N+1)
  have big : u+v+N+1 ≤ 2^A*3^D*(u+v+N+1) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have f : u ≡ w [MOD 2^A] := by
    unfold w
    rw [mul_assoc]
    simpa [Nat.ModEq] using h.symm
  have t : v ≡ w [MOD 3^D] := by
    unfold w
    rw [mul_comm (2^A) (3^D),mul_assoc]
    simpa [Nat.ModEq] using g.symm
  obtain ⟨a,ea⟩ := (Nat.modEq_iff_exists_eq_add (by unfold w;omega : u ≤ w)).mp f
  obtain ⟨b,eb⟩ := (Nat.modEq_iff_exists_eq_add (by unfold w;omega : v ≤ w)).mp t
  exact ⟨w,a,b,by unfold w; omega,ea,eb⟩

private theorem parameters (A D N : ℕ) :
    ∃ w p : ℕ, N+1 < w ∧ 3^D ∣ 2^A*w-2 ∧
      1+2^(A+63)*p=5*2^A+3^A*w := by
  obtain ⟨y,a,b,_,ya,yb⟩ := common A D 0 2 0
  obtain ⟨z,p₀,c,_,zp,zc⟩ := common (A+63) A 1 (5*2^A) 0
  obtain ⟨w,s,t,wn,wc,wa⟩ := common (A+63) D c a (N+1)
  refine ⟨w,p₀+3^A*s,wn,?_,?_⟩
  · have ya' : 2^A*a=2+3^D*b := by omega
    refine ⟨b+2^A*t,?_⟩
    rw [wa, mul_add, ya']
    have : 3^D*(b+2^A*t)=3^D*b+2^A*(3^D*t) := by ring
    omega
  · rw [wc,mul_add (2^(A+63)),← add_assoc,← zp,zc]
    ring

theorem later (I D N : ℕ) :
    ∃ m p : ℕ, N < m ∧ 2^(I+67) ∣ m+1 ∧ 3^D ∣ m-1 ∧ 0 < p ∧
      2^40*p ≤ m ∧ shortcutStep^[2*(I+67)] m=2^63*p-5 := by
  let A := I+67
  obtain ⟨w,p,wn,trit,eq⟩ := parameters A D N
  have tw : w≤2^A*w := Nat.le_mul_of_pos_left _ (by positivity)
  let m := 2^A*w-1
  have dm : m+1=2^A*w := by unfold m; omega
  have de : 2^A*(2^63*p)+1=2^A*5+3^A*w := by
    rw [←mul_assoc,←pow_add,add_comm,eq,mul_comm 5]
  have pp : 0 < p := by
    by_contra! h
    have h2 : 0<2^A := by positivity
    rw [show p=0 by omega,mul_zero,mul_zero,mul_comm (2^A) 5] at de
    omega
  have ob : 3^A*w≤2^A*(m+1) := by
    rw [dm,←mul_assoc,←pow_add,←two_mul,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) A)
  have bound : 2^63*p ≤ m+6 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^A by positivity)
    rw [show m+6=5+(m+1) by omega,mul_add]
    omega
  refine ⟨m,p,by omega,?_,?_,pp,by omega,?_⟩
  · exact ⟨w,dm⟩
  · exact trit
  · have mid : 3^A*w-1=2^A*(2^63*p-5) := by
      rw [Nat.mul_sub]
      omega
    change shortcutStep^[2*A] (2^A*w-1)=2^63*p-5
    rw [two_mul, Function.iterate_add_apply, shortcutIterate_two_pow_mul_sub_one,mid,
      shortcutIterate_two_pow_mul]

#print axioms later
end CollatzConjecture.UnitPrice

namespace CollatzConjecture.UnitPrice
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 2600000
set_option maxRecDepth 50000
set_option exponentiation.threshold 1024

variable {m i j x p D : ℕ}

def Cheap (m x : ℕ) : Prop :=
  x < m ∨ ∃ p, 0 < p ∧ 2^40*p ≤ m ∧ (x = 2^63*p-5 ∨ x = 2^67*p-17)

/-- No upper bound on visitor time, number of odd inputs, or orbit size.
The odd excursion must be strictly before the meeting. -/
theorem excursion (big : 2 ≤ m) (dv : 2^(i+67) ∣ m+1) (h : 3^D ∣ m-1)
    (large : 190 ≤ D) (buyer : Cheap m x) (meet : T^[j] x=T^[i] m) :
    i+D < O j x ∧ ∃ r, 0 < r ∧ r < j ∧ T^[r] x%2=1 ∧ D*(m-1)<6*T^[r] x := by
  have more : i+D < O j x := by
    by_contra! cap
    rcases buyer with sm|⟨p,po,pay,eq⟩
    · exact sm.not_ge (no_smaller big dv h meet cap)
    have above := (price big (dvd_trans (pow_dvd_pow 3 large) h)).2.1
    rcases eq with rfl|rfl
    · have e := ((spectrum_B big dv h large po (by omega)).mp ⟨meet,cap⟩).1
      omega
    have e := ((spectrum_C big dv h large po (by omega)).mp ⟨meet,cap⟩).1
    omega
  obtain ⟨u,e,y,a,clk,_,f,l,lo,hi,_⟩:=shape big dv meet (by omega)
  obtain ⟨r,g,k,z,a₁⟩ := high_strict big h (by omega) (by omega : D < O u x) l lo hi
  exact ⟨more,r,g,by omega,z,a₁⟩

/-- Every initial window and every height multiplier admit arbitrarily
large inputs satisfying the obstruction and also a direct later hit at
the original H budget. -/
theorem coexist (I D N : ℕ) (large : 190 ≤ D) :
    ∃ m p : ℕ, N < m ∧ 2^(I+67) ∣ m+1 ∧ 3^D ∣ m-1 ∧
      0 < p ∧ 2^40*p ≤ m ∧ T^[2*(I+67)] m=2^63*p-5 ∧
      ∀ i j x : ℕ, i ≤ I → Cheap m x → T^[j] x=T^[i] m →
      i+D < O j x ∧ ∃ r, 0 < r ∧ r < j ∧ T^[r] x%2=1 ∧ D*(m-1)<6*T^[r] x := by
  obtain ⟨m,p,o,d,h,po,paid,g⟩:=later I D (N+2)
  refine ⟨m,p,by omega,d,h,po,paid,g,fun i j x b f eq => ?_⟩
  exact excursion (by omega : 2 ≤ m)
    (dvd_trans (pow_dvd_pow 2 (by omega : i+67 ≤ I+67)) d) h large f eq

#print axioms excursion
#print axioms coexist
end CollatzConjecture.UnitPrice
