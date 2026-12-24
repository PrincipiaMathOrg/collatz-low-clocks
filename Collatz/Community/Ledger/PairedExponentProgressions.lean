import Collatz.Community.Ledger.PairedDirect

namespace CollatzConjecture.PairedPowerUnit

private theorem base (b : ℕ) : ∃ z : ℕ, 4^b=3*z+1 ∧ z%3=b%3 := by
  induction b with
  | zero => exact ⟨0,rfl,rfl⟩
  | succ b ih =>
    obtain ⟨z,hz,res⟩ := ih
    refine ⟨4*z+1,?_,by omega⟩
    rw [pow_succ,hz]
    ring

private theorem layer (n b : ℕ) :
    ∃ z : ℕ, 2^(2*3^n*b)=3^(n+1)*z+1 ∧ z%3=b%3 := by
  induction n with
  | zero =>
    simpa only [pow_zero,mul_one,pow_mul,Nat.zero_add,pow_one,show (2:ℕ)^2=4 by decide] using base b
  | succ n ih =>
    obtain ⟨z,powz,res⟩ := ih
    let A := 3^n*z
    refine ⟨z*(1+3*(A+A^2)),?_,?_⟩
    · rw [show 2*3^(n+1)*b=(2*3^n*b)*3 by rw [pow_succ]; ring,pow_mul,powz]
      dsimp [A]
      simp only [pow_succ (3:ℕ) (n+1),pow_succ (3:ℕ) n]
      ring
    · rw [Nat.mul_mod,show (1+3*(A+A^2))%3=1 by omega,mul_one,Nat.mod_mod,res]

/-- The quotient after removing 3^k has leading trit b modulo 3. -/
theorem power_unit {k : ℕ} (hk : 1≤k) (b : ℕ) :
    ∃ z : ℕ, 2^(2*3^(k-1)*b)=3^k*z+1 ∧ z%3=b%3 := by
  obtain ⟨z,h,r⟩ := layer (k-1) b
  exact ⟨z,by rwa [Nat.sub_add_cancel hk] at h,r⟩

private theorem two_even_mod (n : ℕ) : (2:ℕ)^(2*n)%3=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+2 by omega,pow_add,Nat.mul_mod,ih]
    decide

/-- The two admissible input trits give a quotient whose binary lift is 2 modulo 6. -/
theorem power_unit_door {k b : ℕ} (hk : 2≤k)
    (door : (Even k ∧ b%3=2) ∨ (Odd k ∧ b%3=1)) :
    ∃ z j : ℕ, 2^(2*3^(k-1)*b)=3^k*z+1 ∧ 2^k*z=6*j+2 := by
  obtain ⟨z,hz,res⟩ := power_unit (by omega : 1≤k) b
  have trit : (2^k*z)%3=2 := by
    rw [Nat.mul_mod,res]
    rcases door with ⟨⟨n,hn⟩,hb⟩|⟨⟨n,hn⟩,hb⟩
    · rw [show k=2*n by omega,two_even_mod,hb]
    · rw [show k=2*n+1 by omega,pow_succ,Nat.mul_mod (2^(2*n)),two_even_mod,hb]
  have even : (2^k*z)%2=0 := by
    have he : 2^k*z=2*(2^(k-1)*z) := by
      conv => lhs; rw [show k=k-1+1 by omega,pow_succ']
      ring
    omega
  exact ⟨z,(2^k*z)/6,hz,by omega⟩

#print axioms power_unit
#print axioms power_unit_door
end CollatzConjecture.PairedPowerUnit

/-!
# A priced B path for binary dilates, and remote Mersenne H and J

The initial 341 steps are the first path of PairedDirect. Keeping the
actual fee through the extra odd and even steps saves one ternary digit.
-/
namespace CollatzConjecture.PairedJointRemote
open PairedOrbitCover PairedGapTransfer Function
local notation "T" => shortcutStep
set_option maxHeartbeats 800000
set_option maxRecDepth 65000
set_option exponentiation.threshold 1000

private theorem first (u : ℕ) (p : 0<u) :
    T^[341] (B (2^278*u-1295)) = 3^201*u-1 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let a := 2^341-(2^63*1295+5)
  have h : T^[341] a=3^201-1 := by decide +kernel
  have s : shortcutSlope 341 a=3^201 := by decide +kernel
  rw [show B (2^278*(w+1)-1295)=a+2^341*w by unfold B a; omega,
      shortcutIterate_add_pow,h,s]
  omega

/-- The same B path pays the full price and lands exactly at n. -/
theorem path {n i k u : ℕ} (trit : 2^i*n+1=3^(201+k)*u)
    (price : 2^(318+k+i) ≤ (3:ℕ)^(201+k)) :
    ∃ p, 0<p ∧ 2^40*p ≤ n ∧ T^[i+(k+341)] (B p)=n := by
  have pu : 0<u := Nat.pos_of_mul_pos_left (show 0<3^(201+k)*u by rw [←trit]; omega)
  have pos : 0<2^k*u := Nat.mul_pos (Nat.two_pow_pos _) pu
  refine ⟨2^278*(2^k*u)-1295,by omega,?_,?_⟩
  · have paid := Nat.mul_le_mul_right u price
    rw [←trit,show 2^(318+k+i)*u=2^i*(2^318*(2^k*u)) by
      rw [pow_add,pow_add];ring] at paid
    have lt : 2^40*(2^278*(2^k*u)-1295) < 2^318*(2^k*u) := by omega
    have d := Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos i)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
    omega
  rw [iterate_add_apply,iterate_add_apply,first _ pos,
    Nat.mul_left_comm (3^201) (2^k),shortcutIterate_two_pow_mul_sub_one,
    Nat.mul_left_comm (3^k) (3^201),← Nat.mul_assoc,←pow_add,
    ←trit,Nat.add_sub_cancel,shortcutIterate_two_pow_mul]

theorem H_priced {n i k : ℕ} (d : 3^(201+k) ∣ 2^i*n+1)
    (price : 2^(318+k+i) ≤ (3:ℕ)^(201+k)) : Hit n (n/2^40+1) := by
  obtain ⟨u,trit⟩ := d
  obtain ⟨p,o,b,t⟩ := path trit price
  refine .inr ⟨p,o,?_,0,i+(k+341),t.symm⟩
  rw [Nat.lt_succ_iff,Nat.le_div_iff_mul_le (by decide),Nat.mul_comm]
  exact b

/-- A linear allowance for all dilations, using 2^84 ≤ 3^53. -/
theorem H_linear {n i k : ℕ} (d : 3^(201+k) ∣ 2^i*n+1)
    (budget : 53*i ≤ 31*k+30) : Hit n (n/2^40+1) := by
  apply H_priced d
  apply le_of_not_gt
  intro l
  apply (Nat.pow_lt_pow_left l (by decide : 53≠0)).not_ge
  calc
    _ ≤ ((2:ℕ)^318)^53*2^30*(2^84)^k := by
      simp only [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (3^201)^53*(3^53)^k :=
      Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) k)
    _ = _ := by
      simp only [←pow_mul,←pow_add]
      congr 1
      omega

theorem H {n i : ℕ} (d : 3^(201+2*i) ∣ 2^i*n+1) : Hit n (n/2^40+1) :=
  H_linear d (by omega)

theorem H_save {n i : ℕ} (d : 3^(202+2*i) ∣ 2^(i+1)*n+1) : Hit n (n/2^40+1) := by
  apply H_linear (i:=i+1) (k:=1+2*i) _ (by omega)
  rwa [← Nat.add_assoc]

theorem joint {n i : ℕ} (dy : 2^50 ∣ n+1) (d : 3^(201+2*i) ∣ 2^i*n+1) :
    Hit n (n/2^40+1) ∧ Hit (C n) (threshold n) :=
  ⟨H d,PairedDirect.binary_J dy⟩

private theorem power {h j b : ℕ} (e : h+1=2*3^j*b) :
    3^(j+1) ∣ 2*(2^h-1)+1 := by
  obtain ⟨z,hz,_⟩ := PairedPowerUnit.power_unit (by omega : 1≤j+1) b
  rw [Nat.add_sub_cancel,←e,pow_succ] at hz
  have p := Nat.two_pow_pos h
  exact ⟨z,by omega⟩

/-- No lower bound on h is required in addition to divisibility. -/
theorem mersenne {h : ℕ} (d : 2*3^201 ∣ h+1) :
    Hit (2^h-1) ((2^h-1)/2^40+1) ∧ Hit (C (2^h-1)) (threshold (2^h-1)) := by
  have size := Nat.le_of_dvd (Nat.succ_pos _) d
  obtain ⟨b,e⟩ := d
  refine ⟨H_save (i:=0) (power e),PairedDirect.binary_J ?_⟩
  rw [Nat.sub_add_cancel (Nat.two_pow_pos h)]
  exact pow_dvd_pow _ (by omega)

theorem remote {h b : ℕ} (e : h+1=2*3^202*b) :
    Hit (2^h-1) ((2^h-1)/2^40+1) ∧ Hit (C (2^h-1)) (threshold (2^h-1)) := by
  apply mersenne
  rw [e]
  exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by decide))) _

#print axioms path
#print axioms H_linear
#print axioms H
#print axioms H_save
#print axioms joint
#print axioms mersenne
#print axioms remote
end CollatzConjecture.PairedJointRemote

/-!
# Joint H and J on subprogressions of arbitrary exponent progressions

At n = a·2^(v+1)−1, start from T n = 3a·2^v−1. First choose the
dilation i to match the trits forced by a and the allowed exponent
step. Keep i fixed and refine the exponent progression to any depth.
-/
namespace CollatzConjecture.PairedMersenneProgressions
open PairedOrbitCover PairedGapTransfer PairedPowerUnit Function
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000
local notation "T" => shortcutStep

/-- A priced transfer from a related start, reserving r bits of room. -/
theorem via {n x i r : ℕ} (m : Same n x) (size : x ≤ 2^r*n)
    (d : 3^(201+2*(i+r)) ∣ 2^i*x+1) : Hit n (n/2^40+1) := by
  obtain ⟨u,h⟩ := d
  let k := 2*(i+r)
  have off : 3^k*(3^201*u)=2^i*x+1 := by
    rw [← Nat.mul_assoc,←pow_add,Nat.add_comm k]
    exact h.symm
  have small : 2^(i+r+k) ≤ (3:ℕ)^k := by
    rw [show i+r+k=3*(i+r) by unfold k; omega,show k=2*(i+r) by rfl,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let y := 2^k*(3^201*u)-1
  have lo : y ≤ n := by
    have l := Nat.mul_le_mul_right (3^201*u) small
    rw [pow_add 2 (i+r),Nat.mul_assoc,off] at l
    have g := Nat.mul_le_mul_left (2^i) size
    rw [← Nat.mul_assoc,←pow_add] at g
    have b : 2^k*(3^201*u) ≤ n+1 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (i+r))
      rw [Nat.mul_add,Nat.mul_one]
      have := Nat.two_pow_pos (i+r)
      omega
    unfold y
    omega
  have eq : T^[i+k] y=x := by
    unfold y
    rw [iterate_add_apply,shortcutIterate_two_pow_mul_sub_one,off,Nat.add_sub_cancel,
      shortcutIterate_two_pow_mul]
  have link : ShortcutMeets n y :=
    ShortcutMeets.trans m ⟨0,i+k,eq.symm⟩
  have p : 0<u := Nat.pos_of_mul_pos_left (show 0<3^(201+2*(i+r))*u by rw [←h];omega)
  have tri : 3^201 ∣ y+1 := by
    unfold y
    rw [Nat.sub_add_cancel (show 0<2^k*(3^201*u) by positivity)]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rcases PairedDirect.H tri with h|⟨p,a,b,c⟩
  · exact .inl (link.trans h)
  exact .inr ⟨p,a,b.trans_le (Nat.add_le_add_right (Nat.div_le_div_right lo) _),link.trans c⟩

private theorem factor3 (d : ℕ) (p : 0<d) : ∃ a v, d=3^a*v ∧ v%3≠0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases o : d%3=0
    · obtain ⟨a,v,e,f⟩ := ih (d/3) (by omega) (by omega)
      exact ⟨a+1,v,by rw [pow_succ',Nat.mul_assoc,←e];omega,f⟩
    exact ⟨0,d,by simp,o⟩

private theorem unit_mul {a b : ℕ} (x : a%3≠0) (y : b%3≠0) : (a*b)%3≠0 := by
  rw [Nat.mul_mod]
  rcases (show a%3=1 ∨ a%3=2 by omega) with u|u <;>
    rcases (show b%3=1 ∨ b%3=2 by omega) with v|v <;> rw [u,v] <;> decide

private theorem unit_two (i : ℕ) : (2^i)%3≠0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; exact unit_mul ih (by decide)

/-- Choose b so the next quotient is divisible by three. -/
private theorem digit (u : ℕ) {v : ℕ} (p : v%3≠0) : ∃ b, 3 ∣ u+v*b := by
  by_cases a : u%3=0
  · exact ⟨0,by omega⟩
  by_cases c : (u+v)%3=0
  · exact ⟨1,by omega⟩
  exact ⟨2,by by_cases h : v%3=1 <;> omega⟩

private theorem initial {x : ℕ} (p : x%3≠0) (a : ℕ) :
    ∃ i, 3^(a+1) ∣ 2^i*x+1 := by
  induction a with
  | zero =>
    by_cases q : x%3=2
    · exact ⟨0,by simp only [pow_zero,one_mul];omega⟩
    exact ⟨1,by simp only [pow_one];omega⟩
  | succ a ih =>
    obtain ⟨i,u,e⟩ := ih
    obtain ⟨b,t⟩ := digit u (unit_mul (unit_two i) p)
    obtain ⟨z,hz,res⟩ := power_unit (by omega : 1≤a+1) b
    rw [Nat.add_sub_cancel] at hz
    have d : 3 ∣ u+2^i*x*z := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,res,
        ←Nat.mul_mod,←Nat.add_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp t
    refine ⟨i+2*3^a*b,?_⟩
    have g : 2^(i+2*3^a*b)*x+1=3^(a+1)*(u+2^i*x*z) := by
      rw [pow_add,hz,Nat.mul_add (3^(a+1)),←e]
      ring
    rw [g,pow_succ _ (a+1)]
    exact Nat.mul_dvd_mul_left _ d

def charge (a v i : ℕ) := 2^i*(3*a*2^v-1)+1

private theorem shift {a v i w r j u : ℕ} (p : 0<a) (f : a=3^w*r)
    (e : charge a v i=3^(j+w+2)*u) (b : ℕ) :
    ∃ z, charge a (v+2*3^j*b) i=3^(j+w+2)*(u+2^(i+v)*r*z) ∧ z%3=b%3 := by
  obtain ⟨z,hz,res⟩ := power_unit (by omega : 1≤j+1) b
  rw [Nat.add_sub_cancel] at hz
  have big : 3*a*2^(v+2*3^j*b)-1 = 3*a*2^v-1 + 3^(j+w+2)*(2^v*r*z) := by
    have g : 3*a*2^(v+2*3^j*b) = 3*a*2^v + 3^(j+w+2)*(2^v*r*z) := by
      rw [pow_add 2 v,hz,pow_add 3 (j+w),pow_add 3 j w,pow_succ 3 j,f]
      ring
    have t : 0<3*a*2^v := by positivity
    omega
  refine ⟨z,?_,res⟩
  unfold charge at *
  rw [big,Nat.mul_add (3^(j+w+2)),←e,pow_add 2 i]
  ring

/-- The exponent step retains the entire originally prescribed factor d. -/
theorem deep {a d : ℕ} (p : 0<a) (pos : 0<d) (v : ℕ) :
    ∃ i, ∀ m, ∃ l, ∀ n : ℕ,
      3^m ∣ charge a (v+2*d*(l+3^m*n)) i := by
  obtain ⟨w,r,f,ur⟩ := factor3 a p
  obtain ⟨j,b,g,ub⟩ := factor3 d pos
  have tri : (3*a*2^v-1)%3≠0 := by
    rw [Nat.mul_assoc]
    have t : 0<a*2^v := by positivity
    omega
  obtain ⟨i,h⟩ := initial tri (j+w+1)
  have lift (m : ℕ) :
      ∃ l, 3^(j+m+w+2) ∣ charge a (v+2*d*l) i := by
    induction m with
    | zero => exact ⟨0,by simpa only [Nat.mul_zero,Nat.add_zero,charge] using h⟩
    | succ m ih =>
      obtain ⟨l,u,e⟩ := ih
      let W := 2^(i+(v+2*d*l))*r
      obtain ⟨t,ok⟩ := digit u (unit_mul (unit_mul (unit_two (i+(v+2*d*l))) ur) ub)
      obtain ⟨z,eq,res⟩ := shift p f e (b*t)
      have good : 3 ∣ u+W*z := by
        rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,res,
          ←Nat.mul_mod,←Nat.add_mod,←Nat.mul_assoc]
        exact Nat.dvd_iff_mod_eq_zero.mp ok
      have key : v+2*d*(l+3^m*t)=v+2*d*l+2*3^(j+m)*(b*t) := by
        rw [g,pow_add]
        ring
      refine ⟨l+3^m*t,?_⟩
      rw [key,eq,show j+(m+1)+w+2=j+m+w+2+1 by omega,pow_succ _ (j+m+w+2)]
      exact Nat.mul_dvd_mul_left _ good
  refine ⟨i,fun m => ?_⟩
  obtain ⟨l,u,e⟩ := lift m
  refine ⟨l,fun n => ?_⟩
  obtain ⟨z,eq,_⟩ := shift p f e (b*n)
  have key : v+2*d*(l+3^m*n)=v+2*d*l+2*3^(j+m)*(b*n) := by
    rw [g,pow_add]
    ring
  rw [key,eq]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

def Joint (x : ℕ) := Hit x (x/2^40+1) ∧ Hit (C x) (threshold x)

theorem on_tower {a v i : ℕ} (p : 0<a) (b : 50≤v+1)
    (d : 3^(201+2*(i+1)) ∣ charge a v i) : Joint (a*2^(v+1)-1) := by
  have l : 0<a*2^v := by positivity
  have g : a*2^(v+1) = 2*(a*2^v) := by rw [pow_succ];ring
  refine ⟨via (x:=3*a*2^v-1) (i:=i) (r:=1) ?_ ?_ d,PairedDirect.binary_J ?_⟩
  · refine ⟨1,0,?_⟩
    rw [iterate_one,iterate_zero_apply,g,shortcutStep_of_mod_two_eq_one (by omega),
      Nat.mul_assoc]
    omega
  · rw [g,pow_one,Nat.mul_assoc 3]
    omega
  rw [Nat.sub_add_cancel (show 0<a*2^(v+1) by positivity)]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ b) _

/-- Every progression of exponents contains a full joint progression,
with no restriction on the fixed positive coefficient a. -/
theorem progression {a d : ℕ} (p : 0<a) (h : ℕ) (pos : 0<d) :
    ∃ l D : ℕ, 0<D ∧ ∀ n : ℕ, Joint (a*2^(h+d*(l+D*n))-1) := by
  let v := h+50*d-1
  obtain ⟨i,g⟩ := deep p pos v
  let m := 201+2*(i+1)
  obtain ⟨l,r⟩ := g m
  refine ⟨50+2*l,2*3^m,by positivity,fun n => ?_⟩
  have key : h+d*(50+2*l+2*3^m*n)=v+2*d*(l+3^m*n)+1 := by
    have a : h+50*d=v+1 := by unfold v;omega
    calc
      _ = (h+50*d)+2*d*(l+3^m*n) := by ring
      _ = _ := by rw [a];omega
  rw [key]
  exact on_tower (i:=i) p (by unfold v;omega) (r n)

theorem mersenne (h : ℕ) {d : ℕ} (pos : 0<d) :
    ∃ l D : ℕ, 0<D ∧ ∀ n : ℕ, Joint (2^(h+d*(l+D*n))-1) := by
  simpa only [one_mul] using progression (by decide : 0<1) h pos

/-- Simultaneous tests on finitely many a·2^(b+c·t)−1, with
t still running through a subprogression of h+d·ℕ. -/
theorem simultaneous (L : List (ℕ × ℕ × ℕ))
    (ok : ∀ p ∈ L, 0<p.1 ∧ 0<p.2.2) (h d : ℕ) (pos : 0<d) :
    ∃ l D : ℕ, 0<D ∧ ∀ n : ℕ, ∀ p ∈ L,
      Joint (p.1*2^(p.2.1+p.2.2*(h+d*(l+D*n)))-1) := by
  induction L generalizing h d with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons p L ih =>
    obtain ⟨a,c⟩ := ok p (by simp)
    obtain ⟨l,D,u,g⟩ := progression a (p.2.1+p.2.2*h) (Nat.mul_pos c pos)
    obtain ⟨k,E,w,r⟩ := ih (fun q i => ok q (List.mem_cons_of_mem _ i))
      (h+d*l) (d*D) (Nat.mul_pos pos u)
    refine ⟨l+D*k,D*E,Nat.mul_pos u w,fun n q mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl|m
    · convert g (k+E*n) using 1
      ring_nf
    convert r n q m using 1
    ring_nf

#print axioms via
#print axioms deep
#print axioms on_tower
#print axioms progression
#print axioms mersenne
#print axioms simultaneous
end CollatzConjecture.PairedMersenneProgressions
