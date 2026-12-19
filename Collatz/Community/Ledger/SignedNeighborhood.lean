import Collatz.Community.Ledger.SignedPower

/-!
# An induction rule for a one-sided comparison of powers of three

The rank here is the odd parameter t. An earlier comparison may only be
used in the same direction. Two explicit families of earlier parameters
give opposite shifts of one binary place, at a common price bound.
-/
namespace CollatzConjecture.SignedPower
set_option maxRecDepth 45000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 8192

variable {P : ℕ → Prop} {r p q h j k t z m d : ℕ}

def Prior (P : ℕ → Prop) (t : ℕ) :=
  ∀ u, u%2=1 → u< t → P (3^15*u) → P (3^14*u)

def Bit (P : ℕ → Prop) (j z : ℕ) := P (1+2^j*z)

def Center (p r h q : ℕ) :=
  Contact ⟨3^p*r,3^p*2^h⟩ ⟨1,3^q⟩ h 0

theorem at_center (i : Inv P) (c : Center p r h q) (b : h≤ k) (z : ℕ) :
    P (3^p*(r+2^k*z)) ↔ Bit P (2*q+(k-h)) z := by
  have w : P (3^p*r+3^p*2^h*(2^(k-h)*z)) ↔ P (1+3^q*(2^(k-h)*z)) :=
    contact i c (2^(k-h)*z)
  rw [Nat.mul_assoc (3^p) (2^h),←Nat.mul_assoc (2^h),←pow_add,
      Nat.add_sub_of_le b,←Nat.mul_add] at w
  refine w.trans ?_
  unfold Bit
  rw [pow_add,Nat.mul_assoc]
  exact (pairs i q _).symm

theorem bit_shift (i : Inv P) (j m d z : ℕ) :
    Bit P j (3^m*(2^d*z)) ↔ Bit P (j+2*m+d) z := by
  unfold Bit
  rw [Nat.mul_left_comm (2^j) (3^m),pow_add 2 (j+2*m) d,pow_add 2 j (2*m),
      Nat.mul_assoc,Nat.mul_assoc,Nat.mul_left_comm (2^j) (2^(2*m))]
  exact (pairs i m _).symm

theorem north (i : Inv P) (e : Prior P t) (u : ℕ) (b : 6353+2^92*u< t) :
    Bit P 99 u → Bit P 100 u := by
  have a : Center 15 6353 89 48 := by unfold Center; decide +kernel
  have c : Center 14 6353 92 50 := by unfold Center; decide +kernel
  have w : (6353+2^92*u)%2=1 := by
    rw [Nat.add_mod,Nat.mul_mod,show (2:ℕ)^92%2=0 by decide,zero_mul]
    rfl
  exact fun f => (at_center (k:=92) i c le_rfl u).mp
    (e _ w b ((at_center (k:=92) i a (by decide) u).mpr f))

theorem south (i : Inv P) (e : Prior P t) (u : ℕ) (b : 5721+2^106*u< t) :
    Bit P 118 u → Bit P 117 u := by
  have a : Center 15 5721 106 59 := by unfold Center; decide +kernel
  have c : Center 14 5721 103 57 := by unfold Center; decide +kernel
  have w : (5721+2^106*u)%2=1 := by
    rw [Nat.add_mod,Nat.mul_mod,show (2:ℕ)^106%2=0 by decide,zero_mul]
    rfl
  exact fun f => (at_center (k:=106) i c (by decide) u).mp
    (e _ w b ((at_center (k:=106) i a le_rfl u).mpr f))

theorem buy_pair (i : Inv P) (e : Prior P t) (a : 0< z) (b : 2^108*(3^m*z)≤ t)
    (l : d≤1) (eq : j=117+2*m+d) : Bit P j z ↔ Bit P (j+1) z := by
  have c : 2^d*z≤2*z := by
    rcases (show d=0 ∨ d=1 by omega) with rfl|rfl
    · simp;omega
    · simp
  have f : 3^m*(2^d*z) ≤ 2*(3^m*z) := by
    rw [Nat.mul_left_comm 2 (3^m)]
    exact Nat.mul_le_mul_left _ c
  have pos : 0<3^m*z := by positivity
  have g : 6353+2^92*(3^(m+9)*(2^d*z))< t := by
    rw [pow_add 3 m 9,Nat.mul_assoc,Nat.mul_left_comm (3^m) (3^9)]
    norm_num at b ⊢
    omega
  have y : 5721+2^106*(3^m*(2^d*z))< t := by
    norm_num at b ⊢
    omega
  constructor
  · rw [show j=99+2*(m+9)+d by omega,show 99+2*(m+9)+d+1=100+2*(m+9)+d by omega,
      ←bit_shift i,←bit_shift i]
    exact north i e _ g
  rw [eq,show 117+2*m+d+1=118+2*m+d by omega,←bit_shift i,←bit_shift i]
  exact south i e _ y

theorem cost (v : 540+8*m≤5*h) : 2^108*3^m ≤ 2^h := by
  have u : ((2:ℕ)^108*3^m)^5 ≤ (2^h)^5 := by
    calc
      _ = 2^540*(3^5)^m := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm m 5]
      _ ≤ 2^540*(2^8)^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) m)
      _ = 2^(540+8*m) := by rw [←pow_mul,pow_add]
      _ ≤ 2^(5*h) := Nat.pow_le_pow_right (by decide) v
      _ = (2^h)^5 := by rw [←pow_mul,Nat.mul_comm h 5]
  by_contra! q
  exact (not_lt_of_ge u) (Nat.pow_lt_pow_left q (by decide))

theorem span (i : Inv P) (e : Prior P t) (a : 2^h*z≤ t) (l : 117≤ j)
    (b : 4*j+68≤5*h) : Bit P 117 z ↔ Bit P j z := by
  by_cases zero : z=0
  · simp [Bit,zero]
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j x ih =>
    refine (ih (by omega)).trans ?_
    let m := (j-117)/2
    let d := (j-117)%2
    have q : 540+8*m≤5*h := by dsimp [m];omega
    have r : 2^108*(3^m*z)≤ t := by
      rw [←Nat.mul_assoc]
      exact (Nat.mul_le_mul_right z (cost q)).trans a
    exact buy_pair i e (d:=d) (by omega) r (by dsimp [d];omega) (by dsimp [d,m];omega)

def Fits (p r h : ℕ) :=
  ∃ j q, Center p r j q ∧ j≤ h ∧ 117+j≤ h+2*q ∧ 68+8*q≤ h+4*j

theorem at_base (i : Inv P) (e : Prior P (r+2^h*z)) (a : Fits p r h) :
    P (3^p*(r+2^h*z)) ↔ Bit P 117 z := by
  obtain ⟨j,q,c,u,l,b⟩:=a
  exact (at_center i c u z).trans (span i e (h:=h) (by omega) (by omega) (by omega)).symm

def Neighborhood (t : ℕ) :=
  ∃ r h z, t=r+2^h*z ∧ Fits 14 r h ∧ Fits 15 r h

theorem local_pair (i : Inv P) (e : Prior P t) (u : Neighborhood t) :
    P (3^15*t) ↔ P (3^14*t) := by
  obtain ⟨r,h,z,rfl,l,a⟩:=u
  exact (at_base i e a).trans (at_base i e l).symm

theorem arbitrary_center {r j k q m : ℕ} (a : Center 14 r j q) (b : Center 15 r k m)
    (h : ℕ) (l : 117+j+8*q≤ h) (y : 117+k+8*m≤ h) (z : ℕ) :
    Neighborhood (r+2^h*z) :=
  ⟨r,h,z,rfl,⟨j,q,a,by omega,by omega,by omega⟩,⟨k,m,b,by omega,by omega,by omega⟩⟩

theorem first_class (z : ℕ) : Neighborhood (1+2^208*z) := by
  have a : Center 14 1 97 61 := by unfold Center;decide +kernel
  have b : Center 15 1 135 85 := by unfold Center;decide +kernel
  exact ⟨1,208,z,rfl,⟨97,61,a,by decide,by decide,by decide⟩,
    ⟨135,85,b,by decide,by decide,by decide⟩⟩

def Outside (P : ℕ → Prop) :=
  ∀ t, t%2=1 → ¬Neighborhood t → Prior P t → P (3^15*t) → P (3^14*t)

theorem restore_trip (i : Inv P) (g : Outside P) : Trip P := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro o
    have e : Prior P t := fun u m b => ih u b m
    by_cases f : Neighborhood t
    · exact (local_pair i e f).mp
    exact g t o f e

theorem outside_iff (i : Inv P) : Trip P ↔ Outside P :=
  ⟨fun h t o _ _ => h t o,restore_trip i⟩

theorem outside_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Outside Reach :=
  open_steps_iff.trans (outside_iff invariant)

theorem clock_of_iter {x n : ℕ} (v : collatzStep^[n] x=1) (p : ℕ) :
    ∃ j q, Contact ⟨x,3^p*2^j⟩ ⟨1,3^q⟩ j 0 := by
  induction n using Nat.strong_induction_on generalizing x p with
  | _ n ih =>
    cases n with
    | zero =>
      change x=1 at v
      subst x
      refine ⟨0,p,?_⟩
      simp [Contact,run]
    | succ n =>
      rw [Function.iterate_succ_apply] at v
      by_cases a : x%2=0
      · have u : collatzStep x = x/2 := by simp [collatzStep,Nat.even_iff,a]
        rw [u] at v
        obtain ⟨j,q,z⟩:=ih n (by omega) v p
        refine ⟨j+1,q,?_⟩
        rw [pow_succ,←Nat.mul_assoc]
        simpa [Contact,run,step,a] using z
      have u : collatzStep x=3*x+1 := by simp [collatzStep,Nat.even_iff,a]
      rw [u] at v
      cases n with
      | zero =>
        change 3*x+1=1 at v
        omega
      | succ n =>
        have g : collatzStep (3*x+1)=(3*x+1)/2 := by
          have z : (3*x+1)%2=0 := by omega
          simp [collatzStep,Nat.even_iff,z]
        rw [Function.iterate_succ_apply,g] at v
        obtain ⟨j,q,z⟩:=ih n (by omega) v (p+1)
        refine ⟨j+1,q,?_⟩
        rw [pow_succ,←Nat.mul_assoc]
        rw [pow_succ',Nat.mul_assoc] at z
        simpa [Contact,run,step,a] using z

theorem every_center (l : Reach (3^14*r)) (a : Reach (3^15*r)) :
    ∃ k, ∀ h, k≤ h → ∀ z, Neighborhood (r+2^h*z) := by
  obtain ⟨n,f⟩:=l
  obtain ⟨s,u⟩:=a
  obtain ⟨j,q,b⟩:=clock_of_iter f 14
  obtain ⟨k,m,c⟩:=clock_of_iter u 15
  exact ⟨max (117+j+8*q) (117+k+8*m),fun h e z =>
    arbitrary_center (r:=r) b c h (by omega) (by omega) z⟩

def PriorUp (P : ℕ → Prop) (t : ℕ) :=
  ∀ u, u%2=1 → u< t → P (3^14*u) → P (3^15*u)

theorem local_up (i : Inv P) (e : PriorUp P t) (u : Neighborhood t) :
    P (3^15*t) ↔ P (3^14*t) := by
  have h : Prior (fun x => ¬P x) t:=fun w a b v l => v (e w a b l)
  have q:=local_pair (inv_neg i) h u
  exact ⟨fun a => Classical.byContradiction fun b => q.mpr b a,
    fun a => Classical.byContradiction fun b => q.mp b a⟩

def OutsideUp (P : ℕ → Prop) :=
  ∀ t, t%2=1 → ¬Neighborhood t → PriorUp P t → P (3^14*t) → P (3^15*t)

theorem outside_up_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ OutsideUp Reach := by
  rw [reverse_iff]
  refine ⟨fun h t o _ _ => h t o,?_⟩
  intro h t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro o
    have e : PriorUp Reach t := fun u m b => ih u b m
    by_cases f : Neighborhood t
    · exact (local_up invariant e f).mpr
    exact h t o f e


#print axioms at_center
#print axioms bit_shift
#print axioms north
#print axioms south
#print axioms buy_pair
#print axioms cost
#print axioms span
#print axioms at_base
#print axioms local_pair
#print axioms arbitrary_center
#print axioms first_class
#print axioms restore_trip
#print axioms outside_iff
#print axioms outside_steps
#print axioms clock_of_iter
#print axioms every_center
#print axioms local_up
#print axioms outside_up_steps
end CollatzConjecture.SignedPower
