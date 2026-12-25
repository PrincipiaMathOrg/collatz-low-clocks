import Collatz.Community.Ledger.HeavyLockSeedGeometry
namespace CollatzConjecture.HeavyLockSeedWindow
open Function HeavyLockSignedTrace HeavyLockNegativeCompression HeavyLockSeedGeometry
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 15000

private theorem fix (k : ℕ) : ctrl^[k] (-729)= -729 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',ih];decide
private theorem pow3 (k : ℕ) : prod (-729) k=(3:ℤ)^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [prod,show ctrl (-729) = -729 by decide,ih,show gain (-729)=3 by decide,pow_succ]

private theorem odd_prod (c : ℤ) (i : ℕ) : Odd (prod c i) := by
  induction i generalizing c with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    rw [prod];apply Odd.mul (ih _)
    unfold gain;split <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩

private theorem no_up {a b : ℕ} {p q : ℤ} (ord : a<b) (odd : Odd p) :
    (2:ℤ)^a*p ≠ 2^b*q := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ord)
  intro eq
  have t : (2:ℤ)^a*p=2^a*(2*(2^s*q)) := by rw [eq,pow_add,pow_succ];ring
  have same := mul_left_cancel₀ (by positivity : (2:ℤ)^a≠0) t
  obtain ⟨w,hw⟩:=odd
  omega

private theorem tail {n G i : ℕ} {a : ℤ} (start : (n:ℤ)+1=2^G*a) (hi : i≤G) :
    ((shortcutStep^[i] n:ℕ):ℤ)+1=(2:ℤ)^(G-i)*3^i*a := by
  have pow : (2:ℤ)^G=2^i*2^(G-i) := by rw [←pow_add,Nat.add_sub_of_le hi]
  have src : 729*(n:ℤ)= -729+2^i*(729*2^(G-i)*a) := by rw [pow] at start;linear_combination (729:ℤ)*start
  have tr:=trace src
  rw [fix,pow3] at tr
  have eq : (729:ℤ)*(((shortcutStep^[i] n:ℕ):ℤ)+1)=729*(2^(G-i)*3^i*a) := by linear_combination tr
  omega

private theorem aligned {l r G : ℕ} {a b u : ℤ} (u0 : u≠0) (oa : Odd a) (ob : Odd b) (apart : a≠b)
    (rl : (l:ℤ)+1=2^G*(a*u)) (rr : (r:ℤ)+1=2^G*(b*u))
    {i j : ℕ} (hi : i≤G) (hj : j≤G) : shortcutStep^[i] l≠shortcutStep^[j] r := by
  intro same
  have A:=tail rl hi
  have B:=tail rr hj
  rw [same] at A
  have total : (2^(G-i)*(3^i*a))*u=(2^(G-j)*(3^j*b))*u := by linear_combination B-A
  have eq:=mul_right_cancel₀ u0 total
  have three : Odd (3:ℤ) := ⟨1,rfl⟩
  have expo : G-i=G-j := by
    rcases lt_trichotomy (G-i) (G-j) with less|equal|more
    · exact (no_up less ((three.pow).mul oa) eq).elim
    · exact equal
    · exact (no_up more ((three.pow).mul ob) eq.symm).elim
  have clocks : i=j := by omega
  subst j
  have same3 := mul_left_cancel₀ (by positivity : (2:ℤ)^(G-i)≠0) eq
  exact apart (mul_left_cancel₀ (by positivity : (3:ℤ)^i≠0) same3)

def first (x : Seed) : ℤ := -729*(x.shift:ℤ)
def second (x : Seed) : ℤ := -729*((9*x.shift+1:ℕ):ℤ)
def Unequal (x : Seed) : Prop := prod (first x) (J x) ≠ 9*prod (second x) (J x)
instance (x : Seed) : Decidable (Unequal x) := by unfold Unequal;infer_instance

private theorem landed {c : ℤ} {j L : ℕ} (s : j≤L) (land : ctrl^[j] c= -729) : ctrl^[L] c= -729 := by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le s
  rw [Nat.add_comm,iterate_add_apply,land,fix]

theorem misses {s : Seed} (v : Valid s) (apart : Unequal s) {b G u i j : ℕ}
    (positive : 0<b) (up : 0<u) (base : b+s.shift=2^(J s+G)*u)
    (hi : i≤G) (hj : j≤G) :
    shortcutStep^[i] b≠shortcutStep^[j] (9*b-1) := by
  let L:=J s
  have left_land : ctrl^[L] (first s)= -729 := landed (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) v.2.2.2.1
  have right_land : ctrl^[L] (second s)= -729 := landed (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) v.2.2.2.2
  have X : (b:ℤ)+s.shift=2^(L+G)*(u:ℤ) := by exact_mod_cast base
  have aux : 9*b-1+(9*s.shift+1)=9*(b+s.shift) := by omega
  have Xr : ((9*b-1:ℕ):ℤ)+((9*s.shift+1:ℕ):ℤ)=9*((b:ℤ)+(s.shift:ℤ)) := by exact_mod_cast aux
  have lb : 729*(b:ℤ)=first s+2^L*(729*2^G*u) := by dsimp [first];rw [pow_add] at X;linear_combination (729:ℤ)*X
  have rb : 729*((9*b-1:ℕ):ℤ)=second s+2^L*(729*2^G*(9*u)) := by dsimp [second];push_cast at Xr;rw [pow_add] at X;linear_combination (729:ℤ)*Xr+6561*X
  have l:=trace lb
  have r:=trace rb
  rw [left_land] at l
  rw [right_land] at r
  have A : ((shortcutStep^[L] b:ℕ):ℤ)+1=2^G*(prod (first s) L*u) := by
    have h : (729:ℤ)*(((shortcutStep^[L] b:ℕ):ℤ)+1)=729*(2^G*(prod (first s) L*u)) := by linear_combination l
    omega
  have B : ((shortcutStep^[L] (9*b-1):ℕ):ℤ)+1=2^G*((9*prod (second s) L)*u) := by
    have h : (729:ℤ)*(((shortcutStep^[L] (9*b-1):ℕ):ℤ)+1)=729*(2^G*((9*prod (second s) L)*u)) := by linear_combination r
    omega
  have nine : Odd (9:ℤ) := ⟨4,rfl⟩
  apply fun hit => aligned (by exact_mod_cast (Nat.ne_of_gt up)) (odd_prod ..) (nine.mul (odd_prod ..)) apart A B hi hj ?_
  rw [←iterate_add_apply,←iterate_add_apply,show i+L=L+i by omega,show j+L=L+j by omega,iterate_add_apply,iterate_add_apply,hit]

#print axioms misses
end CollatzConjecture.HeavyLockSeedWindow
