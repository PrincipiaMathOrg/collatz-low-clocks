import Collatz.Community.Ledger.WalletIndependentClocks
namespace CollatzConjecture.WalletIndependentBands
open WalletClockPaddingCore (T)
open WalletIndependentClocks (early)
open private coeff exponent from Collatz.Community.Ledger.WalletIndependentClocks

theorem grow (k x : ℕ) : T^[k] x≤2^k*x :=by
  induction k generalizing x with
  | zero=>simp
  | succ k ih=>
    have h : T x≤2*x :=by unfold T shortcutStep;split_ifs <;> omega
    rw [Function.iterate_succ_apply,pow_succ,Nat.mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_left _ h)

private theorem cycleSmall {c : ℕ} (ok : c=1 ∨ c=2) (i : ℕ) : T^[i] c≤2 :=by
  induction i generalizing c with
  | zero=>rcases ok with rfl|rfl <;> decide
  | succ i ih=>
    rw [Function.iterate_succ_apply]
    apply ih
    rcases ok with rfl|rfl <;> decide

theorem bound_all {b C : ℕ} (hc : T^[200] b=1 ∨ T^[200] b=2)
    (h0 : 2^200*b≤C) (h2 : 2≤C) (i : ℕ) : T^[i] b≤C :=by
  by_cases h : i≤200
  · exact (grow i b).trans ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)).trans h0)
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_le h)
    rw [Nat.add_comm,Function.iterate_add_apply]
    exact (cycleSmall hc s).trans h2

private theorem residue (c m e w : ℕ) (le : m≤e) (small : c<2^m) :
    (c+2^e*w)%2^m=c :=by
  rw [show 2^e=2^m*2^(e-m) by rw [←pow_add];congr 1;omega,Nat.mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem early_clock {a b f g n i j C : ℕ} (oa : Odd f) (ob : Odd g)
    (bound0 : T^[i] a<2^C) (bound1 : T^[j] b<2^C)
    (hi : i+C≤n) (hj : j+C≤n)
    (eq : T^[i] (a+f*2^n)=T^[j] (b+g*2^n)) : i=j :=by
  rw [early _ _ _ _ (by omega),early _ _ _ _ (by omega)] at eq
  have base:=congrArg (fun z=>z%2^C) eq
  rw [residue _ _ _ _ (by omega) bound0,residue _ _ _ _ (by omega) bound1] at base
  rw [base] at eq
  have ex:=exponent ((coeff ..).mul oa) ((coeff ..).mul ob) (Nat.add_left_cancel eq)
  omega

def edge (M P C m : ℕ) :=2^(2*M+P)*(C+2^(2*M)*3^m)
theorem tail {b f C m c k M P j : ℕ} (bc : ∀ i,T^[i] b≤C)
    (cc : c=1 ∨ c=2) (fixed : T^[200] b=c) (slope : shortcutSlope 200 b*f=3^m)
    (mk : M≤k) (lo : 200+2*(k-M)≤j) (up : j≤200+2*k+P) :
    T^[j] (b+f*2^(200+2*k))≤edge M P C m*3^k :=by
  let n:=200+2*k
  let u:=200+2*(k-M)
  have un : u≤n :=by dsimp [u,n];omega
  have diff : n-u=2*M :=by dsimp [u,n];omega
  have centre : T^[u] b=c :=by
    dsimp [u];rw [Nat.add_comm,Function.iterate_add_apply,fixed,WalletClockPaddingCore.cycle c cc]
  have cf : shortcutSlope u b*f=3^(m+(k-M)) :=by
    have x:=WalletClockPaddingCore.anchor b f c m cc fixed slope (k-M)
    change T^[u] (b+f*2^u)=_ at x
    rw [early _ _ _ _ le_rfl,centre] at x
    simpa using x
  have start : T^[u] (b+f*2^n)≤(C+2^(2*M)*3^m)*3^k :=by
    rw [early _ _ _ _ un,diff,cf,pow_add]
    have ub : T^[u] b≤C*3^k :=(bc u).trans (Nat.le_mul_of_pos_right C (by positivity))
    have powers : 3^(k-M)≤3^k :=Nat.pow_le_pow_right (by decide) (by omega)
    calc _ ≤ C*3^k+2^(2*M)*(3^m*3^k) :=Nat.add_le_add ub (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ powers))
         _ = _ :=by ring
  obtain ⟨s,rs⟩:=Nat.exists_eq_add_of_le lo
  have sl : s≤2*M+P :=by dsimp [u] at *;omega
  change T^[j] (b+f*2^n)≤_
  rw [show j=s+u by dsimp [u];omega,Function.iterate_add_apply]
  exact (grow s _).trans (by
    unfold edge;rw [Nat.mul_assoc];exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) sl) start)

private theorem bernoulli (k : ℕ) : (k+3)*3^k≤3*4^k :=by
  induction k with
  | zero=>decide
  | succ k ih=>
    rw [pow_succ,pow_succ]
    calc (k+1+3)*(3^k*3) ≤ 4*((k+3)*3^k) :=by
           have le : (k+1+3)*3≤4*(k+3) :=by omega
           simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_right (3^k) le
         _ ≤ 4*(3*4^k) :=Nat.mul_le_mul_left 4 ih
         _ = _ :=by ring

theorem head {b f n k i I K : ℕ} (fp : 0<f) (shape : n=200+2*k)
    (ik : i≤I) (ikn : I≤n) (big : 3*(K*2^I)≤k) :
    K*3^k<T^[i] (b+f*2^n) :=by
  have gt : 3*((K*2^I)*3^k)<(k+3)*3^k :=by
    rw [←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have lt : K*2^I*3^k<4^k :=Nat.lt_of_mul_lt_mul_left (gt.trans_le (bernoulli k))
  have power : 4^k≤2^n :=by
    rw [shape,show (4:ℕ)=2^2 by decide,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cut : 2^I*(K*3^k)<2^I*2^(n-I) :=by
    rw [←pow_add,show I+(n-I)=n by omega]
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using lt.trans_le power
  have core : K*3^k<2^(n-I) :=Nat.lt_of_mul_lt_mul_left cut
  rw [early _ _ _ _ (by omega)]
  have op : 0<shortcutSlope i b*f :=by rw [shortcutSlope_eq_three_pow];positivity
  exact core.trans_le ((Nat.pow_le_pow_right (by decide) (by omega : n-I≤n-i)).trans
    ((Nat.le_mul_of_pos_right _ op).trans (Nat.le_add_left _ _)))

#print axioms early_clock
#print axioms tail
#print axioms head
end CollatzConjecture.WalletIndependentBands
