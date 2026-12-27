import Collatz.Community.Ledger.AffineMergeChecker

namespace CollatzConjecture.WalletTernaryEscape
local notation "T" => shortcutStep
open Function
set_option maxHeartbeats 1000000

private theorem double (x : ℕ) : T (2*x)=x := by
  simp [shortcutStep, show Even (2*x) from ⟨x,by omega⟩]

private theorem doubles (j x : ℕ) : T^[j] (2^j*x)=x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2^(j+1)*x=2*(2^j*x) by ring, iterate_succ_apply,double,ih]

private theorem arc {j n y : ℕ} (hj : 0<j) (eq : 3*n+1=2^j*y) :
    T^[j] n=y := by
  obtain ⟨h,rfl⟩ : ∃ h,j=h+1 := ⟨j-1,by omega⟩
  rw [show 2^(h+1)*y=2*(2^h*y) by ring] at eq
  have odd : ¬Even n := by rw [Nat.even_iff]; omega
  rw [iterate_succ_apply,show T n=2^h*y by simp only [shortcutStep,if_neg odd];omega,doubles]

private theorem unitStep (a : ℕ) (ha : a%3≠0) :
    ∃ j x : ℕ,0<j ∧ j≤4 ∧ 0<x ∧ x%3≠0 ∧ 3*x+1=2^j*a :=by
  let k:=a/9
  have hk : a=9*k+a%9 :=by dsimp [k];omega
  have rem : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 :=by omega
  rcases rem with h|h|h|h|h|h
  · exact ⟨2,12*k+1,by decide,by decide,by omega,by omega,by norm_num;omega⟩
  · exact ⟨1,6*k+1,by decide,by decide,by omega,by omega,by norm_num;omega⟩
  · exact ⟨2,12*k+5,by decide,by decide,by omega,by omega,by norm_num;omega⟩
  · exact ⟨3,24*k+13,by decide,by decide,by omega,by omega,by norm_num;omega⟩
  · exact ⟨4,48*k+37,by decide,by decide,by omega,by omega,by norm_num;omega⟩
  · exact ⟨1,6*k+5,by decide,by decide,by omega,by omega,by norm_num;omega⟩

theorem strip (d a : ℕ) (ha : a%3≠0) :
    ∃ j x : ℕ,j≤4*d ∧ 0<x ∧ x%3≠0 ∧ 3^d*x≤2^j*a ∧
      ∀ s,T^[j] (x+2^j*s)=a+3^d*s :=by
  induction d generalizing a with
  | zero => exact ⟨0,a,by simp,by omega,ha,by simp,by simp⟩
  | succ d ih =>
    obtain ⟨k,y,kp,ks,yp,yu,eq⟩:=unitStep a ha
    obtain ⟨j,x,js,xp,xu,size,run⟩:=ih y yu
    refine ⟨k+j,x,by omega,xp,xu,?_,?_⟩
    · calc
        3^(d+1)*x=3*(3^d*x) := by ring
        _ ≤ 3*(2^j*y) := Nat.mul_le_mul_left _ size
        _ = 2^j*(3*y) := by ring
        _ ≤ 2^j*(2^k*a) := Nat.mul_le_mul_left _ (by omega)
        _ = 2^(k+j)*a := by rw [pow_add];ring
    · intro s
      rw [show 2^(k+j)*s=2^j*(2^k*s) by rw [pow_add];ring,iterate_add_apply,run]
      apply arc kp
      calc
        3*(y+3^d*(2^k*s))+1=(3*y+1)+2^k*(3^(d+1)*s) := by ring
        _ = 2^k*(a+3^(d+1)*s) :=by rw [eq];ring

private theorem digit (a m : ℕ) (hm : m%3≠0) :
    ∃ z : ℕ,z<3 ∧ 3∣a+m*z :=by
  have h : a%3=0 ∨ a%3=1 ∨ a%3=2 :=by omega
  have h' : m%3=1 ∨ m%3=2 :=by omega
  rcases h with h|h|h <;> rcases h' with g|g
  all_goals first | exact ⟨0,by decide,by omega⟩ | exact ⟨1,by decide,by omega⟩ | exact ⟨2,by decide,by omega⟩

private theorem cancelTrits (L m a : ℕ) (hm : m%3≠0) :
    ∃ r : ℕ,r<3^L ∧ 3^L∣a+m*r :=by
  induction L generalizing a with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ L ih =>
    obtain ⟨z,zs,b,eq⟩:=digit a m hm
    obtain ⟨r,rs,q,re⟩:=ih b
    refine ⟨z+3*r,by rw [pow_succ];omega,q,?_⟩
    calc
      a+m*(z+3*r) = (a+m*z)+3*(m*r) :=by ring
      _ = 3*(b+m*r) :=by rw [eq];ring
      _ = 3^(L+1)*(q) :=by rw [re];ring

private theorem oddRun (j x : ℕ) (xp : 0<x) : T^[j] (2^j*x-1)=3^j*x-1 :=by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    let y:=2^j*x
    have yp : 0<y := Nat.mul_pos (pow_pos (by decide) _) xp
    have odd : ¬Even (2*y-1) :=by rw [Nat.even_iff];omega
    have step : T (2*y-1)=3*y-1 :=by simp only [shortcutStep,if_neg odd];omega
    rw [show 2^(j+1)*x=2*y by dsimp [y];ring,iterate_succ_apply,step,
      show 3*y=2^j*(3*x) by dsimp [y];ring,ih _ (by omega)]
    ring_nf

private theorem ratio (d j : ℕ) (hj : j≤4*d) :
    2*2^(j+(5*d+2)) ≤ 3^(d+(5*d+2)) :=by
  calc
    2*2^(j+(5*d+2)) ≤ 2*2^(4*d+(5*d+2)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 8*512^d :=by rw [show 4*d+(5*d+2)=9*d+2 by omega,pow_add,pow_mul];norm_num;ring
    _ ≤ 9*729^d := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(d+(5*d+2)) :=by rw [show d+(5*d+2)=6*d+2 by omega,pow_add,pow_mul];norm_num;ring

/-- A complete subprogression modulo a power of three, with a uniform clock and a positive
ordinary preimage no larger than half its target on every member. -/
theorem subprogression (d a : ℕ) (ha : a%3≠0) :
    ∃ r j : ℕ,r<3^(5*d+2) ∧ j≤9*d+2 ∧ ∀ k : ℕ, ∃ n : ℕ,
      0<n ∧ 2*n≤a+3^d*(r+3^(5*d+2)*k) ∧
      T^[j] n=a+3^d*(r+3^(5*d+2)*k) :=by
  obtain ⟨j,x,js,xp,_,sz,word⟩:=strip d a ha
  let L:=5*d+2
  have tw : (2^j)%3≠0 :=by
    intro h
    have dv : 3∣2^j := Nat.dvd_of_mod_eq_zero h
    have bad : 3∣(2:ℕ) := Nat.prime_three.dvd_of_dvd_pow dv
    omega
  obtain ⟨r,rs,c,eq⟩:=cancelTrits L (2^j) (x+1) tw
  refine ⟨r,j+L,rs,by dsimp [L];omega,?_⟩
  intro k
  let s:=r+3^L*k
  let w:=x+2^j*s
  let v:=c+2^j*k
  have veq : w+1=3^L*v :=by
    calc
      w+1=(x+1+2^j*r)+3^L*(2^j*k) :=by dsimp [w,s];ring
      _ = 3^L*v :=by rw [eq];dsimp [v];ring
  have vp : 0<v :=by by_contra! hh;rw [show v=0 by omega,Nat.mul_zero] at veq;omega
  have tl : 2 ≤ 2^L := by exact (Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤L by dsimp [L];omega))
  let n:=2^L*v-1
  have np : 0<n :=by
    have non := Nat.mul_le_mul tl (show 1≤v by omega)
    dsimp [n];omega
  have nplus : n+1=2^L*v :=by dsimp [n];have:=Nat.mul_pos (by omega : 0<2^L) vp;omega
  have u : 3^L*n≤2^L*w :=by
    have eq' : 3^L*(n+1)=2^L*(w+1) :=by rw [nplus,veq];ring
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one] at eq'
    have:=Nat.pow_le_pow_left (by decide : 2≤3) L
    omega
  have wz : 3^d*w≤2^j*(a+3^d*s) :=by
    calc
      3^d*w=3^d*x+2^j*(3^d*s) := by dsimp [w];ring
      _ ≤ 2^j*a+2^j*(3^d*s) :=Nat.add_le_add_right sz _
      _ = _ :=by ring
  have bounds : 3^(d+L)*(2*n)≤3^(d+L)*(a+3^d*s) :=by
    calc
      3^(d+L)*(2*n)=2*(3^d*(3^L*n)) :=by rw [pow_add];ring
      _ ≤ 2*(3^d*(2^L*w)) :=Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u)
      _ = (2*2^L)*(3^d*w) :=by ring
      _ ≤ (2*2^L)*(2^j*(a+3^d*s)) :=Nat.mul_le_mul_left _ wz
      _ = (2*2^(j+L))*(a+3^d*s) :=by rw [pow_add];ring
      _ ≤ _ :=Nat.mul_le_mul_right _ (ratio d j js)
  refine ⟨n,np,Nat.le_of_mul_le_mul_left bounds (pow_pos (by decide) _),?_⟩
  rw [iterate_add_apply,oddRun _ _ vp,←veq,Nat.add_sub_cancel]
  exact word s

#print axioms subprogression

#print axioms strip
end CollatzConjecture.WalletTernaryEscape
