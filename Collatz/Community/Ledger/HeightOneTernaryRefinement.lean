import Collatz.Community.Ledger.HeightOneDyadicRefinement
import Collatz.Community.Ledger.SparseExponentialFamily

namespace CollatzConjecture.HeightOneTernaryRefinement
open private halve from Collatz.Community.Ledger.HeightOneDyadicRefinement

private theorem unit_mul {a b : ℕ} (ha : a%3≠0) (hb : b%3≠0) : (a*b)%3≠0 := by
  rw [Nat.mul_mod]
  have aa : a%3=1 ∨ a%3=2 := by omega
  have bb : b%3=1 ∨ b%3=2 := by omega
  rcases aa with h|h <;> rcases bb with g|g <;> rw [h,g] <;> decide

private theorem two_unit (k : ℕ) : 2^k%3≠0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; exact unit_mul ih (by decide)

/-- Removing one prescribed ternary digit costs at most four actual shortcut ticks. -/
private theorem inverse_digit (c : ℕ) (pc : 0<c) (uc : c%3≠0) :
    ∃ m≤3, ∃ y, 0<y ∧ y%3≠0 ∧ 3*y+1=2^(m+1)*c := by
  have choices : c%9=1 ∨ c%9=2 ∨ c%9=4 ∨ c%9=5 ∨ c%9=7 ∨ c%9=8 := by omega
  rcases choices with h|h|h|h|h|h
  · exact ⟨1,by decide,(4*c-1)/3,by omega,by omega,by norm_num; omega⟩
  · exact ⟨0,by decide,(2*c-1)/3,by omega,by omega,by norm_num; omega⟩
  · exact ⟨1,by decide,(4*c-1)/3,by omega,by omega,by norm_num; omega⟩
  · exact ⟨2,by decide,(8*c-1)/3,by omega,by omega,by norm_num; omega⟩
  · exact ⟨3,by decide,(16*c-1)/3,by omega,by omega,by norm_num; omega⟩
  · exact ⟨0,by decide,(2*c-1)/3,by omega,by omega,by norm_num; omega⟩

private theorem forward_digit (m y x : ℕ) (eqn : 3*y+1=2^(m+1)*x) :
    shortcutStep^[m+1] y=x := by
  have e : 3*y+1=2*(2^m*x) := by rw [eqn,pow_succ];ring
  have odd : ¬Even y := by rw [Nat.even_iff]; omega
  have step : shortcutStep y=2^m*x := by
    unfold shortcutStep; rw [if_neg odd]; omega
  rw [Function.iterate_succ_apply,step,halve]

private theorem strip (e : ℕ) (c d : ℕ) (pc : 0<c) (uc : c%3≠0) (ud : d%3≠0) :
    ∃ a D l, 0<a ∧ D%3≠0 ∧ l≤4*e ∧ ∀ j,
      shortcutStep^[l] (a+D*j)=c+3^e*d*j ∧
      3^e*(a+D*j+1)≤16^e*(c+3^e*d*j+1) := by
  induction e generalizing c d with
  | zero => exact ⟨c,d,0,pc,ud,by omega,by simp⟩
  | succ e ih =>
    obtain ⟨m,hm,y,py,uy,eqn⟩ := inverse_digit c pc uc
    let dd := 2^(m+1)*d
    obtain ⟨a,D,l,pa,uD,hl,all⟩ := ih y dd py uy (unit_mul (two_unit _) ud)
    refine ⟨a,D,(m+1)+l,pa,uD,by omega,?_⟩
    intro j
    let X := c+3^(e+1)*d*j
    let Y := y+3^e*dd*j
    have id : 3*Y+1=2^(m+1)*X := by
      dsimp [Y,X,dd];rw [pow_succ 3 e]; nlinarith [eqn]
    have le : 2^(m+1)≤16 := by interval_cases m <;> decide
    have bound : 3*(Y+1)≤16*(X+1) := by nlinarith [Nat.mul_le_mul_right X le]
    refine ⟨?_,?_⟩
    · rw [Function.iterate_add_apply,(all j).1];exact forward_digit _ _ _ id
    · calc
        3^(e+1)*(a+D*j+1)=3*(3^e*(a+D*j+1)) := by rw [pow_succ];ring
        _ ≤ 3*(16^e*(Y+1)) := Nat.mul_le_mul_left _ (all j).2
        _ = 16^e*(3*(Y+1)) := by ring
        _ ≤ 16^e*(16*(X+1)) := Nat.mul_le_mul_left _ bound
        _ = _ := by rw [pow_succ];ring

private theorem zero_digit (c d : ℕ) (ud : d%3≠0) :
    ∃ r<3, 3 ∣ c+d*r := by
  have hc : c%3=0 ∨ c%3=1 ∨ c%3=2 := by omega
  have hd : d%3=1 ∨ d%3=2 := by omega
  rcases hc with h|h|h <;> rcases hd with g|g
  all_goals first | exact ⟨0,by decide,Nat.dvd_of_mod_eq_zero (by omega)⟩ | exact ⟨1,by decide,Nat.dvd_of_mod_eq_zero (by omega)⟩ | exact ⟨2,by decide,Nat.dvd_of_mod_eq_zero (by omega)⟩

private theorem zero_class (h c d : ℕ) (ud : d%3≠0) :
    ∃ r<3^h, 3^h ∣ c+d*r := by
  induction h generalizing c with
  | zero => exact ⟨0,by decide,one_dvd _⟩
  | succ h ih =>
    obtain ⟨g,hg,z,eqn⟩ := zero_digit c d ud
    obtain ⟨r,hr,w,hw⟩ := ih z
    refine ⟨g+3*r,?_,w,?_⟩
    · rw [pow_succ];omega
    · calc
        c+d*(g+3*r)=(c+d*g)+3*(d*r) := by ring
        _ = 3*(z+d*r) := by rw [eqn];ring
        _ = _ := by rw [hw,pow_succ];ring

def oneWidth (e k : ℕ) := 5*e+2*(k+1)

private theorem surplus (e k : ℕ) :
    2*2^k*2^(oneWidth e k)*16^e ≤ 3^e*3^(oneWidth e k) := by
  have A : (2^9)^e ≤ (3^6)^e := Nat.pow_le_pow_left (by decide) _
  have B : (2^3)^(k+1) ≤ (3^2)^(k+1) := Nat.pow_le_pow_left (by decide) _
  calc
    _ = (2^9)^e*(2^3)^(k+1) := by
      rw [show 16=2^4 by decide]; simp only [←pow_mul,←pow_add,oneWidth]
      conv_lhs => rw [show 2*2^k=2^(k+1) by rw [pow_succ];ring]
      simp only [←pow_add];congr 1 <;> omega
    _ ≤ (3^6)^e*(3^2)^(k+1) := Nat.mul_le_mul A B
    _ = _ := by simp only [←pow_mul,←pow_add,oneWidth]; congr 1 <;> omega

structure IncomingAt (k n B X : ℕ) : Prop where
  input : ∃ A, 0<A ∧ 2^k*A≤B ∧ shortcutStep^[n] A=X

theorem one_port (c d e k : ℕ) (pc : 0<c) (uc : c%3≠0) (ud : d%3≠0) :
    ∃ r<3^(oneWidth e k), ∃ n≤oneWidth e k+4*e, ∀ j,
      let X := c+3^e*d*(r+3^(oneWidth e k)*j)
      IncomingAt k n X X := by
  obtain ⟨a,D,l,pa,uD,hl,all⟩ := strip e c d pc uc ud
  let h := oneWidth e k
  obtain ⟨r,hr,z0,hz⟩ := zero_class h (a+1) D uD
  refine ⟨r,hr,l+h,by omega,?_⟩
  intro j
  let u := r+3^h*j
  let X := c+3^e*d*u
  let Y := a+D*u
  let z := z0+D*j
  have m : Y+1=3^h*z := by dsimp [Y,u,z]; nlinarith [hz]
  have pz : 0<z := by
    by_cases zero : z=0
    · simp [zero] at m
    · omega
  have hpos : 0<h := by dsimp [h,oneWidth];omega
  have p2 : 1<2^h := calc
    1 < 2^1 := by decide
    _ ≤ 2^h := Nat.pow_le_pow_right (by decide) hpos
  have step : shortcutStep^[h] (2^h*z-1)=Y := by
    rw [SparseExponentialFamily.tower h z pz,←m];omega
  have pX : 0<X := by dsimp [X];omega
  have cap : 3^e*(2^k*2^h*(Y+1)) ≤ (3^e*3^h)*X := calc
    _ = (2^k*2^h)*(3^e*(Y+1)) := by ring
    _ ≤ (2^k*2^h)*(16^e*(X+1)) := Nat.mul_le_mul_left _ (all u).2
    _ ≤ (2^k*2^h)*(16^e*(2*X)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = (2*2^k*2^h*16^e)*X := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (surplus e k)
  have scaled : (3^e*3^h)*(2^k*(2^h*z)) ≤ (3^e*3^h)*X := by
    calc
      _ = 3^e*(2^k*2^h*(Y+1)) := by rw [m]; ring
      _ ≤ _ := cap
  have cash := Nat.le_of_mul_le_mul_left scaled (by positivity : 0<3^e*3^h)
  refine ⟨⟨2^h*z-1,?_,?_,?_⟩⟩
  · have : 2^h≤2^h*z := by simpa using Nat.mul_le_mul_left (2^h) pz
    omega
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans cash
  · rw [Function.iterate_add_apply,step];exact (all u).1

def width (e k : ℕ) :=
  oneWidth e k + oneWidth (e+oneWidth e k+2) (k+4)

/-- Both fixed incoming paths pay on every lift of one common ternary refinement. -/
theorem both_ports_at (c d e k : ℕ) (pc : 0<c) (uc : c%3≠0) (ud : d%3≠0) :
    ∃ r<3^(width e k), ∃ l u, l≤oneWidth e k+4*e ∧
      u≤oneWidth (e+oneWidth e k+2) (k+4)+4*(e+oneWidth e k+2) ∧
      ∀ j, let B := c+3^e*d*(r+3^(width e k)*j)
      IncomingAt k l B B ∧ IncomingAt k u B (9*B-1) := by
  let h := oneWidth e k
  let f := oneWidth (e+h+2) (k+4)
  obtain ⟨a,ha,l,hl,first⟩ := one_port c d e k pc uc ud
  let C := c+3^e*d*a
  have pC : 0<C := by dsimp [C]; omega
  have uc' : (9*C-1)%3≠0 := by omega
  obtain ⟨b,hb,u,hu,second⟩ := one_port (9*C-1) d (e+h+2) (k+4) (by omega) uc' ud
  change ∃ r<3^(h+f), ∃ l u, l≤h+4*e ∧ u≤f+4*(e+h+2) ∧ ∀ j, let B := c+3^e*d*(r+3^(h+f)*j)
    IncomingAt k l B B ∧ IncomingAt k u B (9*B-1)
  refine ⟨a+3^h*b,?_,l,u,hl,hu,?_⟩
  · calc
      _ < 3^h+3^h*b := Nat.add_lt_add_right ha _
      _ = 3^h*(b+1) := by ring
      _ ≤ 3^h*3^f := Nat.mul_le_mul_left _ hb
      _ = 3^(h+f) := (pow_add _ _ _).symm
  intro j
  let t := b+3^f*j
  let B := c+3^e*d*((a+3^h*b)+3^(h+f)*j)
  have lo : B=c+3^e*d*(a+3^h*t) := by dsimp [B,t];rw [pow_add];ring
  have flat : B=C+3^(e+h)*d*t := by rw [lo];dsimp [C];rw [pow_add];ring
  have hi : 9*B-1=(9*C-1)+3^(e+h+2)*d*t := by
    rw [flat,pow_add (3:ℕ) (e+h) 2]
    have : 9*(C+3^(e+h)*d*t)=9*C+3^(e+h)*3^2*d*t := by ring
    omega
  refine ⟨?_,?_⟩
  · change IncomingAt k l B B;rw [lo];exact first t
  · obtain ⟨A,p,fee,path⟩ := (second j).input
    have cap : 2^(k+4)*A≤9*B-1 := by rw [hi];exact fee
    have cash : 2^k*A≤B := by
      have id : 2^(k+4)*A=16*(2^k*A) := by rw [pow_add];ring
      omega
    refine ⟨⟨A,p,cash,?_⟩⟩
    change shortcutStep^[u] A=9*B-1
    rw [hi];exact path

theorem both_ports (c d e k : ℕ) (pc : 0<c) (uc : c%3≠0) (ud : d%3≠0) :
    ∃ r<3^(width e k), ∃ l u, ∀ j, let B := c+3^e*d*(r+3^(width e k)*j)
      IncomingAt k l B B ∧ IncomingAt k u B (9*B-1) := by
  obtain ⟨r,hr,l,u,_,_,all⟩ := both_ports_at c d e k pc uc ud
  exact ⟨r,hr,l,u,all⟩

theorem factor_stride (d : ℕ) (p : 0<d) : ∃ e g, d=3^e*g ∧ g%3≠0 := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases m : d%3=0
    · have div : 0<d/3 := by omega
      obtain ⟨e,g,eqn,hg⟩ := ih (d/3) (by omega) div
      refine ⟨e+1,g,?_,hg⟩
      have : d=3*(d/3) := by omega
      calc
        d = 3*(d/3) := this
        _ = 3*(3^e*g) := by rw [eqn]
        _ = 3^(e+1)*g := by rw [pow_succ];ring
    · exact ⟨0,d,by simp,m⟩

#print axioms one_port
#print axioms both_ports
#print axioms factor_stride
end CollatzConjecture.HeightOneTernaryRefinement
