import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Collatz.Community.Ledger.OneFamilySparse2828PairedCentres

namespace CollatzConjecture.OneFamilySparseTritUnitInverse

private theorem gap (a : ℕ) (unit : a%3≠0) :
    ∃ e x : ℕ, 0<e ∧ e≤4 ∧ 0<x ∧ x%3≠0 ∧ 3*x+1=2^e*a := by
  have hh : a%9=1 ∨ a%9=2 ∨ a%9=4 ∨ a%9=5 ∨ a%9=7 ∨ a%9=8 := by omega
  rcases hh with h|h|h|h|h|h
  · exact ⟨2,12*(a/9)+1,by decide,by decide,by omega,by omega,by norm_num; omega⟩
  · exact ⟨1,6*(a/9)+1,by decide,by decide,by omega,by omega,by norm_num; omega⟩
  · exact ⟨2,12*(a/9)+5,by decide,by decide,by omega,by omega,by norm_num; omega⟩
  · exact ⟨3,24*(a/9)+13,by decide,by decide,by omega,by omega,by norm_num; omega⟩
  · exact ⟨4,48*(a/9)+37,by decide,by decide,by omega,by omega,by norm_num; omega⟩
  · exact ⟨1,6*(a/9)+5,by decide,by decide,by omega,by omega,by norm_num; omega⟩

private theorem flats (e y : ℕ) : shortcutStep^[e] (2^e*y)=y := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    have eqn : 2^(e+1)*y=2*(2^e*y) := by rw [pow_succ]; ring
    rw [eqn]
    have par : Even (2*(2^e*y)) := ⟨2^e*y,by ring⟩
    simpa [shortcutStep,par] using ih

private theorem inverse_gap (e x y : ℕ) (he : 0<e) (eqn : 3*x+1=2^e*y) :
    shortcutStep^[e] x=y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt he)
  have same : 3*x+1=2*(2^k*y) := eqn.trans (by rw [pow_succ]; ring)
  have hp : ¬ Even x := by rw [Nat.even_iff]; omega
  rw [Function.iterate_succ_apply]
  have st : shortcutStep x=2^k*y := by rw [shortcutStep]; split <;> first | contradiction | omega
  rw [st,flats]

private theorem pow2_unit (e : ℕ) : (2:ℕ)^e%3≠0 := by
  induction e with
  | zero => decide
  | succ n ih => rw [pow_succ,Nat.mul_mod]; omega

/-- Consume all fixed trits by authentic ordinary inverse odd blocks. -/
theorem strip (p a d : ℕ) (unit : a%3≠0) (du : d%3≠0) :
    ∃ A D h : ℕ, 0<A ∧ D%3≠0 ∧
      ∀ n, shortcutStep^[h] (A+D*n)=a+3^p*d*n := by
  induction p generalizing a d with
  | zero => exact ⟨a,d,0,by omega,du,fun n => by simp⟩
  | succ p ih =>
    obtain ⟨e,x,he,_,xp,xu,eqn⟩ := gap a unit
    have eu : (2^e*d)%3≠0 := by
      have hu := pow2_unit e
      have a : 2^e%3=1 ∨ 2^e%3=2 := by omega
      have b : d%3=1 ∨ d%3=2 := by omega
      rw [Nat.mul_mod]; rcases a with h|h <;> rcases b with q|q <;> rw [h,q] <;> decide
    obtain ⟨A,D,h,ap,dd,rec⟩ := ih x (2^e*d) xu eu
    refine ⟨A,D,e+h,ap,dd,fun n => ?_⟩
    rw [Function.iterate_add_apply,rec]
    apply inverse_gap _ _ _ he
    calc
      _ = (3*x+1)+3*(3^p*(2^e*d)*n) := by ring
      _ = _ := by rw [eqn,pow_succ]; ring

/-- Solve A+D*r+1=0 modulo the required power of 3 by lifting one trit. -/
theorem tail_residue (A D m : ℕ) (du : D%3≠0) :
    ∃ r k, r<3^m ∧ A+D*r+1=3^m*k := by
  induction m with
  | zero => exact ⟨0,A+1,by decide,by simp⟩
  | succ m ih =>
    obtain ⟨r,k,hr,hk⟩ := ih
    have good : ∃ z:ℕ, z≤2 ∧ 3 ∣ k+D*z := by
      have a : D%3=1 ∨ D%3=2 := by omega
      have b : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
      rcases a with h|h <;> rcases b with q|q|q <;>
        first | exact ⟨0,by decide,by omega⟩ | exact ⟨1,by decide,by omega⟩ |
          exact ⟨2,by decide,by omega⟩
    obtain ⟨z,hz,u,hu⟩ := good
    refine ⟨r+3^m*z,u,?_,?_⟩
    · have h := Nat.mul_le_mul_left (3^m) hz
      rw [pow_succ]; omega
    · calc
        _ = (A+D*r+1)+3^m*(D*z) := by ring
        _ = 3^m*(k+D*z) := by rw [hk]; ring
        _ = _ := by rw [hu,pow_succ]; ring

private theorem odds (e n : ℕ) (pos : 0<n) :
    shortcutStep^[e] (2^e*n-1)=3^e*n-1 := by
  induction e generalizing n with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    have top : 2^(e+1)*n=2*(2^e*n) := by rw [pow_succ]; ring
    have big : 0<2^e*n := by positivity
    have hop : ¬Even (2^(e+1)*n-1) := by rw [Nat.even_iff,top]; omega
    have one : shortcutStep (2^(e+1)*n-1)=2^e*(3*n)-1 := by
      rw [shortcutStep]
      split
      · contradiction
      rw [top]
      rw [show 2^e*(3*n)=3*(2^e*n) by ring]; omega
    rw [one,ih _ (by omega),pow_succ]; ring_nf

/-- One paid port on a subaddress. No binary restriction on t. -/
def Bought (a d b s r m : ℕ) : Prop := ∃ h, ∀ t, ∃ x, 0<x ∧
    196609*x ≤ b+s*(r+3^m*t) ∧ shortcutStep^[h] x=a+d*(r+3^m*t)

theorem one (p a d b s : ℕ) (au : a%3≠0) (du : d%3≠0) (bp : 0<b) (sp : 0<s) :
    ∃ r m, r<3^m ∧ Bought a (3^p*d) b s r m := by
  obtain ⟨A,D,h,ap,dy,route⟩ := strip p a d au du
  let L := 196609*(A+D+1)
  let bits := L.size+1
  let m := 2*bits
  have Lpos : 0<L := by dsimp [L]; omega
  have grow : L*2^m ≤ 3^m := by
    have h0 : L<2^L.size := Nat.size_le.mp (le_refl L.size)
    have hz : L ≤ 2^bits := (Nat.le_of_lt h0).trans (Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega))
    calc
      _ ≤ 2^bits*2^m := Nat.mul_le_mul_right _ hz
      _ = 8^bits := by change 2^bits*2^(2*bits)=8^bits; rw [pow_mul 2 2 bits,←mul_pow]; norm_num
      _ ≤ 9^bits := Nat.pow_le_pow_left (by decide) _
      _ = 3^m := by change 9^bits=3^(2*bits); rw [pow_mul 3 2 bits]; norm_num
  obtain ⟨r,u,hr,hu⟩ := tail_residue A D m dy
  refine ⟨r,m,hr,h+m,fun t => ?_⟩
  let n := r+3^m*t
  let q := u+D*t
  have eqn : A+D*n+1=3^m*q := by
    calc
      _ = A+D*r+1+3^m*(D*t) := by dsimp [n]; ring
      _ = _ := by rw [hu]; dsimp [q]; ring
  have qp : 0<q := by
    by_contra! hq
    have zz : q=0 := by omega
    rw [zz,Nat.mul_zero] at eqn
    omega
  have ypos : 0<2^m*q-1 := by
    have mm : m≠0 := by dsimp [m,bits]; omega
    obtain ⟨k,hm⟩ := Nat.exists_eq_succ_of_ne_zero mm
    have pp : 0<2^k*q := by positivity
    rw [hm,show 2^(k+1)*q=2*(2^k*q) by rw [pow_succ]; ring]; omega
  have cash : 196609*(2^m*q) ≤ b+s*n := by
    suffices bound : 3^m*(196609*(2^m*q)) ≤ 3^m*(b+s*n) from
      Nat.le_of_mul_le_mul_left bound (by positivity)
    have budget : n+1 ≤ b+s*n := by
      have := Nat.mul_le_mul_right n sp; simp at this; omega
    have major : A+D*n+1 ≤ (A+D+1)*(b+s*n) := by
      calc
        _ ≤ (A+D+1)*(n+1) := by nlinarith [Nat.zero_le (A*n)]
        _ ≤ _ := Nat.mul_le_mul_left _ budget
    calc
      3^m*(196609*(2^m*q)) = (196609*2^m)*(3^m*q) := by ring
      _ = (196609*2^m)*(A+D*n+1) := by rw [eqn]
      _ ≤ (196609*2^m)*((A+D+1)*(b+s*n)) := Nat.mul_le_mul_left _ major
      _ = (L*2^m)*(b+s*n) := by dsimp [L]; ring
      _ ≤ 3^m*(b+s*n) := Nat.mul_le_mul_right _ grow
  refine ⟨2^m*q-1,ypos,?_,?_⟩
  · exact (Nat.mul_le_mul_left 196609 (Nat.sub_le _ _)).trans cash
  · rw [Function.iterate_add_apply,odds _ _ qp,←eqn,Nat.add_sub_cancel]
    exact route n

#print axioms one
end CollatzConjecture.OneFamilySparseTritUnitInverse
