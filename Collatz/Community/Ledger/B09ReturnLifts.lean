import Collatz.Community.Ledger.B09PaidContract

/-! Construct a full progression for every admissible pair of run lengths.
The witnesses come from lifting odd linear congruences one bit at a time. -/
namespace CollatzConjecture.B09ReturnLifts
open AdjacentSmoothTransport B09BottomDescent B09ReturnSearch B09ReturnBudget
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

theorem liftOdd (a b c n : ℕ) (ha : a%2=1) :
    ∃ x k : ℕ, c+a*x=b+2^n*k := by
  induction n with
  | zero =>
    have h : b ≤ a*b := by simpa using Nat.mul_le_mul_right b (show 1≤a by omega)
    exact ⟨b,c+a*b-b,by rw [pow_zero];omega⟩
  | succ n ih =>
    obtain ⟨x,k,e⟩ := ih
    by_cases even : k%2=0
    · exact ⟨x,k/2,by rw [pow_succ,mul_assoc,show 2*(k/2)=k by omega,e]⟩
    refine ⟨x+2^n,(k+a)/2,?_⟩
    rw [pow_succ,mul_assoc (2^n),show 2*((k+a)/2)=k+a by omega,
        Nat.mul_add a,←Nat.add_assoc,e,Nat.mul_add, Nat.mul_comm a (2^n),Nat.add_assoc]

theorem liftSmall (a b c n : ℕ) (ha : a%2=1) (hb : b<2^n) :
    ∃ x k : ℕ, x<2^n ∧ c+a*x=b+2^n*k := by
  obtain ⟨x,k,e⟩ := liftOdd a b c n ha
  have m := congrArg (fun z : ℕ => a*z) (Nat.mod_add_div x (2^n))
  change a*(x%2^n+2^n*(x/2^n))=a*x at m
  rw [Nat.mul_add,mul_left_comm a (2^n)] at m
  have t : a*(x/2^n)≤k := by
    by_contra! bad
    have h := Nat.mul_le_mul_left (2^n) (show k+1≤a*(x/2^n) by omega)
    rw [Nat.mul_add,mul_one] at h
    omega
  refine ⟨x%2^n,k-a*(x/2^n),Nat.mod_lt _ (by omega),?_⟩
  rw [Nat.mul_sub]
  have h := Nat.mul_le_mul_left (2^n) t
  omega

theorem construction (m r : ℕ) :
    ∃ a : ℕ, a<2^(m+3*r+15) ∧ ∀ i : ℕ, ∃ q k z : ℕ,
      w (a+2^(m+3*r+15)*i)+2=4*(2^m*q) ∧
      15*(3^m*q)=111+256*(8^r*k) ∧
      3^r*k=13+32*z := by
  have o (j : ℕ) : 3^j%2=1 :=
    Nat.odd_iff.mp ((show Odd (3:ℕ) by decide).pow)
  have e1 : 2^(3*r+13)=256*8^r*32 := by
    rw [pow_add,pow_mul];ring
  have e2 : 2^(m+3*r+15)=4*2^m*2^(3*r+13) := by
    rw [show m+3*r+15=2+m+(3*r+13) by omega,pow_add,pow_add];ring
  obtain ⟨b,s,bsmall,e⟩ := liftSmall (3^r) 13 0 5 (o r) (by decide)
  obtain ⟨u,v,usmall,f⟩ := liftSmall (15*3^m) (111+256*(8^r*b)) 0 (3*r+13)
    (by rw [Nat.mul_mod,o]) (by
      rw [e1]
      have z := Nat.mul_le_mul_left (8^r) (show b+1≤32 by omega)
      rw [Nat.mul_add,mul_one] at z
      have p : 0<8^r := by positivity
      omega)
  obtain ⟨a,g,asmall,h⟩ := liftSmall 59049 (4*(2^m*u)) 48343 (m+3*r+15) (by decide)
    (by rw [e2,←mul_assoc];exact Nat.mul_lt_mul_of_pos_left usmall (by positivity))
  rw [zero_add] at e f
  refine ⟨a,asmall,?_⟩
  intro i
  let j := g+59049*i
  let l := v+15*3^m*j
  refine ⟨u+2^(3*r+13)*j,b+32*l,s+3^r*l,?_,?_,?_⟩
  · unfold w
    calc
      _ = (48343+59049*a)+2^(m+3*r+15)*(59049*i) := by ring
      _ = _ := by rw [h,e2];unfold j;ring
  · calc
      _ = 15*3^m*u+2^(3*r+13)*(15*3^m*j) := by ring
      _ = _ := by rw [f,e1];unfold l;ring
  · rw [Nat.mul_add,e];ring

theorem progression (m r : ℕ) (lo : 1 ≤ m) (len : 0 < r) (rate : 5*m ≤ 12*r+100) :
    ∃ a : ℕ, a<2^(m+3*r+15) ∧ ∀ i : ℕ, ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
      Paid P (b9 (a+2^(m+3*r+15)*i)) → Q P (b9 (a+2^(m+3*r+15)*i)) := by
  obtain ⟨a,asmall,h⟩ := construction m r
  refine ⟨a,asmall,?_⟩
  intro i P inv paid
  obtain ⟨q,k,z,e,g,t⟩ := h i
  have hit : 3^m*q%256=161 := by omega
  have b : 5*addr (3^m*q)-1=8^r*k := by unfold addr;omega
  have dv : 8^r ∣ 5*addr (3^m*q)-1 := ⟨k,b⟩
  apply repeated inv (m:=m) (r:=r) (q:=q) paid e rfl lo hit len rate dv
  left
  have tri := trit (m:=m) (q:=q) rfl lo hit
  have pos : 0 < addr (3^m*q) := by unfold addr;omega
  obtain ⟨_,_,_,eq⟩ := chain inv (r:=r) pos (by omega) dv
  rw [b,mul_left_comm (3^r),t] at eq
  have u := Nat.eq_of_mul_eq_mul_left (by positivity : 0<8^r) eq
  omega

theorem residue (m r : ℕ) (lo : 1 ≤ m) (len : 0 < r) (rate : 5*m ≤ 12*r+100) :
    ∃ a : ℕ, a<2^(m+3*r+15) ∧ ∀ j : ℕ, j%2^(m+3*r+15)=a →
      ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
        Paid P (b9 j) → Q P (b9 j) := by
  obtain ⟨a,ha,all⟩ := progression m r lo len rate
  refine ⟨a,ha,?_⟩
  intro j e
  have h := all (j/2^(m+3*r+15))
  rw [←e,Nat.mod_add_div] at h
  exact h

#print axioms residue
#print axioms construction
#print axioms progression
end CollatzConjecture.B09ReturnLifts
