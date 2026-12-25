import Collatz.Community.Ledger.B09RankPeel

/-! A one-halving return after any run, followed by any positive
number of odd-even pairs. Its price is that of an ordinary B test,
with sharper prices according to the residue of the new source. -/
namespace CollatzConjecture.B09RankTurn
open AdjacentSmoothTransport B09BottomDescent B09DirectRank B09RankPeel
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

def Bill (r b : ℕ) :=
  r≤168*b ∧ (b%2=0 → r≤111*b+222) ∧ (b%4=1 → r≤42*(3*b+1))

def Turns (r n : ℕ) :=
  ∀ d q k t : ℕ, n+1=2^d*q → 3^d*q=3+6*4^(k+1)*t → Bill r (1+3^k*t)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

/-- When the second block is long the new index 1+3^k t
can be much smaller than either of the two inputs. -/
theorem land {n d q k t : ℕ} (h : n+1=2^d*q) (e : 3^d*q=3+6*4^(k+1)*t) :
    P n ↔ P (9*(1+3^k*t)-8) := by
  have l : 3^d*q-1=2*(1+2^(2*(k+1))*(3*t)) := by
    rw [e,pow_mul,show (2:ℕ)^2=4 by decide,
      show 6*4^(k+1)*t=2*(4^(k+1)*(3*t)) by ring]
    omega
  rw [show n=2^d*q-1 by clear * - h;omega,shortcutLabel_two_pow_mul_sub_one inv,l,
    double_label inv,shortcutLabel_one_add_two_pow_mul inv]
  rw [show 1+3^(k+1)*(3*t)=9*(1+3^k*t)-8 by
        rw [show 3^(k+1)*(3*t)=9*(3^k*t) by ring,Nat.mul_add 9 1,Nat.mul_one]
        clear * - k t;omega]

variable {H r : ℕ} (paid : Paid P H) (base : 2048*1100<H) (prev : Tests P (r-1))
include paid base prev

theorem bill {b : ℕ} (p : 0<b) (bad : ¬(P (9*b-8) ↔ P 1)) : Bill r b := by
  refine ⟨?_,?_,?_⟩
  · by_contra! e
    exact bad (one inv paid base prev p (by omega))
  · intro bit
    by_contra! e
    have h := odd_label inv (x:=3*b-3) (y:=(9*b-8)/2) (by omega) (by omega)
    apply bad
    rw [show 9*b-8=2*((9*b-8)/2) by omega,double_label inv,←h]
    exact cover inv paid base prev (by omega) (by omega)
  · intro bit
    by_contra! e
    have h := odd_label inv (x:=9*b-8) (y:=2*(9*((3*b+1)/4)-8)) (by omega) (by omega)
    apply bad
    rw [h,double_label inv]
    exact one inv paid base prev (by omega) (by omega)

theorem turns {n : ℕ} (bad : ¬(P n ↔ P 1)) : Turns r n := by
  intro d q k t h e
  exact bill inv paid base prev (by omega) (fun z => bad ((land inv h e).trans z))

/- At length two only 27 modulo 32 can survive the one-halving branch. -/
omit inv paid base prev in
theorem two {y n r : ℕ} (s : Start y n r) (t : Turns r n) : n%32≠11 := by
  intro e
  obtain ⟨u,h⟩ : ∃ u, n=32*u+11 := ⟨n/32,by omega⟩
  have b := (t 2 (8*u+3) 0 (3*u+1) (by omega) (by omega)).1
  have h' := (prices s).2.2.2.1
  norm_num at b
  clear * - h b h'
  omega

/- At length three, a first failure with q=1 mod 8 can only be
a B test with an additional two binary digits fixed. -/
omit inv paid base prev in
theorem three {y n r : ℕ} (s : Start y n r) (t : Turns r n)
    (h : n%64=7) : n%9=1 ∧ n%256=71 := by
  obtain ⟨u,h'⟩ : ∃ u, n=64*u+7 := ⟨n/64,by omega⟩
  have b := t 3 (8*u+1) 0 (9*u+1) (by omega) (by omega)
  unfold Bill at b
  norm_num at b
  have p : 340≤n := by clear * - s;cases s <;> omega
  have dl : n%9=1 ∧ 9*r=168*(n+8) ∨ 3*r=98*(n+11) ∨ r=37*n+333 := by
    clear * - s;cases s <;> omega
  clear * - p dl b h'
  omega

/- At length four the corresponding A branch is impossible. -/
omit inv paid base prev in
theorem four {y n r : ℕ} (s : Start y n r) (t : Turns r n)
    (m : n%3=0) : n%128≠47 := by
  intro e
  obtain ⟨u,h⟩ : ∃ u, n=128*u+47 := ⟨n/128,by omega⟩
  have b := (t 4 (8*u+3) 0 (27*u+10) (by omega) (by omega)).1
  have fit : r=37*n+333 := by clear * - m s;cases s <;> omega
  norm_num at b
  clear * - fit b h
  omega

/-- For the other length-three residue in B, 2n+1=4c-1 with
c=(n+1)/2 an earlier 244 address. -/
theorem threeB {y n : ℕ} (s : Start y n r) (small : n<H)
    (eq : P n ↔ P (2*n+1)) (m : n%9=1) (h : n%64=39) : P n ↔ P 1 := by
  let c := (n+1)/2
  have bot : Bottom c := by
    unfold Bottom c
    right;left
    clear * - m h
    omega
  have point := paid c (by unfold c;omega) bot (by unfold c;omega)
  have a := odd_label inv (x:=2*n+1) (y:=3*n+2) (by omega) (by omega)
  have b := odd_label inv (x:=3*n+2) (y:=9*c-1) (by omega) (by unfold c;omega)
  have mb := (prices s).2.2.2.1
  rw [eq,a,b,←point,show c=2*((n+1)/4) by unfold c;omega,double_label inv]
  exact cover inv paid base prev (by omega) (by clear * - h mb;omega)

#print axioms land
#print axioms bill
#print axioms turns
#print axioms two
#print axioms three
#print axioms four
#print axioms threeB
end CollatzConjecture.B09RankTurn
