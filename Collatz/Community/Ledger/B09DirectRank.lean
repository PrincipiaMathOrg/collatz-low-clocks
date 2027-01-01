import Collatz.Community.Ledger.B09Grammar

/-! Direct induction for the original caller, building on B09Three
by Chat 9. Keep just two trit branches of U, the multiple-of-six A
and one binary branch of B. There is no assumption on V or C, nor
on any of the other comparisons in the original grammar. -/
namespace CollatzConjecture.B09DirectRank
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

inductive Row : ℕ → ℕ → ℕ → Prop
  | u (x : ℕ) (bit : x%4=2) (tri : x%3=0 ∨ x%9=5) :
      Row x (3*x-11) (98*x)
  | a (x : ℕ) (bit : x%2=0) (tri : x%3=0) :
      Row x (9*x-19) (148*x)
  | b (x : ℕ) (bit : x%4=3) :
      Row x (9*x-8) (168*x)

def Tests (P : ℕ → Prop) (L : ℕ) :=
  ∀ {x y r}, Row x y r → 118≤x → r≤L → (P y ↔ P 1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem step1 {n : ℕ} (h : n%4=1) : P n ↔ P ((3*n+1)/4) := by
  have e : P n ↔ P (2*((3*n+1)/4)) := odd_label inv (by omega) (by omega)
  exact e.trans (double_label inv _)

private theorem step2 {n : ℕ} (h : n%4=3) : P n ↔ P (9*((n+9)/4)-19) := by
  exact (odd_label inv (x:=n) (y:=(3*n+1)/2) (by omega) (by omega)).trans
    (odd_label inv (by omega) (by omega))

private theorem step3 (t : ℕ) : P (8*t+3) ↔ P (9*t+4) := by
  have e := step2 inv (by omega : (8*t+3)%4=3)
  rw [show 9*((8*t+3+9)/4)-19=2*(9*t+4) by omega,double_label inv] at e
  exact e

variable {H L : ℕ} (paid : Paid P H) (base : 2048*1100<H) (tests : Tests P L)
include paid base tests

/-- A multiple of three with two initial odd steps and then an even
step is handled by U at x=3t+5 or by direct descent. Three initial
odd steps allow A. Neither case spends a V or a C test. -/
theorem cover {n : ℕ} (pn : 0<n) (price : 37*n+333≤L) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n prev =>
    by_cases small : n≤1100
    · exact interval inv paid pn (by omega)
    have back (z : ℕ) (pz : 0<z) (lt : z<n) : P z ↔ P 1 :=
      prev z lt pz (by omega)
    by_cases ev : n%2=0
    · have e : P n ↔ P (n/2) := by
        simpa only [shortcutStep_of_mod_two_eq_zero ev] using inv n
      exact e.trans (back _ (by omega) (by omega))
    by_cases h : n%4=1
    · exact (step1 inv h).trans (back _ (by omega) (by omega))
    rcases show n%3=0 ∨ n%3=1 ∨ n%3=2 by omega with q|q|q
    · by_cases sev : n%8=7
      · exact (step2 inv (by omega : n%4=3)).trans
          (tests (Row.a ((n+9)/4) (by omega) (by omega)) (by omega) (by omega))
      obtain ⟨t,et⟩ : ∃ t, n=8*t+3 := ⟨n/8,by omega⟩
      rw [et,step3 inv]
      by_cases even : t%2=0
      · rw [show 9*t+4=2*((9*t+4)/2) by omega,double_label inv]
        exact back _ (by omega) (by omega)
      by_cases one : t%4=1
      · exact (step1 inv (by omega : (9*t+4)%4=1)).trans (back _ (by omega) (by omega))
      rw [show 9*t+4=3*(3*t+5)-11 by omega]
      exact tests (Row.u (3*t+5) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    · rcases show n%9=1 ∨ n%9=4 ∨ n%9=7 by omega with m|m|m
      · obtain ⟨u,hu⟩ : ∃ u, n=9*u-8 ∧ 118≤u := ⟨(n+8)/9,by omega⟩
        rw [hu.1]
        exact tests (Row.b u (by omega)) hu.2 (by omega)
      · obtain ⟨t,et⟩ : ∃ t, n=9*t+4 := ⟨n/9,by omega⟩
        rw [et,←step3 inv]
        exact back _ (by omega) (by omega)
      · obtain ⟨u,hu⟩ : ∃ u, n=3*u-11 ∧ 118≤u := ⟨(n+11)/3,by omega⟩
        rw [hu.1]
        exact tests (Row.u u (by omega) (Or.inl (by omega))) hu.2 (by omega)
    · have e : P ((2*n-1)/3) ↔ P n := odd_label inv (by omega) (by omega)
      exact e.symm.trans (back _ (by omega) (by omega))

/-- The direct rank still pays the entire B progression, including
even sources. One level of halving can be just inside the budget. -/
theorem one {x : ℕ} (pos : 0<x) (le : 168*x≤L) : P (9*x-8) ↔ P 1 := by
  induction x using Nat.strong_induction_on with
  | ind x prev =>
    by_cases sm : x<118
    · exact interval inv paid (by omega) (by omega)
    by_cases even : x%2=0
    · rw [show 9*x-8=2*((9*x-8)/2) by omega,double_label inv]
      by_cases s : (9*x-8)/2≤1100
      · exact interval inv paid (by omega) (by omega)
      exact cover inv paid base tests (by omega) (by omega)
    by_cases z : x%4=1
    · rw [step1 inv (by omega : (9*x-8)%4=1),
        show (3*(9*x-8)+1)/4=9*((3*x+1)/4)-8 by omega]
      exact prev _ (by omega) (by omega) (by omega)
    exact tests (Row.b x (by omega)) (by omega) le

/-- If all three tests through L hold, every positive number 1 mod 3
is settled as soon as the price for U is available. -/
theorem oneTrit {n : ℕ} (pn : 0<n) (tr : n%3=1) (le : 98*(n+11)≤3*L) :
    P n ↔ P 1 := by
  by_cases sm : n≤1100
  · exact interval inv paid pn (by omega)
  by_cases ev : n%2=0
  · rw [show n=2*(n/2) by omega,double_label inv]
    exact cover inv paid base tests (by omega) (by omega)
  by_cases p : n%4=1
  · exact (step1 inv p).trans (cover inv paid base tests (by omega) (by omega))
  rcases show n%9=1 ∨ n%9=4 ∨ n%9=7 by omega with q|q|q
  · rw [show n=9*((n+8)/9)-8 by omega]
    exact one inv paid base tests (by omega) (by omega)
  · obtain ⟨t,et⟩ : ∃ t, n=9*t+4 := ⟨n/9,by omega⟩
    by_cases m : t%3=0
    · rw [et,show 9*t+4=3*(3*t+5)-11 by omega]
      exact tests (Row.u (3*t+5) (by omega) (Or.inr (by omega))) (by omega) (by omega)
    rw [et,←step3 inv]
    rcases show (8*t+3)%3=1 ∨ (8*t+3)%3=2 by omega with b|b
    · have a := show 8*t+3<9*t+4 by omega
      rcases show (8*t+3)%9=1 ∨ (8*t+3)%9=4 ∨ (8*t+3)%9=7 by omega with v|v|v
      · rw [show 8*t+3=9*((8*t+3+8)/9)-8 by omega]
        exact one inv paid base tests (by omega) (by omega)
      · obtain ⟨w,ew⟩ : ∃ w, 8*t+3=9*w+4 := ⟨(8*t+3)/9,by omega⟩
        rw [ew,←step3 inv]
        exact cover inv paid base tests (by omega) (by omega)
      · obtain ⟨u,hu⟩ : ∃ u, 8*t+3=3*u-11 ∧ 118≤u := ⟨(8*t+3+11)/3,by omega⟩
        rw [hu.1]
        exact tests (Row.u u (by omega) (Or.inl (by omega))) hu.2 (by omega)
    · have e : P ((2*(8*t+3)-1)/3) ↔ P (8*t+3) := odd_label inv (by omega) (by omega)
      exact e.symm.trans (cover inv paid base tests (by omega) (by omega))
  · obtain ⟨u,hu⟩ : ∃ u, n=3*u-11 ∧ 118≤u := ⟨(n+11)/3,by omega⟩
    rw [hu.1]
    exact tests (Row.u u (by omega) (Or.inl (by omega))) hu.2 (by omega)

theorem roll {W : ℕ} (hw : 100≤W) (hm : W%9=2)
    (low : 168*(W+7)≤9*L)
    (high : W%2=1 → 196*(W+16)≤9*L) : P (W-1) ↔ P W := by
  have a : P (W-1) ↔ P 1 := by
    rw [show W-1=9*((W+7)/9)-8 by omega]
    exact one inv paid base tests (by omega) (by omega)
  refine a.trans (Iff.symm ?_)
  by_cases h : W%2=0
  · rw [show W=2*(9*((W/2+8)/9)-8) by omega,double_label inv]
    exact one inv paid base tests (by omega) (by omega)
  · have e : P ((2*W-1)/3) ↔ P W := odd_label inv (by omega) (by omega)
    have hi := high (by omega)
    exact e.symm.trans (oneTrit inv paid base tests (by omega) (by omega) (by omega))

theorem ladder {d a W : ℕ} (shape : W=2+9*4^(d+1)*a)
    (rank : 168*(1+3^(d+1)*a)≤L) : P (W-1) ↔ P W := by
  have e : W-1=1+2^(2*(d+1))*(9*a) := by
    rw [shape,pow_mul]
    rw [show (2:ℕ)^2=4 by decide, show 9*4^(d+1)*a=4^(d+1)*(9*a) by ring]
    omega
  have f : W=2*(1+2^(2*d)*(18*a)) := by
    rw [shape,pow_mul,pow_succ];norm_num;ring
  rw [e,f,double_label inv,shortcutLabel_one_add_two_pow_mul inv,
    shortcutLabel_one_add_two_pow_mul inv]
  rw [show 1+3^(d+1)*(9*a)=9*(1+3^(d+1)*a)-8 by
        rw [show 3^(d+1)*(9*a)=9*(3^(d+1)*a) by ring, Nat.mul_add, Nat.mul_one];omega,
      show 1+3^d*(18*a)=9*(1+2*(3^d*a))-8 by
        rw [show 3^d*(18*a)=9*(2*(3^d*a)) by ring,Nat.mul_add,Nat.mul_one];omega]
  rw [show 3^(d+1)*a=3*(3^d*a) by ring] at rank ⊢
  exact (one inv paid base tests (by omega) (by omega)).trans
    (one inv paid base tests (by omega) (by omega)).symm

omit paid base tests in
theorem b09 {j L : ℕ} (paid' : Paid P (b9 j)) (large : 7≤j)
    (test : Tests P L)
    (cost : (if j%2=1 then 168*(5372+6561*j) else 98*(10746+13122*j)) ≤ L) :
    Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=(48341+59049*j)-1 by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega]
  apply roll inv paid' (by unfold b9;omega) test (by omega) (by omega)
  · split_ifs at cost <;> omega
  intro h
  split_ifs at cost <;> omega

omit paid base tests in
theorem b09Ladder {j d a : ℕ} (paid' : Paid P (b9 j)) (large : 7≤j)
    (shape : 5371+6561*j=4^(d+1)*a)
    (test : Tests P (168*(1+3^(d+1)*a))) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=(48341+59049*j)-1 by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega]
  exact ladder inv paid' (by unfold b9;omega) test
    (d:=d) (a:=a) (by rw [Nat.mul_assoc];omega) le_rfl

/- The direct first failure inherits these two bounds on its whole
label. No other edge has been assumed in deriving them. -/
omit tests in
theorem first {L : ℕ} (fail : ¬ Tests P L) :
    ∃ x y r, Row x y r ∧ 118≤x ∧ r≤L ∧ ¬(P y ↔ P 1) ∧ Tests P (r-1) ∧
    ∀ n, 0<n → (P y ↔ P n) → r≤37*n+333 ∧
      (n%3=1 → 3*r≤98*(n+11)) ∧ (n%9=1 → 9*r≤168*(n+8)) := by
  classical
  let Bad (r : ℕ) := ∃ x y, Row x y r ∧ 118≤x ∧ r≤L ∧ ¬(P y ↔ P 1)
  have ex : ∃ r, Bad r := by
    by_contra f
    apply fail
    intro x y r row h l
    by_contra b
    exact f ⟨r,x,y,row,h,l,b⟩
  let r := Nat.find ex
  obtain ⟨x,y,row,h,l,b⟩ := (show Bad r from Nat.find_spec ex)
  have pricePos : ∀ {u v s : ℕ}, Row u v s → 118≤u → 0<s := by
    intro u v s e high
    cases e <;> omega
  have pos : 0<r := pricePos row h
  have prior : Tests P (r-1) := by
    intro u v s e hu hs
    by_contra hv
    exact Nat.find_min ex (show s<r by omega) ⟨u,v,e,hu,by omega,hv⟩
  refine ⟨x,y,r,row,h,l,b,prior,?_⟩
  intro n pn en
  have f : ¬(P n ↔ P 1) := fun a => b (en.trans a)
  refine ⟨?_,?_,?_⟩
  · by_contra! z
    exact f (cover inv paid base prior pn (by omega))
  · intro m
    by_contra! z
    have div : 3 ∣ 98*(n+11) := by omega
    exact f (oneTrit inv paid base prior pn m (by omega))
  · intro m
    by_contra! z
    apply f
    rw [show n=9*((n+8)/9)-8 by omega]
    exact one inv paid base prior (by omega) (by omega)

#print axioms b09
#print axioms b09Ladder
#print axioms first
#print axioms oneTrit
#print axioms roll
#print axioms ladder
#print axioms cover
#print axioms one
end CollatzConjecture.B09DirectRank
