import Collatz.Community.Ledger.B09DescentClock

/-! Transport the comparison at W = 6 mod 8 to a strictly earlier
B09 index. No height bound or interval lemma is used. -/
namespace CollatzConjecture.B09ShiftReturn
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1300000

def K (P : ℕ → Prop) (x : ℕ) := P x ↔ P (3*x+2)

inductive Path : ℕ → ℕ → Prop
  | nil (x) : Path x x
  | odd {m} (t) : Path m (2*t+1) → Path m (3*t+2)
  | six {m} (t) : Path m (64*t+56) → Path m (9*t+8)
  | seven {m} (t) : Path m (128*t+108) → Path m (27*t+23)

inductive Hit : ℕ → ℕ → Prop
  | a (t) : Hit (1931408+4718592*t) t
  | b (t) : Hit (2575208+6291456*t) t
  | c (t) : Hit (3433612+8388608*t) t

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private def norm (k a m : ℕ) : ℕ × ℕ :=
  (shortcutStep^[k] a, 3^shortcutOddCount k a * m)

private theorem nf (k a m x y t : ℕ) (h : norm k a m=(x,y)) :
    P (a+2^k*m*t) ↔ P (x+y*t) := by
  rw [←show (norm k a m).1=x by rw [h],←show (norm k a m).2=y by rw [h]]
  exact shortcutLabel_add_mul_of_eq (k:=k) (u:=m) inv rfl rfl rfl rfl t

private theorem swap (k a y d t : ℕ)
    (l : norm k a 1=(3*y+2,3*d)) (r : norm k (3*a+2) 3=(y,d)) :
    K P (a+2^k*t) ↔ K P (y+d*t) := by
  have b := nf inv k (3*a+2) 3 y d t r
  have f := nf inv k a 1 (3*y+2) (3*d) t l
  rw [mul_one,show 3*y+2+3*d*t=3*(y+d*t)+2 by ring] at f
  unfold K
  rw [f,show 3*(a+2^k*t)+2=3*a+2+2^k*3*t by ring,b]
  exact iff_comm

theorem transport {m x : ℕ} (path : Path m x) : K P m ↔ K P x := by
  induction path with
  | nil => exact Iff.rfl
  | odd t _ ih =>
    refine ih.trans ?_
    unfold K
    rw [odd_label inv (x:=2*t+1) (y:=3*t+2) (by omega) (by omega),
        odd_label inv (x:=3*(2*t+1)+2) (y:=3*(3*t+2)+2) (by omega) (by omega)]
  | six t _ ih =>
    refine ih.trans ?_
    rw [Nat.add_comm _ 56,Nat.add_comm _ 8]
    exact swap inv 6 56 8 9 t (by decide +kernel) (by decide +kernel)
  | seven t _ ih =>
    refine ih.trans ?_
    rw [Nat.add_comm _ 108,Nat.add_comm _ 23]
    exact swap inv 7 108 23 27 t (by decide +kernel) (by decide +kernel)

theorem hit {x t : ℕ} (e : Hit x t) : K P x ↔ K P (24170+59049*t) := by
  cases e with
  | a t =>
    rw [show 1931408+4718592*t=358544+2^19*(3+9*t) by omega,
        show 24170+59049*t=4487+6561*(3+9*t) by omega]
    exact swap inv 19 358544 4487 6561 _ (by decide +kernel) (by decide +kernel)
  | b t =>
    rw [show 2575208+6291456*t=478056+2^21*(1+3*t) by omega,
        show 24170+59049*t=4487+19683*(1+3*t) by omega]
    exact swap inv 21 478056 4487 19683 _ (by decide +kernel) (by decide +kernel)
  | c t =>
    exact swap inv 23 3433612 24170 59049 t (by decide +kernel) (by decide +kernel)

theorem start (i : ℕ) :
    Q P (b9 (8*i+1)) ↔ K P (26847+118098*i) := by
  rw [nine inv]
  unfold Near K
  let m := 26847+118098*i
  have l : P (4*m+1) ↔ P m := by
    have o : m%2=1 := by unfold m;omega
    have r : P m ↔ P ((3*m+1)/2) := odd_label inv o (by omega)
    have f : P (4*m+1) ↔ P (2*(3*m+1)) := odd_label inv (by omega) (by omega)
    rw [double_label inv,show 3*m+1=2*((3*m+1)/2) by omega,double_label inv] at f
    exact f.trans r.symm
  rw [show 1+(48339+59049*(8*i+1))=4*m+1 by unfold m;omega,
      show 2+(48339+59049*(8*i+1))=2*(2*m+1) by unfold m;omega,
      l,double_label inv,odd_label inv (x:=2*m+1) (y:=3*m+2) (by omega) (by omega)]

theorem earlier (t : ℕ) :
    Q P (b9 (2*t)) ↔ K P (24170+59049*t) := by
  rw [nine inv]
  unfold Near K
  rw [show 1+(48339+59049*(2*t))=2*(24170+59049*t) by omega,
      double_label inv,
      odd_label inv (x:=2+(48339+59049*(2*t))) (y:=3*(24170+59049*t)+2)
        (by omega) (by omega)]

theorem shift {i x t : ℕ} (path : Path (26847+118098*i) x) (endpt : Hit x t) :
    Q P (b9 (8*i+1)) ↔ Q P (b9 (2*t)) :=
  (start inv i).trans ((transport inv path).trans ((hit inv endpt).trans (earlier inv t).symm))

theorem close {i x t : ℕ} (paid : Paid P (b9 (8*i+1)))
    (path : Path (26847+118098*i) x) (endpt : Hit x t)
    (price : x ≤ 150*(26847+118098*i)) : Q P (b9 (8*i+1)) := by
  have lt : 2*t < 8*i+1 := by cases endpt <;> omega
  apply (shift inv path endpt).mpr
  exact paid (b9 (2*t)) (by unfold b9;omega)
    (Or.inr (Or.inr (by unfold b9;omega))) (by unfold b9;omega)

omit inv in
private theorem sixPower {r s x m : ℕ} (pos : 0 < s) (px : 0 < x)
    (eq : 9^r*(55*s-8)=64^r*(55*x-8)) (p : Path m s) :
    Path m x ∧ x ≤ s := by
  induction r generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at eq
    obtain rfl : x=s := by omega
    exact ⟨p,le_rfl⟩
  | succ r ih =>
    have mod : x%9=8 := by
      have w : (64:ℕ)^(r+1)%9=1 := by rw [Nat.pow_mod];simp
      have z : (9:ℕ)^(r+1)%9=0 := by rw [pow_succ,Nat.mul_mod_left]
      have e := congrArg (fun y : ℕ => y%9) eq
      change 9^(r+1)*(55*s-8)%9=64^(r+1)*(55*x-8)%9 at e
      rw [Nat.mul_mod,z,Nat.mul_mod (64^(r+1)),w] at e
      omega
    obtain ⟨t,rfl⟩ : ∃ t, x=9*t+8 := ⟨x/9,by omega⟩
    have ee : 9^r*(55*s-8)=64^r*(55*(64*t+56)-8) := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 9)
      rw [←Nat.mul_assoc,←pow_succ',eq,pow_succ, Nat.mul_assoc]
      rw [show 64*(55*(9*t+8)-8)=9*(55*(64*t+56)-8) by omega]
      exact Nat.mul_left_comm _ _ _
    obtain ⟨path,le⟩ := ih (x:=64*t+56) (by omega) ee
    exact ⟨.six t path,by omega⟩

/-- One odd step followed by r six-step blocks and the 19-step exit.
There is no cost hypothesis on the number of blocks. -/
theorem ladder {i r t : ℕ} (paid : Paid P (b9 (8*i+1)))
    (eq : 9^r*(55*(40271+177147*i)-8)=64^r*(55*(1931408+4718592*t)-8)) :
    Q P (b9 (8*i+1)) := by
  have p : Path (26847+118098*i) (40271+177147*i) := by
    rw [show 26847+118098*i=2*(13423+59049*i)+1 by omega,
        show 40271+177147*i=3*(13423+59049*i)+2 by omega]
    exact .odd _ (.nil _)
  obtain ⟨a,b⟩ := sixPower (by omega) (by omega) eq p
  exact close inv paid a (.a t) (by omega)

/-- A separate one-residue example with two leading odd steps. -/
theorem exampleTwo {a : ℕ} (paid : Paid P (b9 (275089+8388608*a))) :
    Q P (b9 (275089+8388608*a)) := by
  let i := 34386+1048576*a
  let t := 1936+59049*a
  have p : Path (26847+118098*i) (1931408+4718592*t) := by
    let d := (26847+118098*i)/4
    rw [show 26847+118098*i=2*(2*d+1)+1 by unfold d i;omega,
      show 1931408+4718592*t=3*(3*d+2)+2 by unfold d i t;omega]
    apply Path.odd
    rw [show 2*(3*d+2)+1=3*(2*d+1)+2 by omega]
    exact .odd _ (.nil _)
  rw [show 275089+8388608*a=8*i+1 by unfold i;omega] at paid ⊢
  exact close inv paid p (.a t) (by unfold i t;omega)
/-- The shortest paid exit needs just one trit from the path. -/
theorem toPaid (a : ℕ) : K P (32*a+8) ↔ Q P (3*a+1) := by
  have l := nf inv 5 8 1 1 3 a (by decide +kernel)
  have r := nf inv 5 26 3 8 27 a (by decide +kernel)
  unfold K Q
  rw [show 32*a+8=8+2^5*1*a by omega,l,
      show 3*(8+2^5*1*a)+2=26+2^5*3*a by omega,r,
      show 9*(3*a+1)-1=8+27*a by omega, Nat.add_comm 1]

omit inv in
private theorem prepend {i x : ℕ} (p : Path (40271+177147*i) x) :
    Path (26847+118098*i) x ∧ x%3=2 := by
  induction p with
  | nil =>
    constructor
    · rw [show 26847+118098*i=2*(13423+59049*i)+1 by omega,
          show 40271+177147*i=3*(13423+59049*i)+2 by omega]
      exact .odd _ (.nil _)
    · omega
  | odd t _ ih => exact ⟨.odd t ih.1,by omega⟩
  | six t _ ih => exact ⟨.six t ih.1,by omega⟩
  | seven t _ ih => exact ⟨.seven t ih.1,by omega⟩

def Short (x : ℕ) : Prop := x%512=456 ∨ x%1024=872 ∨ x%1024=552

theorem cheap {i x : ℕ} (paid : Paid P (b9 (8*i+1)))
    (p : Path (40271+177147*i) x) (bound : x ≤ 150*(26847+118098*i))
    (condition : Short x) : Q P (b9 (8*i+1)) := by
  obtain ⟨path,tr⟩ := prepend p
  unfold Short at condition
  obtain ⟨a,rfl⟩ : ∃ a, x=32*a+8 := ⟨x/32,by omega⟩
  rw [start inv,transport inv path,toPaid inv]
  exact paid _ (by omega) (by unfold Bottom;omega) (by unfold b9;omega)

theorem cheapLadder {i x r : ℕ} (paid : Paid P (b9 (8*i+1)))
    (eq : 9^r*(55*(40271+177147*i)-8)=64^r*(55*x-8))
    (condition : Short x) : Q P (b9 (8*i+1)) := by
  have px : 0 < x := by unfold Short at condition;omega
  obtain ⟨path,bound⟩ := sixPower (by omega) px eq (Path.nil _)
  exact cheap inv paid path (by omega) condition

theorem shortClasses {j : ℕ} (paid : Paid P (b9 j))
    (cases : j%4096=2265 ∨ j%8192=4057 ∨ j%8192=4569) : Q P (b9 j) := by
  obtain ⟨i,rfl⟩ : ∃ i, j=8*i+1 := ⟨j/8,by omega⟩
  exact cheap inv paid (Path.nil _) (by omega) (by unfold Short;omega)
/-- A run of exactly n odd steps. -/
inductive Run : ℕ → ℕ → ℕ → Prop
  | nil (x) : Run x x 0
  | next {s n} (t) : Run s (2*t+1) n → Run s (3*t+2) (n+1)

/-- Arbitrarily many contracting blocks, allowing up to four or
three odd steps after each contraction. -/
inductive Blocks : ℕ → ℕ → Prop
  | nil (x) : Blocks x x
  | c {s y n} (t) : Blocks s (64*t+56) → Run (9*t+8) y n → n ≤ 4 → Blocks s y
  | d {s y n} (t) : Blocks s (128*t+108) → Run (27*t+23) y n → n ≤ 3 → Blocks s y

omit inv in
private theorem follow {m s x n : ℕ} (p : Path m s) (run : Run s x n) :
    Path m x ∧ 2^n*(x+1)=3^n*(s+1) := by
  induction run with
  | nil => exact ⟨p,by simp⟩
  | next t _ ih =>
    refine ⟨.odd t ih.1,?_⟩
    rw [pow_succ,pow_succ]
    nlinarith only [ih.2]

omit inv in
private theorem runBound {s x n N : ℕ} (eq : 2^n*(x+1)=3^n*(s+1)) (le : n ≤ N) :
    2^N*(x+1) ≤ 3^N*(s+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add,pow_add]
  calc
    _ = 2^d*(2^n*(x+1)) := by ring
    _ = 2^d*(3^n*(s+1)) := by rw [eq]
    _ ≤ 3^d*(3^n*(s+1)) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) d)
    _ = _ := by ring

omit inv in
private theorem contracted {m s x : ℕ} (p : Path m s) (word : Blocks s x) :
    Path m x ∧ x ≤ s := by
  induction word with
  | nil => exact ⟨p,le_rfl⟩
  | c t _ run le ih =>
    have f := follow (Path.six t ih.1) run
    have e := runBound f.2 le
    exact ⟨f.1,by omega⟩
  | d t _ run le ih =>
    have f := follow (Path.seven t ih.1) run
    have e := runBound f.2 le
    exact ⟨f.1,by omega⟩

/-- No separate price hypothesis on the words or their length. -/
theorem mixed {i u n x : ℕ} (paid : Paid P (b9 (8*i+1)))
    (run : Run (40271+177147*i) u n) (le : n ≤ 11)
    (word : Blocks u x) (last : Short x) : Q P (b9 (8*i+1)) := by
  have f := follow (Path.nil _) run
  have e := runBound f.2 le
  obtain ⟨p,ub⟩ := contracted f.1 word
  exact cheap inv paid p (by omega) last
#print axioms mixed
#print axioms cheapLadder
#print axioms shortClasses
#print axioms ladder
#print axioms exampleTwo
#print axioms shift
#print axioms close
end CollatzConjecture.B09ShiftReturn
