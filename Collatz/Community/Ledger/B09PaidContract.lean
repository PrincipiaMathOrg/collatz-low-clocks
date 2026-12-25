import Collatz.Community.Ledger.B09LoopKernel

/-!
Adapted from the Principia theorem search. The width-one identity and
contracting steps are Anton's TriplingLowSecondaryWidthOne and
TriplingContractingComparison. The six-step restart is
TriplingLowSecondaryEvenGapRestart. We check these transports in the
shortcut language here, without the weighted induction hypotheses.
-/
namespace CollatzConjecture.B09ReturnSearch
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def w (j : ℕ) := 48341+59049*j

def step (x : ℕ) := (3*x+1)/8
def addr (y : ℕ) := (3*y+29)/256
def Gap (P : ℕ → Prop) (x : ℕ) := P (x-1) ↔ P (2*x-1)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem shift {x : ℕ} (pos : 0 < x) :
    Gap P x ↔ (P (x-1) ↔ P (3*x-1)) :=
  iff_congr Iff.rfl (odd_label inv (by omega) (by omega))

theorem atW (j : ℕ) : Q P (b9 j) ↔ (P (w j-1) ↔ P (w j)) := by
  rw [nine inv]
  unfold Near w
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
      show 2+(48339+59049*j)=48341+59049*j by omega]

theorem delta {x : ℕ} (p : 0 < x) :
    (P (8*x-3) ↔ P (8*x-2)) ↔ Gap P (2*x) := by
  unfold Gap
  rw [show 8*x-3=4*(2*x-1)+1 by omega,B09LoopKernel.down inv,
      show 3*(2*x-1)+1=2*(3*x-1) by omega,double_label inv,
      show 8*x-2=2*(4*x-1) by omega,double_label inv,
      show 2*(2*x)=4*x by omega]
  exact iff_congr (odd_label inv (by omega) (by omega)).symm Iff.rfl

theorem reduced {j m q : ℕ} (e : w j+2=4*(2^m*q)) (m1 : 1 ≤ m) :
    Q P (b9 j) ↔ Gap P (2^m*q) := by
  obtain ⟨s,rfl⟩ : ∃ s, m=s+1 := ⟨m-1,by omega⟩
  rw [pow_succ',mul_assoc] at e ⊢
  have p : 0 < 2^s*q := by have : 0 < w j := by unfold w;omega
                           omega
  rw [atW inv j,show w j=8*(2^s*q)-2 by omega,show 8*(2^s*q)-2-1=8*(2^s*q)-3 by omega,
    delta inv p]

theorem widthOne {m q y : ℕ} (ey : y=3^m*q) (phase : y%4=1) :
    Gap P (2^m*q) ↔ (P ((y-1)/4) ↔ P (9*((y-1)/4)+2)) := by
  have pos : 0 < 2^m*q := by
    have h : q ≠ 0 := by intro h;rw [h,mul_zero] at ey;omega
    positivity
  have e : P (3*(2^m*q)-1) ↔ P (3*y-1) := by
    rw [ey,show 3*(2^m*q)=2^m*(3*q) by ring,
        show 3*(3^m*q)=3^m*(3*q) by ring,shortcutLabel_two_pow_mul_sub_one inv]
  have l : P (2^m*q-1) ↔ P ((y-1)/4) := by
    rw [shortcutLabel_two_pow_mul_sub_one inv,←ey]
    exact (iff_of_eq (congrArg P (show y-1=2*(2*((y-1)/4)) by omega))).trans
      ((double_label inv _).trans (double_label inv _))
  rw [shift inv pos]
  refine iff_congr l (e.trans ?_)
  rw [show 3*y-1=2*(6*((y-1)/4)+1) by omega,double_label inv]
  exact odd_label inv (by omega) (by omega)

theorem restart {z : ℕ} (h : z%64=40) :
    (P z ↔ P (9*z+2)) ↔ Q P ((3*z+8)/64) := by
  obtain ⟨i,rfl⟩ : ∃ i, z=40+64*i := ⟨z/64,by omega⟩
  change (_ ↔ _) ↔ (P _ ↔ P _)
  rw [show (3*(40+64*i)+8)/64=2+3*i by omega,
    show 9*(40+64*i)+2=362+576*i by omega, show 9*(2+3*i)-1=17+27*i by omega]
  exact iff_congr
    (shortcutLabel_add_mul_of_eq (k:=6) (c:=1) (u:=1) inv
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) i)
    (shortcutLabel_add_mul_of_eq (k:=6) (c:=1) (u:=9) inv
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) i)

theorem enter {m q y : ℕ} (ey : y=3^m*q) (hit : y%256=161) :
    Gap P (2^m*q) ↔ Q P (addr y) := by
  rw [widthOne inv ey (by omega),restart inv (by omega)]
  unfold addr
  rw [show (3*((y-1)/4)+8)/64=(3*y+29)/256 by omega]

theorem contract {x : ℕ} (h : x%8=5) : Q P x ↔ Q P (step x) := by
  obtain ⟨i,rfl⟩ : ∃ i, x=5+8*i := ⟨x/8,by omega⟩
  change (P _ ↔ P _) ↔ (P _ ↔ P _)
  rw [show step (5+8*i)=2+3*i by unfold step;omega,
    show 9*(5+8*i)-1=44+72*i by omega,show 9*(2+3*i)-1=17+27*i by omega]
  exact iff_congr
    (shortcutLabel_add_mul_of_eq (k:=3) (c:=1) (u:=1) inv
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) i)
    (shortcutLabel_add_mul_of_eq (k:=3) (c:=1) (u:=9) inv
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) i)

theorem chain {x r : ℕ} (p : 0 < x) (tr : x%3=2) (div : 8^r ∣ 5*x-1) :
    (Q P x ↔ Q P (step^[r] x)) ∧ 0 < step^[r] x ∧
    (0 < r → step^[r] x%9=2) ∧ 8^r*(5*step^[r] x-1)=3^r*(5*x-1) := by
  induction r generalizing x with
  | zero => simp [p]
  | succ r ih =>
    obtain ⟨k,he⟩ := div
    rw [pow_succ',mul_assoc] at he
    have bit : x%8=5 := by omega
    have shift : 8*(5*step x-1)=3*(5*x-1) := by unfold step;omega
    have digit : step x%9=2 := by unfold step;omega
    have next : 8^r ∣ 5*step x-1 := by
      refine ⟨3*k,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
      rw [shift,he];ring
    obtain ⟨a,b,c,d⟩ := ih (x:=step x) (by omega) (by omega) next
    rw [Function.iterate_succ_apply]
    refine ⟨(contract inv bit).trans a,b,?_,?_⟩
    · intro _
      by_cases h : r=0
      · simpa [h] using digit
      exact c (by omega)
    rw [pow_succ',mul_assoc,d, pow_succ',←mul_assoc, mul_comm 8,
        mul_assoc, shift]
    ring

#print axioms chain
#print axioms enter
end CollatzConjecture.B09ReturnSearch

/-! Two ways to use only the original Paid budget after an even-gap
restart. One doubles the initial address. The other halves the output of
an arbitrary positive number of contracting steps. -/
namespace CollatzConjecture.B09ReturnBudget
open AdjacentSmoothTransport B09BottomDescent B09ReturnSearch
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

theorem scale {m r : ℕ} (rate : 5*m ≤ 12*r+100) :
    3^(m+r) ≤ 3400*2^(m+3*r) := by
  let d := 12*r+100-5*m
  have e : (m+r)*5+d=17*r+100 := by unfold d;omega
  have f : (m+3*r)*5+d=27*r+100 := by unfold d;omega
  have h := Nat.pow_le_pow_left (by decide : 3^17 ≤ 2^27) r
  have a : 3^100 ≤ 3400^5*2^100 := by decide +kernel
  apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^d)
  calc
    _ ≤ (3^(m+r))^5*3^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d)
    _ = (3^17)^r*3^100 := by rw [←Nat.pow_mul,←Nat.pow_add,e,Nat.pow_add,Nat.pow_mul]
    _ ≤ (2^27)^r*(3400^5*2^100) := Nat.mul_le_mul h a
    _ = (3400*2^(m+3*r))^5*2^d := by
      rw [Nat.mul_pow,←Nat.pow_mul 2 (m+3*r),mul_assoc (3400^5),←Nat.pow_add,f,
        Nat.pow_add,Nat.pow_mul 2 27];ring

theorem room {j m q : ℕ} (e : w j+2=4*(2^m*q)) :
    1993*(2^m*q) < 100*b9 j := by unfold w at e;unfold b9;omega

theorem firstCost {j m q y : ℕ} (e : w j+2=4*(2^m*q)) (ey : y=3^m*q)
    (cap : m ≤ 16) : 2*addr y < b9 j := by
  obtain ⟨l,hl⟩ : ∃ l, 16=m+l := ⟨16-m,by omega⟩
  have a : 3^m ≤ 657*2^m := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^l)
    calc
      _ ≤ 3^m*3^l := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) l)
      _ = 3^16 := by rw [←Nat.pow_add,show m+l=16 by omega]
      _ ≤ 657*2^16 := by decide +kernel
      _ = _ := by rw [Nat.mul_assoc,←Nat.pow_add,show m+l=16 by omega]
  have z := Nat.mul_le_mul_right q a
  rw [←ey,mul_assoc] at z
  have h := room e
  unfold addr
  omega

theorem lastCost {j m q y r v : ℕ} (e : w j+2=4*(2^m*q)) (ey : y=3^m*q)
    (vpos : 0 < v) (eq : 8^r*(5*v-1)=3^r*(5*addr y-1))
    (rate : 5*m ≤ 12*r+100) : v/2 < b9 j := by
  have b := room e
  have lo : 10000 < 2^m*q := by unfold w at e;omega
  have a : 3^r*(15*y) ≤ 51000*(8^r*(2^m*q)) := by
    calc
      _ = 15*q*3^(m+r) := by rw [ey,Nat.pow_add];ring
      _ ≤ 15*q*(3400*2^(m+3*r)) := Nat.mul_le_mul_left _ (scale rate)
      _ = _ := by rw [Nat.pow_add,Nat.pow_mul];ring
  have small : 256*(5*addr y-1) ≤ 15*y := by unfold addr;omega
  have u := Nat.mul_le_mul_left (3^r) small
  rw [mul_left_comm,←eq,mul_left_comm] at u
  have le : 256*(5*v-1) ≤ 51000*(2^m*q) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 8^r)
    rw [mul_left_comm (8^r) 51000]
    exact u.trans a
  omega

def Exit (x : ℕ) := ∃ k q : ℕ, 4*x=2^k*q ∧ 3^k*q%4=3

theorem firstFlag {x : ℕ} (h : x%8=2) : Exit x :=
  ⟨3,x/2,by omega,by norm_num;omega⟩

theorem halfFlag {v : ℕ} (h : v%32=22 ∨ v%64=36) : Exit (v/2) := by
  rcases h with a|a
  · exact ⟨2,v/2,by omega,by norm_num;omega⟩
  exact firstFlag (by omega)

theorem trit {m q y : ℕ} (ey : y=3^m*q) (lo : 1 ≤ m) (hit : y%256=161) :
    addr y%9=5 := by
  obtain ⟨n,rfl⟩ : ∃ n, m=n+1 := ⟨m-1,by omega⟩
  rw [pow_succ',mul_assoc] at ey
  unfold addr
  omega

variable {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
include inv

theorem twice {x : ℕ} (h : Exit x) : Q P (2*x) ↔ Q P x := by
  obtain ⟨k,q,e,g⟩ := h
  rw [B09LoopKernel.edge inv,B09LoopKernel.edge inv,double_label inv,
    show 4*(2*x)=2^(k+1)*q by rw [pow_succ',mul_assoc,←e];omega,
    e,shortcutLabel_two_pow_mul_sub_one inv,shortcutLabel_two_pow_mul_sub_one inv,
    pow_succ',mul_assoc,B09LoopKernel.pair inv g]

theorem direct {j m q y : ℕ} (paid : Paid P (b9 j))
    (e : w j+2=4*(2^m*q)) (ey : y=3^m*q)
    (lo : 1 ≤ m) (cap : m ≤ 16) (hit : y%4096=2209) : Q P (b9 j) := by
  have g : y%256=161 := by omega
  have tri := trit ey lo g
  rw [reduced inv e lo, enter inv ey g, ←twice inv (firstFlag (by unfold addr;omega))]
  exact paid _ (by omega) (Or.inr (Or.inl (by unfold addr at *;omega))) (firstCost e ey cap)

theorem repeated {j m q y r : ℕ} (paid : Paid P (b9 j))
    (e : w j+2=4*(2^m*q)) (ey : y=3^m*q)
    (lo : 1 ≤ m) (hit : y%256=161) (len : 0 < r)
    (rate : 5*m ≤ 12*r+100) (div : 8^r ∣ 5*addr y-1)
    (endpt : step^[r] (addr y)%32=22 ∨ step^[r] (addr y)%64=36) : Q P (b9 j) := by
  have tri := trit ey lo hit
  obtain ⟨h,p,a,eq⟩ := chain inv (x:=addr y) (by omega) (by omega) div
  have dig := a len
  let v := step^[r] (addr y)
  change v%9=2 at dig
  change v%32=22 ∨ v%64=36 at endpt
  have pos : 0 < v/2 := by omega
  rw [reduced inv e lo,enter inv ey hit,h]
  have hv : Q P (v/2) := paid _ pos (by unfold Bottom;omega) (lastCost e ey p eq rate)
  have res := (twice inv (halfFlag endpt)).mpr hv
  rw [show 2*(v/2)=v by omega] at res
  exact res

#print axioms direct
#print axioms repeated
end CollatzConjecture.B09ReturnBudget


namespace CollatzConjecture.B09ReturnExamples
open AdjacentSmoothTransport B09BottomDescent B09ReturnBudget B09ReturnSearch
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem first (i : ℕ) (paid : Paid P (b9 (281+32768*i))) :
    Q P (b9 (281+32768*i)) := by
  apply direct inv (m:=1) (q:=2080139+241864704*i) paid (by unfold w;omega) rfl
    (by decide) (by decide)
  omega

theorem longer (i : ℕ) (paid : Paid P (b9 (2503430169938049+4503599627370496*i))) :
    Q P (b9 (2503430169938049+4503599627370496*i)) := by
  apply repeated inv (m:=27) (q:=275345608787+495338913792*i) (r:=3)
    paid (by unfold w;norm_num;omega) rfl (by decide) (by norm_num;omega)
    (by decide) (by decide)
  · unfold addr
    norm_num
    omega
  · right
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,addr]
    norm_num
    omega

#print axioms first
#print axioms longer
end CollatzConjecture.B09ReturnExamples
