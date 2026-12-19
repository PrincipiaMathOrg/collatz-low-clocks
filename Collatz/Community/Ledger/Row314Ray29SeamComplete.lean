import Collatz.Community.Ledger.CollatzSameClockFirstHit
import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Collatz.Community.Ledger.Row314Ray29Seam

namespace CollatzConjecture.Row314Ray29SeamReduction

open CollatzSequentialRay (ray29)
open CoefficientForms (shortcut)
open CollatzSameClockFirstHit (run)

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, x => oddCount h x + run h x % 2

private theorem step_eq (x : ℕ) : shortcut x = if x%2=0 then x/2 else (3*x+1)/2 := rfl
private theorem next (h x : ℕ) : run (h+1) x = shortcut (run h x) := rfl
private theorem physical_eq (x : ℕ) : shortcutStep x = if Even x then x/2 else (3*x+1)/2 := rfl
private theorem buyer_eq (t : ℕ) : ray29 t = 5004055690642+2972033482752*t := rfl

private theorem run_add (i j x : ℕ) : run (i+j) x=run j (run i x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg shortcut ih

/-- Concatenating two physical words adds their odd counts. -/
theorem oddCount_add (i j x : ℕ) : oddCount (i+j) x = oddCount i x + oddCount j (run i x) := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    rw [Nat.add_succ,oddCount,ih,oddCount,run_add]
    omega

/-- Forward recurrence for word checkers that consume the first letter. -/
theorem oddCount_front (h x : ℕ) : oddCount (h+1) x = x%2 + oddCount h (shortcut x) := by
  rw [Nat.add_comm h 1,oddCount_add]
  change (0+x%2)+oddCount h (shortcut x)=_
  rw [Nat.zero_add]

private theorem iterate_eq (h x : ℕ) : run h x=shortcutStep^[h] x := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [next,ih,Function.iterate_succ_apply']
    simp only [step_eq,physical_eq,Nat.even_iff]

private theorem affine (h x k : ℕ) :
    run h (x+2^h*k)=run h x+shortcutSlope h x*k := by
  rw [iterate_eq,shortcutIterate_add_pow,←iterate_eq]

private theorem power_pos (b : ℕ) : 0<2^b := Nat.pow_pos (by decide)
private theorem power_mono {a b : ℕ} (h : a≤b) (p : ℕ) (hp : 0<p) : p^a ≤ p^b :=
  Nat.pow_le_pow_right hp h

/-- Three simultaneous bounds for the scaled terminal value, with no clock cap.
The last inequality gives an additive error of at most 2^a in the actual endpoint. -/
theorem envelope (h x : ℕ) :
    let a := oddCount h x
    let t := 2^h*run h x
    3^a*x ≤ t ∧ t ≤ 4^a*x ∧ t ≤ 3^a*x+2^h*2^a := by
  induction h with
  | zero =>
    change 3^0*x≤2^0*x ∧ 2^0*x≤4^0*x ∧ 2^0*x≤3^0*x+2^0*2^0
    simp
  | succ h ih =>
    dsimp only at ih ⊢
    obtain ⟨lo,hi,offset⟩ := ih
    let n := run h x
    let a := oddCount h x
    change 3^a*x≤2^h*n at lo
    change 2^h*n≤4^a*x at hi
    change 2^h*n≤3^a*x+2^h*2^a at offset
    have growth : 2^h ≤ 2^h*2^a := Nat.le_mul_of_pos_right _ (power_pos a)
    have len (z : ℕ) : 2^(h+1)*z=2^h*(2*z) := by rw [Nat.pow_succ]; ac_rfl
    by_cases ev : n%2=0
    · have step : 2*shortcut n=n := by rw [step_eq,ite_eq_left ev]; omega
      have bits : oddCount (h+1) x=a := by change a+n%2=a; omega
      rw [bits,next,show run h x=n from rfl,len,step]
      refine ⟨lo,hi,le_trans offset (Nat.add_le_add_left ?_ _)⟩
      exact Nat.mul_le_mul_right _ (power_mono (Nat.le_succ _) 2 (by decide))
    · have step : 2*shortcut n=3*n+1 := by rw [step_eq,ite_eq_right ev]; omega
      have bits : oddCount (h+1) x=a+1 := by change a+n%2=a+1; omega
      have positive : 0<n := by omega
      have enough : 2^h ≤ 2^h*n := Nat.le_mul_of_pos_right _ positive
      rw [bits,next,show run h x=n from rfl,len,step]
      have terminal : 2^h*(3*n+1)=3*(2^h*n)+2^h := by ring
      have lo' : 3^(a+1)*x=3*(3^a*x) := by rw [Nat.pow_succ]; ac_rfl
      have hi' : 4^(a+1)*x=4*(4^a*x) := by rw [Nat.pow_succ]; ac_rfl
      have err' : 2^(h+1)*2^(a+1)=4*(2^h*2^a) := by rw [Nat.pow_succ,Nat.pow_succ]; ring
      rw [terminal,lo',hi',err']
      clear terminal step bits lo' hi' err' ev len
      constructor
      · exact le_trans (Nat.mul_le_mul_left 3 lo) (Nat.le_add_right _ _)
      · constructor <;> omega

def lowerHead (s : ℕ) := 1426592066453+3^25*s
def upperHead (s : ℕ) := 1956916415+3^19*s
def unit (m : ℕ) := 36609460927+21743271936*m

set_option maxRecDepth 5000 in
private theorem base :
    run 24 5004055690642 = 1426592066453 ∧ shortcutSlope 24 5004055690642=3^14 ∧
    run 24 45036501215777 = 1956916415 ∧ shortcutSlope 24 45036501215777=3^6 := by
  decide +kernel

theorem heads (s : ℕ) : run 24 (ray29 s)=lowerHead s ∧ run 24 (9*ray29 s-1)=upperHead s := by
  have lower_eq : ray29 s=5004055690642+2^24*(3^11*s) := by rw [buyer_eq]; ring
  have upper_eq : 9*ray29 s-1=45036501215777+2^24*(3^13*s) := by rw [lower_eq]; omega
  constructor
  · rw [lower_eq,affine,base.1,base.2.1]; unfold lowerHead; ring
  · rw [upper_eq,affine,base.2.2.1,base.2.2.2]; unfold upperHead; ring

private theorem twice_main (h m x : ℕ) (eqn : run h x=unit m) (lim : oddCount h x≤33) :
    2^h*unit m < 2*(3^(oddCount h x)*x) := by
  obtain ⟨_,_,offset⟩ := envelope h x
  rw [eqn] at offset
  have small := power_mono lim 2 (by decide)
  have err : 2*(2^(oddCount h x))<unit m := by unfold unit; omega
  have twice := Nat.mul_lt_mul_of_pos_left err (power_pos h)
  rw [show 2^h*(2*2^(oddCount h x))=2*(2^h*2^(oddCount h x)) by ac_rfl] at twice
  omega

private theorem even_bound : ∀ a : Fin 23,
    3^a.val*3^25 ≤ 2^(a.val+19)*21743271936 := by decide +kernel

/-- All-clock reduction on the literal sections. The strict index inequality is
used only for the strict slope gain and the clock bound. -/
theorem section_reduction (s m h : ℕ) (prior : s < m)
    (left : run h (lowerHead s)=unit m) (right : run h (upperHead s)=unit m)
    (limit : oddCount h (lowerHead s)≤22) :
    let a := oddCount h (lowerHead s)
    let b := oddCount h (upperHead s)
    b=a+6 ∧ 2^h*21743271936<3^a*3^25 ∧ h≤a+18 ∧ h≤40 := by
  let a := oddCount h (lowerHead s)
  let b := oddCount h (upperHead s)
  change b=a+6 ∧ 2^h*21743271936<3^a*3^25 ∧ h≤a+18 ∧ h≤40
  change a≤22 at limit
  obtain ⟨lo,hi,offset⟩ := envelope h (lowerHead s)
  obtain ⟨up,_,_⟩ := envelope h (upperHead s)
  rw [left] at lo hi offset
  rw [right] at up
  change 3^a*lowerHead s ≤ 2^h*unit m at lo
  change 2^h*unit m ≤ 4^a*lowerHead s at hi
  change 2^h*unit m ≤ 3^a*lowerHead s+2^h*2^a at offset
  change 3^b*upperHead s ≤ 2^h*unit m at up
  have blim : b≤33 := by
    by_contra! bad
    have small := Nat.mul_le_mul_right (lowerHead s) (power_mono limit 4 (by decide))
    have large := Nat.mul_le_mul_right (upperHead s) (power_mono (show 34≤b by omega) 3 (by decide))
    have gap : 4^22*lowerHead s < 3^34*upperHead s := by unfold lowerHead upperHead; omega
    omega
  have twiceL := twice_main h m (lowerHead s) left (by omega : a≤33)
  have twiceU := twice_main h m (upperHead s) right blim
  change 2^h*unit m<2*(3^a*lowerHead s) at twiceL
  change 2^h*unit m<2*(3^b*upperHead s) at twiceU
  have balance : b=a+6 := by
    by_contra! diff
    rcases (show b≤a+5 ∨ a+7≤b by omega) with low | high
    · have uBound := Nat.mul_le_mul_right (upperHead s) (power_mono low 3 (by decide))
      have scaled := Nat.mul_lt_mul_of_pos_left
        (show 486*upperHead s<lowerHead s by unfold lowerHead upperHead; omega)
        (Nat.pow_pos (by decide : 0<3) (n := a))
      have id : 3^a*(486*upperHead s)=2*(3^(a+5)*upperHead s) := by rw [Nat.pow_add]; ring
      rw [id] at scaled
      omega
    · have uBound := Nat.mul_le_mul_right (upperHead s) (power_mono high 3 (by decide))
      have scaled := Nat.mul_lt_mul_of_pos_left
        (show 2*lowerHead s<2187*upperHead s by unfold lowerHead upperHead; omega)
        (Nat.pow_pos (by decide : 0<3) (n := a))
      have id : 3^a*(2187*upperHead s)=3^(a+7)*upperHead s := by rw [Nat.pow_add]; ring
      rw [id,show 3^a*(2*lowerHead s)=2*(3^a*lowerHead s) by ac_rfl] at scaled
      omega
  have gain : 2^h*21743271936<3^a*3^25 := by
    by_contra! bad
    have sh : lowerHead s≤3^25*(m+1) := by unfold lowerHead; omega
    have slope := calc
      3^a * lowerHead s ≤ 3^a*(3^25*(m+1)) := Nat.mul_le_mul_left _ sh
      _ = (3^a*3^25)*(m+1) := by ac_rfl
      _ ≤ (2^h*21743271936)*(m+1) := Nat.mul_le_mul_right _ bad
      _ = 2^h*(21743271936*(m+1)) := by ac_rfl
    have tiny := power_mono limit 2 (by decide)
    have gap : 21743271936*(m+1)+2^a<unit m := by unfold unit; omega
    have strict := Nat.mul_lt_mul_of_pos_left gap (power_pos h)
    rw [Nat.mul_add] at strict
    omega
  have short : h≤a+18 := by
    by_contra! long
    have bound := even_bound ⟨a,by omega⟩
    change 3^a*3^25 ≤ 2^(a+19)*21743271936 at bound
    have := Nat.mul_le_mul_right 21743271936 (power_mono (show a+19≤h by omega) 2 (by decide))
    omega
  exact ⟨balance,gain,short,by omega⟩

/-- The physical version quantifies over every earlier buyer and every clock
after 24, including possible isolated numerical contacts. -/
theorem physical (s m h : ℕ) (prior : s < m)
    (left : run (24+h) (ray29 s)=unit m)
    (right : run (24+h) (9*ray29 s-1)=unit m)
    (limit : oddCount h (run 24 (ray29 s))≤22) :
    let a := oddCount h (run 24 (ray29 s))
    let b := oddCount h (run 24 (9*ray29 s-1))
    b=a+6 ∧ 2^h*21743271936<3^a*3^25 ∧ h≤a+18 ∧ h≤40 := by
  obtain ⟨x,v⟩ := heads s
  rw [run_add,x] at left
  rw [run_add,v] at right
  rw [x] at limit
  rw [x,v]
  exact section_reduction s m h prior left right limit

private def separate (h : ℕ) : Bool := decide (
    (run h 5004055690642 < run h 45036501215777 ∧
      shortcutSlope h 5004055690642*3^11 ≤ shortcutSlope h 45036501215777*3^13) ∨
    (run h 45036501215777 < run h 5004055690642 ∧
      shortcutSlope h 45036501215777*3^13 ≤ shortcutSlope h 5004055690642*3^11))

set_option maxRecDepth 5000 in
private theorem prefix_table : ∀ h : Fin 24, separate h.val=true := by decide +kernel

/-- There is no synchronous meeting before clock 24, even at an isolated index. -/
theorem before_section (t h : ℕ) (early : h<24) :
    run h (ray29 t)≠run h (9*ray29 t-1) := by
  let j := 2^(24-h)*t
  have split : 2^24=2^h*2^(24-h) := by rw [←Nat.pow_add]; congr 1; omega
  have spec (n p : ℕ) : run h (n+2^24*(p*t))=run h n+(shortcutSlope h n*p)*j := by
    have eqn : 2^24*(p*t)=2^h*(p*j) := by unfold j; rw [split]; ac_rfl
    rw [eqn,affine,Nat.mul_assoc]
  have lx : ray29 t=5004055690642+2^24*(3^11*t) := by rw [buyer_eq]; ring
  have ux : 9*ray29 t-1=45036501215777+2^24*(3^13*t) := by rw [lx]; omega
  rw [ux,lx,spec,spec]
  have checked : separate h=true := prefix_table ⟨h,early⟩
  have table := of_decide_eq_true checked
  rcases table with ⟨v,rate⟩ | ⟨v,rate⟩ <;>
    have scaled := Nat.mul_le_mul_right j rate <;> omega

/-- Global time version, including the exclusion of all 24 shorter physical clocks. -/
theorem all_clocks (s m t : ℕ) (prior : s < m)
    (left : run t (ray29 s)=unit m) (right : run t (9*ray29 s-1)=unit m)
    (limit : oddCount (t-24) (run 24 (ray29 s))≤22) :
    let a := oddCount (t-24) (run 24 (ray29 s))
    let b := oddCount (t-24) (run 24 (9*ray29 s-1))
    24≤t ∧ b=a+6 ∧ 2^(t-24)*21743271936<3^a*3^25 ∧ t-24≤a+18 ∧ t≤64 := by
  have late : 24≤t := by
    by_contra! short
    exact before_section s t short (left.trans right.symm)
  have eqn : 24+(t-24)=t := by omega
  obtain ⟨bal,gain,evens,clock⟩ := physical s m (t-24) prior (by rwa [eqn]) (by rwa [eqn]) limit
  exact ⟨late,bal,gain,evens,by omega⟩

end CollatzConjecture.Row314Ray29SeamReduction

namespace CollatzConjecture.Row314SeamWordSemantics

open CoefficientForms (shortcut)
open CollatzSameClockFirstHit (run)
open Row314Ray29SeamReduction (oddCount oddCount_front)

abbrev Box := Option (ℤ × ℤ)
abbrev Env := ℕ → ℕ → ℕ → Box

def nextResidue (r bit : ℕ) := ((3^bit*r+bit)*41)%81

def inside (box : Box) (z : ℤ) : Prop :=
  match box with
  | none => False
  | some (lo,hi) => lo≤z ∧ z≤hi

def fits (parent child : Box) (inc : ℤ) : Bool :=
  match child,parent with
  | none,_ => true
  | some _,none => false
  | some (a,b),some (c,d) => decide (c ≤ inc+2*a ∧ inc+2*b≤d)

structure Valid (E : Env) : Prop where
  base : inside (E 0 0 34) 0
  even : ∀ o e r : ℕ, o≤28 → e<18 → r<81 →
    fits (E o (e+1) r) (E o e (nextResidue r 0)) ((3:ℤ)^o) = true
  odd : ∀ o e r : ℕ, o<28 → e≤18 → r<81 →
    fits (E (o+1) e r) (E o e (nextResidue r 1)) 0 = true

def possible (left right : Box) (p : ℤ) : Bool :=
  match left,right with
  | some (a,b),some (c,d) => decide (c-b≤p ∧ p≤d-a)
  | _,_ => false

def highBit (p : ℤ) (b : ℕ) : ℕ := ((p+b)%2).toNat

def nextDifference (o u b c : ℕ) (p : ℤ) : ℤ :=
  (p+(3:ℤ)^o*((1:ℤ)-b)-(3:ℤ)^u*((1:ℤ)-c))/2

def walk (E : Env) : (fuel o e u f : ℕ) → ℤ → ℕ → ℕ → List ℕ
  | 0,o,e,u,f,p,x,v =>
    if o=0 ∧ e=0 ∧ u=0 ∧ f=0 ∧ p=0 ∧ x=34 ∧ v=34 then [0] else []
  | n+1,o,e,u,f,p,x,v =>
    if possible (E o e x) (E u f v) p then
      let branch (b : ℕ) :=
        let c := highBit p b
        if b≤o ∧ 1-b≤e ∧ c≤u ∧ 1-c≤f then
          (walk E n (o-b) (e-(1-b)) (u-c) (f-(1-c)) (nextDifference o u b c p)
            (nextResidue x b) (nextResidue v c)).map (fun m => b+2*m)
        else []
      branch 0 ++ branch 1
    else []

def words (E : Env) (o e u f : ℕ) (p : ℤ) (x v : ℕ) : List ℕ :=
  walk E (o+e) o e u f p x v

/-- The integer represented by the physical parity word, with the first bit at position zero. -/
def mask : ℕ → ℕ → ℕ
  | 0,_ => 0
  | h+1,x => x%2+2*mask h (shortcut x)

def offset (o h x z : ℕ) : ℤ := (2:ℤ)^h*((z:ℤ)+1)-(3:ℤ)^o*((x:ℤ)+1)
def difference (o u x v : ℕ) : ℤ := (3:ℤ)^o*((x:ℤ)+1)-(3:ℤ)^u*((v:ℤ)+1)

private theorem step_eq (x : ℕ) : shortcut x=if x%2=0 then x/2 else (3*x+1)/2 := rfl
private theorem run_front (h x : ℕ) : run (h+1) x=run h (shortcut x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem bits (x : ℕ) : x%2=0 ∨ x%2=1 := by omega

private theorem twice (x : ℕ) : 2*shortcut x=3^(x%2)*x+x%2 := by
  rcases bits x with ev | od
  · rw [step_eq,ite_eq_left ev,ev]; omega
  · rw [step_eq,ite_eq_right (by omega),od]; omega

theorem next_residue (x : ℕ) : (shortcut x)%81=nextResidue (x%81) (x%2) := by
  have md : Nat.ModEq 81 x (x%81) := by simp [Nat.ModEq]
  have word := ((md.mul_left (3^(x%2))).add_right (x%2)).mul_right 41
  calc
    (shortcut x)%81 = (2*shortcut x*41)%81 := by
      rw [show 2*shortcut x*41=shortcut x+81*shortcut x by ring]; simp
    _ = _ := by rw [twice]; exact word

private theorem weighted (o x : ℕ) (legal : x%2≤o) :
    2*((3:ℤ)^(o-x%2)*((shortcut x:ℤ)+1)) =
      (3:ℤ)^o*((x:ℤ)+1)+(3:ℤ)^o*(1-((x%2 : ℕ):ℤ)) := by
  have step : 2*(shortcut x:ℤ) = (3:ℤ)^(x%2)*(x:ℤ)+((x%2 : ℕ):ℤ) := by
    exact_mod_cast twice x
  rcases bits x with ev | od
  · rw [ev] at step ⊢
    simp only [Nat.sub_zero, Nat.cast_zero,pow_zero,one_mul,add_zero,sub_zero,mul_one] at step ⊢
    linear_combination (3:ℤ)^o*step
  · rw [od] at legal step ⊢
    obtain ⟨k,ok⟩ : ∃ k,o=k+1 := ⟨o-1,by omega⟩
    rw [ok,Nat.add_sub_cancel, pow_succ]
    simp only [pow_one,Nat.cast_one,sub_self,mul_zero,add_zero] at step ⊢
    linear_combination (3:ℤ)^k*step

theorem offset_step (o h x z : ℕ) (legal : x%2≤o) :
    offset o (h+1) x z = (3:ℤ)^o*(1-((x%2:ℕ):ℤ))+2*offset (o-x%2) h (shortcut x) z := by
  unfold offset
  rw [pow_succ]
  linear_combination weighted o x legal

private theorem powerOdd (o : ℕ) : ∃ k:ℤ, (3:ℤ)^o=2*k+1 := by
  induction o with
  | zero => exact ⟨0,rfl⟩
  | succ o ih => obtain ⟨k,h⟩ := ih; exact ⟨3*k+1,by rw [pow_succ,h]; ring⟩

theorem high_actual (o u x v : ℕ) : highBit (difference o u x v) (x%2) = v%2 := by
  obtain ⟨k,hk⟩ := powerOdd o
  obtain ⟨l,hl⟩ := powerOdd u
  have eqn : difference o u x v+((x%2:ℕ):ℤ) =
      (x:ℤ)-v+((x%2:ℕ):ℤ)+2*(k*((x:ℤ)+1)-l*((v:ℤ)+1)) := by
    unfold difference; rw [hk,hl]; ring
  unfold highBit
  rw [eqn]
  omega

theorem difference_step (o u x v : ℕ) (l : x%2≤o) (r : v%2≤u) :
    nextDifference o u (x%2) (v%2) (difference o u x v) =
      difference (o-x%2) (u-v%2) (shortcut x) (shortcut v) := by
  have left := weighted o x l
  have right := weighted u v r
  unfold nextDifference difference
  have eqn :
      (3:ℤ)^o*((x:ℤ)+1)-(3:ℤ)^u*((v:ℤ)+1)+(3:ℤ)^o*(1-((x%2:ℕ):ℤ))-
        (3:ℤ)^u*(1-((v%2:ℕ):ℤ)) =
      ((3:ℤ)^(o-x%2)*((shortcut x:ℤ)+1)-(3:ℤ)^(u-v%2)*((shortcut v:ℤ)+1))*2 := by
    linear_combination -left+right
  rw [eqn]
  omega

private theorem count_le (h x : ℕ) : oddCount h x≤h := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [oddCount_front]; have := ih (shortcut x); omega

private theorem budgets {h o e x : ℕ} (total : o+e=h+1) (count : oddCount (h+1) x=o) :
    x%2≤o ∧ 1-x%2≤e ∧ (o-x%2)+(e-(1-x%2))=h ∧ oddCount h (shortcut x)=o-x%2 := by
  rw [oddCount_front] at count
  have := count_le h (shortcut x)
  omega

private theorem keeps {parent child : Box} {inc a : ℤ} (good : fits parent child inc=true)
    (ok : inside child a) : inside parent (inc+2*a) := by
  cases child with
  | none => contradiction
  | some i =>
    cases parent with
    | none => contradiction
    | some j =>
      have good' : j.1 ≤ inc+2*i.1 ∧ inc+2*i.2≤j.2 := of_decide_eq_true good
      change i.1≤a ∧ a ≤ i.2 at ok
      change j.1 ≤ inc+2*a ∧ inc+2*a≤j.2
      omega

theorem envelope_sound {E : Env} (valid : Valid E) (h o e x z : ℕ)
    (total : o+e=h) (ocap : o≤28) (ecap : e≤18)
    (count : oddCount h x=o) (endpoint : run h x=z) (residue : z%81=34) :
    inside (E o e (x%81)) (offset o h x z) := by
  induction h generalizing o e x with
  | zero =>
    obtain rfl : o=0 := by omega
    obtain rfl : e=0 := by omega
    change x=z at endpoint
    subst x
    simpa [residue,offset] using valid.base
  | succ h ih =>
    obtain ⟨legal,room,sum,childCount⟩ := budgets total count
    rw [run_front] at endpoint
    have child := ih (o-x%2) (e-(1-x%2)) (shortcut x) sum (by omega) (by omega) childCount endpoint
    rw [next_residue] at child
    rw [offset_step o h x z legal]
    rcases bits x with ev | od
    · rw [ev] at child ⊢
      cases e with
      | zero => omega
      | succ e =>
        simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, mul_one, Nat.add_sub_cancel] at child ⊢
        exact keeps (valid.even o e (x%81) ocap (by omega) (by omega)) child
    · rw [od] at child ⊢
      cases o with
      | zero => omega
      | succ o =>
        simp only [Nat.sub_self,Nat.sub_zero,Nat.add_sub_cancel,Nat.cast_one,sub_self,mul_zero] at child ⊢
        exact keeps (valid.odd o e (x%81) (by omega) ecap (by omega)) child

theorem possible_sound {E : Env} (valid : Valid E) (h o e u f x v z : ℕ)
    (ltot : o+e=h) (rtot : u+f=h) (ocap : o≤28) (ecap : e≤18)
    (ucap : u≤28) (fcap : f≤18) (lc : oddCount h x=o) (rc : oddCount h v=u)
    (lx : run h x=z) (rx : run h v=z) (res : z%81=34) :
    possible (E o e (x%81)) (E u f (v%81)) (difference o u x v)=true := by
  have l := envelope_sound valid h o e x z ltot ocap ecap lc lx res
  have r := envelope_sound valid h u f v z rtot ucap fcap rc rx res
  have eqn : difference o u x v=offset u h v z-offset o h x z := by unfold difference offset; ring
  cases lbox : E o e (x%81) with
  | none => rw [lbox] at l; contradiction
  | some yi =>
    cases rbox : E u f (v%81) with
    | none => rw [rbox] at r; contradiction
    | some zi =>
      rw [lbox] at l
      rw [rbox] at r
      change yi.1≤offset o h x z ∧ offset o h x z≤yi.2 at l
      change zi.1≤offset u h v z ∧ offset u h v z≤zi.2 at r
      apply decide_eq_true
      omega

private theorem chosen {E : Env} {h o e u f b m : ℕ} {p : ℤ} {x v : ℕ}
    (bit : b=0 ∨ b=1) (ok : possible (E o e x) (E u f v) p=true)
    (room : b≤o ∧ 1-b≤e ∧ highBit p b≤u ∧ 1-highBit p b≤f)
    (member : m ∈ walk E h (o-b) (e-(1-b)) (u-highBit p b) (f-(1-highBit p b))
      (nextDifference o u b (highBit p b) p) (nextResidue x b) (nextResidue v (highBit p b))) :
    b+2*m ∈ walk E (h+1) o e u f p x v := by
  rw [walk,ite_eq_left ok,List.mem_append]
  rcases bit with rfl | rfl
  · left
    dsimp only
    rw [ite_eq_left room,List.mem_map]
    exact ⟨m,member,rfl⟩
  · right
    dsimp only
    rw [ite_eq_left room,List.mem_map]
    exact ⟨m,member,rfl⟩

private theorem walk_sound {E : Env} (valid : Valid E) (h o e u f x v z : ℕ)
    (ltot : o+e=h) (rtot : u+f=h) (ocap : o≤28) (ecap : e≤18)
    (ucap : u≤28) (fcap : f≤18) (lc : oddCount h x=o) (rc : oddCount h v=u)
    (lx : run h x=z) (rx : run h v=z) (res : z%81=34) :
    mask h x ∈ walk E h o e u f (difference o u x v) (x%81) (v%81) := by
  induction h generalizing o e u f x v with
  | zero =>
    obtain rfl : o=0 := by omega
    obtain rfl : e=0 := by omega
    obtain rfl : u=0 := by omega
    obtain rfl : f=0 := by omega
    change x=z at lx
    change v=z at rx
    subst x
    subst v
    simp [walk,mask,difference,res]
  | succ h ih =>
    have viable := possible_sound valid (h+1) o e u f x v z ltot rtot ocap ecap ucap fcap lc rc lx rx res
    obtain ⟨lodd,leven,lsize,lcount⟩ := budgets ltot lc
    obtain ⟨rodd,reven,rsize,rcount⟩ := budgets rtot rc
    rw [run_front] at lx rx
    have child := ih (o-x%2) (e-(1-x%2)) (u-v%2) (f-(1-v%2)) (shortcut x) (shortcut v)
      lsize rsize (by omega) (by omega) (by omega) (by omega) lcount rcount lx rx
    rw [mask]
    apply chosen (bits x) viable
    · rw [high_actual]
      exact ⟨lodd,leven,rodd,reven⟩
    · rw [high_actual,difference_step o u x v lodd rodd,←next_residue,←next_residue]
      exact child

/-- Every actual pair with the stated budgets, common endpoint and terminal trit
address occurs in the enumerated lower-word list. The envelope may overestimate. -/
theorem words_sound {E : Env} (valid : Valid E) (h o e u f x v z : ℕ)
    (ltot : o+e=h) (rtot : u+f=h) (ocap : o≤28) (ecap : e≤18)
    (ucap : u≤28) (fcap : f≤18) (lc : oddCount h x=o) (rc : oddCount h v=u)
    (lx : run h x=z) (rx : run h v=z) (res : z%81=34) :
    mask h x ∈ words E o e u f (difference o u x v) (x%81) (v%81) := by
  unfold words
  rw [ltot]
  exact walk_sound valid h o e u f x v z ltot rtot ocap ecap ucap fcap lc rc lx rx res

open Row314Ray29SeamReduction (lowerHead upperHead unit)

/-- The physical specialization gives the exact root arguments of the finite enumeration.
Here e is the number of lower evens after clock 24. -/
theorem ray_words {E : Env} (valid : Valid E) (s m h : ℕ) (earlier : s < m)
    (lowerMeet : run h (lowerHead s)=unit m) (upperMeet : run h (upperHead s)=unit m)
    (cap : oddCount h (lowerHead s)≤22) :
    let a := oddCount h (lowerHead s)
    let e := h-a
    6≤e ∧ e≤18 ∧ 2^(a+e)*21743271936<3^a*3^25 ∧
      mask h (lowerHead s) ∈ words E a e (a+6) (e-6) (-810*(3:ℤ)^a) 80 74 := by
  let a := oddCount h (lowerHead s)
  let e := h-a
  change 6≤e ∧ e≤18 ∧ 2^(a+e)*21743271936<3^a*3^25 ∧ _
  obtain ⟨upperCount,gain,evens,_⟩ :=
    Row314Ray29SeamReduction.section_reduction s m h earlier lowerMeet upperMeet cap
  change oddCount h (upperHead s)=a+6 at upperCount
  change 2^h*21743271936<3^a*3^25 at gain
  change h≤a+18 at evens
  change a≤22 at cap
  have roomU := count_le h (upperHead s)
  rw [upperCount] at roomU
  have sum : a+e=h := by dsimp [e]; omega
  have six : 6≤e := by omega
  have small : e≤18 := by omega
  refine ⟨six,small,by rwa [sum],?_⟩
  have modX : lowerHead s%81=80 := by unfold lowerHead; omega
  have modV : upperHead s%81=74 := by unfold upperHead; omega
  have modY : unit m%81=34 := by unfold unit; omega
  have p : difference a (a+6) (lowerHead s) (upperHead s) = -810*(3:ℤ)^a := by
    unfold difference lowerHead upperHead
    rw [pow_add]
    push_cast
    ring
  have actual := words_sound valid h a e (a+6) (e-6) (lowerHead s) (upperHead s) (unit m)
    sum (by omega) (by omega) small (by omega) (by omega) rfl upperCount lowerMeet upperMeet modY
  rwa [p,modX,modV] at actual

end CollatzConjecture.Row314SeamWordSemantics

namespace CollatzConjecture.Row314SeamEnvelope

open Row314SeamWordSemantics (Box Env Valid fits inside nextResidue)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

-- For each odd count and even count we pack the reduced residue classes into a natural number.
-- The Python replay independently checks every decoded interval against the full 81-residue recurrence.
private def data0 : Array Nat := #[
  0x100000000000000000,
  0x600000000000000000000000000000000000000000000000000000000000000000000,
  0x700000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x780000000000000000000000000000000000000000000000000000000000,
  0x1f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x1ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x7ffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
]

private def data1 : Array Nat := #[
  0,
  0x23000000000000000000000000000000000000,
  0x3a00000000000000000000000,
  0x38f452000000000000000000000000000000000000000000000000000000,
  0x3e800004a980000000000000000000000000000000,
  0x3e3f41420000000000004d4e000000000000000000000000000000000000000000000000000000000000000000000000,
  0x3fa00000042a1800000000000000000000000000000004ea780000000000000000000000000000000000000000,
  0x4f53e00000000000000000000000003f8ff405020000000000000004350e00000000000000000000000000000000000,
  0xffa0000000102a060000000000000000000000000000000000000010ea1e00000000000000000000004fa9f80000000000000000000000000000000000000000000000000,
  0x3fe3ff4014020000000000004fd4fe40d40e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043d43e000000,
  0x3ffa000000000402a018000000000000000000000000000000004fea7f800000040ea078000000000000000000000000010fa87e0000000000000,
  0x4ff53fe00000000000000000000040f503e000000000000000000000000000000000003ff8fff40050020000000000000043f50fe403500e000000000000000000000,
  0xfffa00000000001002a0060000000000000000000000000000004ffa9ff90fea1fe0000000100ea01e00000000000000000000000000000040fa81f80000000,
  0x4ffd4ffe0000000043fd43fe000000000000000000000000403d403e00000000000000000000000000000000000000003ffe3fff40014002000000000000000040fd40fe400d400e00000000,
  0x100fa807e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffe8000000000001000a80064ffea7ff8000000000000000000000000043fea1ff903fa81fe000000001003a801e00000000000000000,
  0x3fff8ffff400050002000000000000000000403f500fe40035000e0000000004fff53ffe00000000000000000000000000000000000000000000000000000000000000043ff50ffe00000000040ff503fe000000000000000000000000000400f5003e000000000000000000000000000000000000,
  0x3fffe800000000000004000a800190ffea1ffe0000000000000000000000000000103fea07fe403fa807f80000000004003a8007800000000000000000000000000004fffa9fff9003ea007e0000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x4003d4003e000000000000000000000000000000000000000000000000003fffe3ffff40001400024fffd4fffe0000000000400fd400fe4000d4000e000000000043ffd43ffe000000000000000000000000000000000000000000000000000000000000000000000040ffd40ffe0000000000403fd403fe000000000000000000000000000000,
  0x10fffa87ffe4003ea001f800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffffa00000000000000040002a0001903ffa81ffe4fffea7fff800000000000000000000100ffa807fe400fea007f800000000004000ea000780000000000000000000000000000000
]

private def data2 : Array Nat := #[
  0,
  0,
  0,
  0,
  0x1f0fc0000000000000000000000000000000,
  0x1f07d214860000000000000000000000000,
  0x2024088510b22645000000,
  0x20220320b20c00000021d21e00000022f230000000000000,
  0x886444000000000000020690388ce46820f9080000000000000087443b,
  0x235c8d8223c890211c848000000000000000000000206881b208c82421f487e,
  0x236e46e00000000224e44a081e903e212e42608278fff21f443ec8819104,
  0x20832084000000002137213823771ffd20a720060000000021fd21fe22572258220f207b,
  0x82ae40142087904400000000021fd10fec88064404213b909e0896e44b8237b90008884e400b,
  0x2203c881020adc8030213dc84f82089c8228225dc8978200088003237dc800c21ff481fb2215c801e,
  0x897b912f82204e440a080069000e20aee401a08dfb9002021ff4427e08801903fe208ae400ec885b90044,
  0x237f720048225f7225f821ffd213f822057207fb2200f2001b2002320024208b72007e20af7200d82217720090,
  0x8804e4003e237fb9002608009e3ffff225fb9003ec87ff44010422001909fe082bee401b82205b903ff8885ee40128,
  0x21fff48007b22015c8008422003c84ff8237fdc8013820afdc7fffd207fe8800062205dc82004225fdc801fe2217dc80258,
  0x87ffd10000222000640002c81ffe90001422016e4004408817b90401022004e400fec897fb900404237fee4009e0885fb9004b8
]

private def data3 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0x10a10b,
  0x10a085445e230,
  0x110c444117845f11e447a,
  0x46b888711422288486881b,
  0x11ae115e11c9103512351050,
  0x475a208411bb87ff4490a20ba,
  0x11c24401411dd44122124943ff9,
  0x47828802711c5a2010849328800c,
  0x11c751009e11e2510017124e510032,
  0x478ca2004811c82880558493ca2007e,
  0x11c8944008f11e394400aa124f9440116,
  0x478f288007b11c8ca2004e0493f28801f5,
  0x11c8e51000f511e3e5100110124fe510026f,
  0x478fca20000311c8f28800810493fca20021f
]

private def data4 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860887,
  0x235c110d,
  0x8eb4226a,
  0x23d584107,
  0x8fa708027,
  0x23f3e1004d,
  0x8fe3c200ea,
  0x23fb784008f,
  0x8ff2f08011d,
  0x23fd5e1000f5,
  0x8ff6bc2001e9,
  0x23fdd78400005
]

private def data5 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x4430110d,
  0x11ae02219,
  0x47ab044d3,
  0x120920820d,
  0x486141004d,
  0x121fe820099,
  0x488ed0401d3,
  0x12259a08011d,
  0x489a34100239,
  0x12270682001e9,
  0x489d0d04003d1,
  0x122761a0800009
]

private def data6 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x221802219,
  0x8e1204431,
  0x243ac089a5,
  0x9257810419,
  0x24c37020099,
  0x9368e040131,
  0x24e59c0803a5,
  0x93ad38100239,
  0x24ee270200471,
  0x93be4e04003d1,
  0x24f049c08007a1,
  0x93c29381000011
]

private def data7 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x110c004431,
  0x4875808861,
  0x12a61011349,
  0x4ba9a020831,
  0x130c94040131,
  0x4c76a8080261,
  0x1326350100749,
  0x4ca9ea0200471,
  0x132c9d404008e1,
  0x4cb6ba808007a1,
  0x132e37501000f41,
  0x4cb9eea02000021
]

private def data8 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860008861,
  0x254c20110c1,
  0x9b98c022691,
  0x27b338041061,
  0xa066f0080261,
  0x284cfe01004c1,
  0xa19a7c0200e91,
  0x28736f804008e1,
  0xa1e75f008011c1,
  0x287d0be01000f41,
  0xa1fa97c02001e81,
  0x287f72f804000041
]

private def data9 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x443000110c1,
  0x137318022181,
  0x529a90044d21,
  0x15406a00820c1,
  0x56353401004c1,
  0x15b3be80200981,
  0x571bdd00401d21,
  0x15d093a008011c1,
  0x575587401002381,
  0x15d7c8e802001e81,
  0x5763f1d004003d01,
  0x15d9963a008000081
]

private def data10 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x221800022181,
  0xa53520044301,
  0x2ce7ec0089a41,
  0xbad4f80104181,
  0x2f9be700200981,
  0xc03cee00401301,
  0x3048e5c00803a41,
  0xc196eb801002381,
  0x3074257002004701,
  0xc1ed6ae004003d01,
  0x307ef55c008007a01,
  0xc2030ab8010000101
]

private def data11 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x110c000044301,
  0x59cfd80088601,
  0x1927f100113481,
  0x6a07ba00208301,
  0x1b2eed400401301,
  0x6e15b2800802601,
  0x1bb0ac5001007481,
  0x6f1930a002004701,
  0x1bd11c14004008e01,
  0x6f5a1028008007a01,
  0x1bd93805001000f401,
  0x6f6a480a0020000201
]

private def data12 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860000088601,
  0x324fe200110c01,
  0xe9af4c00226901,
  0x3e79cb800410601,
  0x102031f000802601,
  0x418445e001004c01,
  0x1081813c00200e901,
  0x4246e478004008e01,
  0x1099d50f0008011c01,
  0x42778c1e001000f401,
  0x109fea03c002001e801,
  0x4283b60780040000401
]

private def data13 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x44300000110c01,
  0x1d35e9800221801,
  0x8d2b7900044d201,
  0x265558a000820c01,
  0x9f6a574001004c01,
  0x289d3468002009801,
  0xa3fa0ed000401d201,
  0x292f2b5a0008011c01,
  0xa51dfcb40010023801,
  0x2953a9168002001e801,
  0xa566f82d0004003d001,
  0x295cc885a00080000801
]

private def data14 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x221800000221801,
  0x11a56f2000443001,
  0x58d49ac00089a401,
  0x187d0278001041801,
  0x6683c170002009801,
  0x1a32e74e0004013001,
  0x69ef8b1c000803a401,
  0x1aa0608380010023801,
  0x6aca7d8700020047001,
  0x1abbbed0e0004003d001,
  0x6b013a21c0008007a001,
  0x1ac296643800100001001
]

private def data15 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x110c000000443001,
  0xb1a9358000886001,
  0x3a197410001134801,
  0x103c41da0002083001,
  0x445cd1140004013001,
  0x1184ad7a80008026001,
  0x46eda85500010074801,
  0x11d6c862a00020047001,
  0x4791de2540004008e001,
  0x11eb4f1ca80008007a001,
  0x47baeb9950001000f4001,
  0x11f070cb2a000200002001
]

private def data16 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860000000886001,
  0x7432e82000110c001,
  0x2750170c0002269001,
  0xb1c716380004106001,
  0x2f029ccf00008026001,
  0xc12c21be0001004c001,
  0x30ef3e3fc000200e9001,
  0xc505649f80004008e001,
  0x316a669bf00008011c001,
  0xc5fbb557e0001000f4001,
  0x318930b2fc0002001e8001,
  0xc6394985f8000400004001
]

private def data17 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x4430000000110c001,
  0x4ea02e180002218001,
  0x1b5a9149000044d2001,
  0x7ccf50aa0000820c001,
  0x2120759b40001004c001,
  0x885b194e800020098001,
  0x2291eeafd0000401d2001,
  0x8b3e0b77a00008011c001,
  0x22ee4cf4f4000100238001,
  0x8bf6c801e80002001e8001,
  0x230564863d00004003d0001,
  0x8c24f7247a0000800008001
]

private def data18 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x221800000002218001,
  0x36b5229200004430001,
  0x13732cf6c000089a4001,
  0x59587c7f800010418001,
  0x17c798347000020098001,
  0x620152fae000040130001,
  0x18dcb303dc0000803a4001,
  0x642b8899b8000100238001,
  0x1921f9b7b70000200470001,
  0x64b616016e00004003d0001,
  0x19334b64adc00008007a0001,
  0x64d8b95b5b80001000010001
]

private def data19 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x110c000000004430001,
  0x26e659ed800008860001,
  0xe0e01b91000011348001,
  0x40e0dd5fa000020830001,
  0x114d522754000040130001,
  0x475f7e3c28000080260001,
  0x121d2642e50000100748001,
  0x48ff26734a0000200470001,
  0x12511b49c9400004008e0001,
  0x4967108112800008007a0001,
  0x125e188b82500001000f40001,
  0x49810b0484a00002000020001
]

private def data20 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860000000008860001,
  0x1c1c037220000110c0001,
  0xa46514acc000022690001,
  0x2f97e607b8000041060001,
  0xcb5cd9d7f0000080260001,
  0x3476dead1e00001004c0001,
  0xd51acb22bc0000200e90001,
  0x35ae9cd677800004008e0001,
  0xd78a47756f000008011c0001,
  0x35fc8c60cde00001000f40001,
  0xd826268a1bc00002001e80001,
  0x36100843637800004000040001
]

private def data21 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x443000000000110c0001,
  0x148ca29598000022180001,
  0x792a4f8190000044d20001,
  0x23298c85ca00000820c0001,
  0x96642361f400001004c0001,
  0x26d0c701d680000200980001,
  0x9db2985a0d00000401d20001,
  0x27ba95a0d9a000008011c0001,
  0x9f86359813400001002380001,
  0x27f509489a6800002001e80001,
  0x9ffb1ce794d000004003d00001,
  0x2803a6328a9a000008000080001
]

private def data22 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x221800000000022180001,
  0xf2549f0320000044300001,
  0x59cefba12c0000089a40001,
  0x1a1af9645780000104180001,
  0x6fba5a897700000200980001,
  0x1cd8654160e00000401300001,
  0x7535324389c00000803a40001,
  0x1d87c038a33800001002380001,
  0x7693e8320e7000002004700001,
  0x1db396f673ce000004003d00001,
  0x76eb95adaf9c000008007a00001,
  0x1dbe8ca5e7f38000010000100001
]

private def data23 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x110c000000000044300001,
  0xb39df742580000088600001,
  0x42d2dcb8e100000113480001,
  0x1372230b41a00000208300001,
  0x534363e719400000401300001,
  0x158033f108a800000802600001,
  0x575f85b2a75000001007480001,
  0x1603b82a7a6a000002004700001,
  0x58668e258ad4000004008e00001,
  0x16249938d6da8000008007a00001,
  0x58a8504243b5000001000f400001,
  0x162cd17c6df6a0000020000200001
]

private def data24 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860000000000088600001,
  0x85a5b971c200000110c00001,
  0x31d9f58aa8c00000226900001,
  0xe848e48713800000410600001,
  0x3e2e5aed52f000000802600001,
  0x100f1af4c67e000001004c00001,
  0x41437445fd7c00000200e900001,
  0x1071be1fdbcf8000004008e00001,
  0x4208ba9c281f0000008011c00001,
  0x108a66eaa123e000001000f400001,
  0x423a0c31b2c7c000002001e800001,
  0x1090911d5278f80000040000400001
]

private def data25 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x44300000000000110c00001,
  0x63b3eb1551800000221800001,
  0x25416027fe900000044d200001,
  0xadae4b654ea000000820c00001,
  0x2e80ac31fe34000001004c00001,
  0xc02ce3794de8000002009800001,
  0x30d07f347e1d000000401d200001,
  0xc4cc897e4dba0000008011c00001,
  0x316473f51e1740000010023800001,
  0xc5f472ff8dae8000002001e800001,
  0x318971254615d0000004003d000001,
  0xc63e6d5fddaba00000080000800001
]

private def data26 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x221800000000000221800001,
  0x4a82c04ffd2000000443000001,
  0x1bdffc1dfeec00000089a400001,
  0x81fe888bfaf8000001041800001,
  0x22cf75257ea70000002009800001,
  0x8fdd7a9afa6e0000004013000001,
  0x248b53675e95c000000803a400001,
  0x9355371eba4b80000010023800001,
  0x24fa4af7d691700000020047000001,
  0x9433263faa42e0000004003d000001,
  0x251608dbf4905c0000008007a000001,
  0x946aa207e640b800000100001000001
]

private def data27 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x110c000000000000443000001,
  0x37bff83bfdd8000000886000001,
  0x14df77167f310000001134800001,
  0x615cce68fc3a0000002083000001,
  0x1a1311dc1efd40000004013000001,
  0x6bc403f43bd280000008026000001,
  0x1b5ff88d86f0500000010074800001,
  0x6e5dd1570bb8a00000020047000001,
  0x1bb33239e0ed140000004008e000001,
  0x6f0444afbfb2280000008007a000001,
  0x1bc800a4f76c450000001000f4000001,
  0x6f2de185ecb08a000000200002000001
]

private def data28 : Array Nat := #[
  0,
  0,
  0,
  0,
  0,
  0,
  0,
  0x8860000000000000886000001,
  0x29beee2cfe62000000110c000001,
  0xfa35650df64c0000002269000001,
  0x48f48ecebd2b80000004106000001,
  0x138a0a65173df00000008026000001,
  0x50c1f6f72cdde0000001004c000001,
  0x1483b76a25343c000000200e9000001,
  0x52b5510148ca780000004008e000001,
  0x14c222ab68b1cf00000008011c000001,
  0x53322783cfc59e0000001000f4000001,
  0x14d1bd7bb99133c0000002001e8000001,
  0x53515d247184678000000400004000001
]

private def rows : Array (Array Nat) := #[
  data0, data1, data2, data3, data4, data5, data6, data7, data8, data9, data10, data11, data12, data13, data14, data15, data16, data17, data18, data19, data20, data21, data22, data23, data24, data25, data26, data27, data28
]


private def packed (o e : Nat) : Nat := (rows[o]?.getD #[])[e]?.getD 0

private def readBox (o e r : Nat) : Box :=
  let width := e + 2*o + 1
  let mask := (1 <<< width) - 1
  let lane := packed o e >>> (2*width*r)
  let lo := lane &&& mask
  if lo = 0 then none else some (↑(lo-1), ↑((lane >>> width) &&& mask))

/-- Bounds for the attainable offsets at this suffix and ternary address. -/
def bounds (o e r : Nat) : Box :=
  readBox o e (if 4 ≤ o then 0 else r % 3^(4-o))

private def width (o : Nat) := if 4 ≤ o then 1 else 81

private def checks (o e r : Nat) : Bool :=
  (if e < 18 then fits (bounds o (e+1) r) (bounds o e (nextResidue r 0)) ((3:ℤ)^o) else true) &&
  (if o < 28 then fits (bounds (o+1) e r) (bounds o e (nextResidue r 1)) 0 else true)

private def rowOK (o : Nat) : Bool :=
  (List.range 19).all fun e => (List.range (width o)).all fun r => checks o e r

private theorem row0 : rowOK 0 = true := by decide +kernel
private theorem row1 : rowOK 1 = true := by decide +kernel
private theorem row2 : rowOK 2 = true := by decide +kernel
private theorem row3 : rowOK 3 = true := by decide +kernel
private theorem row4 : rowOK 4 = true := by decide +kernel
private theorem row5 : rowOK 5 = true := by decide +kernel
private theorem row6 : rowOK 6 = true := by decide +kernel
private theorem row7 : rowOK 7 = true := by decide +kernel
private theorem row8 : rowOK 8 = true := by decide +kernel
private theorem row9 : rowOK 9 = true := by decide +kernel
private theorem row10 : rowOK 10 = true := by decide +kernel
private theorem row11 : rowOK 11 = true := by decide +kernel
private theorem row12 : rowOK 12 = true := by decide +kernel
private theorem row13 : rowOK 13 = true := by decide +kernel
private theorem row14 : rowOK 14 = true := by decide +kernel
private theorem row15 : rowOK 15 = true := by decide +kernel
private theorem row16 : rowOK 16 = true := by decide +kernel
private theorem row17 : rowOK 17 = true := by decide +kernel
private theorem row18 : rowOK 18 = true := by decide +kernel
private theorem row19 : rowOK 19 = true := by decide +kernel
private theorem row20 : rowOK 20 = true := by decide +kernel
private theorem row21 : rowOK 21 = true := by decide +kernel
private theorem row22 : rowOK 22 = true := by decide +kernel
private theorem row23 : rowOK 23 = true := by decide +kernel
private theorem row24 : rowOK 24 = true := by decide +kernel
private theorem row25 : rowOK 25 = true := by decide +kernel
private theorem row26 : rowOK 26 = true := by decide +kernel
private theorem row27 : rowOK 27 = true := by decide +kernel
private theorem row28 : rowOK 28 = true := by decide +kernel

private theorem checked (o : Nat) (ho : o ≤ 28) : rowOK o = true := by
  have cases : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7 ∨ o = 8 ∨ o = 9 ∨ o = 10 ∨ o = 11 ∨ o = 12 ∨ o = 13 ∨ o = 14 ∨ o = 15 ∨ o = 16 ∨ o = 17 ∨ o = 18 ∨ o = 19 ∨ o = 20 ∨ o = 21 ∨ o = 22 ∨ o = 23 ∨ o = 24 ∨ o = 25 ∨ o = 26 ∨ o = 27 ∨ o = 28 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22
  · exact row23
  · exact row24
  · exact row25
  · exact row26
  · exact row27
  · exact row28

private theorem cell (o e r : Nat) (ho : o ≤ 28) (he : e < 19) (hr : r < width o) :
    checks o e r = true := by
  have h : (List.range 19).all (fun e => (List.range (width o)).all (fun r => checks o e r)) = true :=
    checked o ho
  exact List.all_eq_true.mp (List.all_eq_true.mp h e (List.mem_range.mpr he)) r (List.mem_range.mpr hr)

private theorem cell_all (o e r : Nat) (ho : o ≤ 28) (he : e < 19) (hr : r < 81) :
    checks o e r = true := by
  by_cases large : 4 ≤ o
  · have larger : 4 ≤ o+1 := by omega
    have c := cell o e 0 ho he (by simp [width,large])
    simpa only [checks,bounds,ite_eq_left large,ite_eq_left larger] using c
  · exact cell o e r ho he (by simpa [width,large] using hr)

/-- All actual odd and even continuations respect these integer intervals. -/
theorem valid : Valid bounds where
  base := by
    change (0:ℤ) ≤ 0 ∧ (0:ℤ) ≤ 0
    exact ⟨le_refl _, le_refl _⟩
  even o e r ho he hr := by
    have c := cell_all o e r ho (by omega) hr
    simpa only [ite_eq_left he] using (show _ from (Bool.and_eq_true_iff.mp c).1)
  odd o e r ho he hr := by
    have c := cell_all o e r (by omega) (by omega) hr
    simpa only [ite_eq_left ho] using (show _ from (Bool.and_eq_true_iff.mp c).2)

end CollatzConjecture.Row314SeamEnvelope

namespace CollatzConjecture.Row314SeamEnumeration

open Row314SeamWordSemantics (words mask)
open Row314SeamEnvelope (bounds valid)
open Row314Ray29SeamReduction (oddCount lowerHead upperHead unit)
open CollatzSameClockFirstHit (run)

def candidates (a e : ℕ) : List ℕ :=
  if 6 ≤ e ∧ 2^(a+e)*21743271936 < 3^a*3^25 then
    words bounds a e (a+6) (e-6) (-810*(3:ℤ)^a) 80 74
  else []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem table : ∀ i : Fin 23, ∀ j : Fin 19,
    candidates i.val j.val = if i.val=22 ∧ j.val=18 then [76235663361] else [] := by
  decide +kernel

/-- The only possible word of any earlier, jointly arriving buyer under the 22-odd budget. -/
theorem unique_word (s m h : ℕ) (prior : s < m)
    (lower : run h (lowerHead s)=unit m) (upper : run h (upperHead s)=unit m)
    (cap : oddCount h (lowerHead s)≤22) :
    h=40 ∧ oddCount h (lowerHead s)=22 ∧ mask h (lowerHead s)=76235663361 := by
  let a := oddCount h (lowerHead s)
  let e := h-a
  obtain ⟨six,small,gain,member⟩ :=
    Row314SeamWordSemantics.ray_words valid s m h prior lower upper cap
  change 6≤e at six
  change e≤18 at small
  change 2^(a+e)*21743271936<3^a*3^25 at gain
  have inside : mask h (lowerHead s) ∈ candidates a e := by
    simpa only [candidates,ite_eq_left (And.intro six gain)] using member
  have row := table ⟨a,by dsimp [a]; omega⟩ ⟨e,by omega⟩
  change candidates a e = if a=22 ∧ e=18 then [76235663361] else [] at row
  rw [row] at inside
  split at inside
  · rename_i hpair
    obtain ⟨ha,he⟩ := hpair
    have hm : mask h (lowerHead s)=76235663361 := by simpa using inside
    have hrs : h-a=18 := he
    exact ⟨by omega,ha,hm⟩
  · simp at inside

end CollatzConjecture.Row314SeamEnumeration

namespace CollatzConjecture.Row314SeamMaskPrice

open Row314SeamWordSemantics (mask)
open CollatzSameClockFirstHit (run)
open CoefficientForms (shortcut)

private theorem first (h x : ℕ) : run (h+1) x = run h (shortcut x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

/-- Affine coefficients for a chronological binary word written least bit first. -/
def coefficients : ℕ → ℕ → ℕ × ℕ
  | 0,_ => (1,0)
  | h+1,w =>
    let p := coefficients h (w/2)
    (p.1 * (1+2*(w%2)),p.1*(w%2)+2*p.2)

theorem line (h x : ℕ) :
    2^h * run h x =
      (coefficients h (mask h x)).1*x + (coefficients h (mask h x)).2 := by
  induction h generalizing x with
  | zero =>
    change 1*x=1*x+0
    exact (Nat.add_zero _).symm
  | succ h ih =>
    let b := x%2
    let w := mask h (shortcut x)
    let c := coefficients h w
    have eqm : mask (h+1) x = b+2*w := rfl
    have hb : b<2 := Nat.mod_lt x (by decide)
    have div : (b+2*w)/2=w := by omega
    have mod2 : (b+2*w)%2=b := by omega
    have step : 2*shortcut x=(1+2*b)*x+b := by
      have df : shortcut x=if x%2=0 then x/2 else (3*x+1)/2 := rfl
      rw [df]; split <;> rename_i hbit
      · have h0 : b=0 := hbit
        rw [h0]; omega
      · have h1 : b=1 := by dsimp [b]; omega
        rw [h1]; omega
    have tail : 2^h*run h (shortcut x)=c.1*(shortcut x)+c.2 := ih _
    rw [first,eqm]
    change _= (coefficients h ((b+2*w)/2)).1*(1+2*((b+2*w)%2))*x+
      ((coefficients h ((b+2*w)/2)).1*((b+2*w)%2)+2*(coefficients h ((b+2*w)/2)).2)
    rw [div,mod2]
    change _=c.1*(1+2*b)*x+(c.1*b+2*c.2)
    calc
      _ = 2*(2^h*run h (shortcut x)) := by rw [Nat.pow_succ]; ring
      _ = c.1*(2*shortcut x)+2*c.2 := by rw [tail]; ring
      _ = _ := by rw [step]; ring

private theorem solve_indices {a d inv q m m0 s s0 : ℕ}
    (rel : a*m + d*s0 = a*m0 + d*s)
    (inverse : inv*a=1+d*q) (base : m0<d) :
    ∃ n : ℕ, m=m0+d*n ∧ s=s0+a*n := by
  have lifted : m+d*(q*m+inv*s0)=m0+d*(q*m0+inv*s) := calc
    _ = (1+d*q)*m+inv*(d*s0) := by ring
    _ = inv*(a*m+d*s0) := by rw [←inverse]; ring
    _ = inv*(a*m0+d*s) := congrArg (fun x => inv*x) rel
    _ = (1+d*q)*m0+inv*(d*s) := by rw [←inverse]; ring
    _ = _ := by ring
  have residue : m%d=m0 := by
    have e := congrArg (fun x : ℕ => x%d) lifted
    simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt base] using e
  have hm : m=m0+d*(m/d) := by
    calc
      m = m%d + d*(m/d) := (Nat.mod_add_div m d).symm
      _ = _ := by rw [residue]
  refine ⟨m/d,hm,?_⟩
  have restored : a*m0+d*(s0+a*(m/d))=a*m0+d*s := calc
    _ = a*(m0+d*(m/d))+d*s0 := by ring
    _ = a*m+d*s0 := by rw [←hm]
    _ = a*m0+d*s := rel
  exact (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt base) (Nat.add_left_cancel restored)).symm

private theorem named_line (h x w y a b : ℕ)
    (hm : mask h x=w) (hy : run h x=y) (hc : coefficients h w=(a,b)) :
    2^h*y=a*x+b := by
  have e := line h x
  rw [hm,hy,hc] at e
  exact e

/-- The accepted word and its terminal value uniquely fix both physical indices. -/
theorem indices (s m : ℕ)
    (word : mask 40 (1426592066453+847288609443*s)=76235663361)
    (target : run 40 (1426592066453+847288609443*s)=36609460927+21743271936*m) :
    ∃ n : ℕ, m=228101993079521905336+328256967394537077627*n ∧
      s=205094886359985738560+295147905179352825856*n := by
  have cf : coefficients 40 76235663361 = (31381059609,35787073321651) := by decide +kernel
  have eqn := named_line 40 _ _ _ _ _ word target cf
  clear word target cf
  have rel : 295147905179352825856*m + 328256967394537077627*205094886359985738560=295147905179352825856*228101993079521905336+328256967394537077627*s := by
    let extra : ℕ := 5453229859397146190057097202013783783058368
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<81)
    calc
      _ = 2^40*(36609460927+21743271936*m)+extra := by dsimp only [extra]; ring
      _ = (31381059609*(1426592066453+847288609443*s)+35787073321651)+extra :=
        congrArg (fun x : ℕ => x+extra) eqn
      _ = _ := by dsimp only [extra]; ring
  exact solve_indices (inv := 171976872436014880366) (q := 154630727389189035085)
    rel (by decide +kernel) (by decide +kernel)

end CollatzConjecture.Row314SeamMaskPrice

namespace CollatzConjecture.Row314Ray29SeamComplete

open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run)
open Row314Ray29SeamReduction (lowerHead upperHead oddCount unit heads)
open Row314Ray29Seam (buyerIndex donorIndex)

private theorem run_add (a b x : ℕ) : run (a+b) x=run b (run a x) := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg CoefficientForms.shortcut ih

private theorem counts (h x : ℕ) : oddCount h x=Row314Ray29Seam.oddCount h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [Row314Ray29SeamReduction.oddCount_front,Row314Ray29Seam.oddCount,ih]

/-- Both original arms hit the specified unit, subject to the strict original-index
and odd-step constraints. The elapsed clock is unrestricted. -/
def Hit (s m t : ℕ) : Prop :=
  s < m ∧ run t (ray29 s)=unit m ∧ run t (9*ray29 s-1)=unit m ∧
    oddCount (t-24) (run 24 (ray29 s))≤22

theorem classification (s m t : ℕ) :
    Hit s m t ↔ t=64 ∧ ∃ n : ℕ, m=buyerIndex n ∧ s=donorIndex n := by
  constructor
  · rintro ⟨prior,lower,upper,cap⟩
    obtain ⟨late,_,_,_,_⟩ := Row314Ray29SeamReduction.all_clocks s m t prior lower upper cap
    let h := t-24
    have time : 24+h=t := by dsimp [h]; omega
    obtain ⟨lo,hi⟩ := heads s
    have atHead (x z : ℕ) (head : run 24 x=z) (contact : run t x=unit m) :
        run h z=unit m :=
      (congrArg (run h) head.symm).trans ((run_add 24 h x).symm.trans
        ((congrArg (fun j => run j x) time).trans contact))
    have left := atHead _ _ lo lower
    have right := atHead _ _ hi upper
    have limit : oddCount h (lowerHead s)≤22 := (congrArg (oddCount h) lo) ▸ cap
    obtain ⟨duration,_,word⟩ := Row314SeamEnumeration.unique_word s m h prior left right limit
    rw [duration] at left word
    have ex := Row314SeamMaskPrice.indices s m word left
    exact ⟨by omega,ex⟩
  · rintro ⟨rfl,n,rfl,rfl⟩
    obtain ⟨lo,hi⟩ := Row314Ray29Seam.donor_contacts n
    refine ⟨Row314Ray29Seam.earlier n,lo,hi,?_⟩
    change oddCount 40 (run 24 (ray29 (donorIndex n)))≤22
    rw [counts,(Row314Ray29Seam.section_profile n).1]

theorem exists_iff (m : ℕ) :
    (∃ s t : ℕ, Hit s m t) ↔ ∃ n : ℕ, m=buyerIndex n := by
  constructor
  · rintro ⟨s,t,hit⟩
    obtain ⟨_,n,hm,_⟩ := (classification s m t).mp hit
    exact ⟨n,hm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,_,(classification _ _ _).mpr ⟨rfl,n,rfl,rfl⟩⟩

/-- A successful certificate supplies strict original price and rules out first failure. -/
theorem discharge {m s t : ℕ} (hit : Hit s m t)
    (prior : ∀ a < m, ReachesOne (ray29 a)) :
    Row314CriticalOriginal.old (ray29 s)<Row314CriticalOriginal.old (ray29 m) ∧
      ReachesOne (ray29 m) := by
  obtain ⟨_,n,rfl,rfl⟩ := (classification s m t).mp hit
  exact ⟨Row314Ray29Seam.cheaper n,Row314Ray29Seam.exclude_first n prior⟩

end CollatzConjecture.Row314Ray29SeamComplete
