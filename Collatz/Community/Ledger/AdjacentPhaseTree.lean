import Collatz.Community.Ledger.MersenneAdjacentCells
namespace CollatzConjecture.AdjacentPhaseTree
open Function Finset MixedNamedEvenHelper MersenneFiveWords
open private powphase to_three from Collatz.Community.Ledger.MersenneAdjacentCells
open private follow ok from Collatz.Community.Ledger.MersenneFiveWords
set_option maxRecDepth 48000

inductive Tree where
| miss
| hit (intercept clock : ℕ)
| fork (even odd : Tree)
deriving Inhabited

def passes : Tree → ℕ → Bool
  | .miss,_ => false
  | .hit ..,_ => true
  | .fork l r,s => if s%2=0 then passes l (s/2) else passes r (s/2)

def codes : ℕ → Tree → List ℕ
  | _,.miss => []
  | h,.hit .. => List.range (2^h)
  | 0,.fork .. => []
  | h+1,.fork l r => (codes h l).map (2*·) ++ (codes h r).map (fun x=>2*x+1)

def weight : ℕ → Tree → ℕ
  | _,.miss => 0
  | h,.hit .. => 2^h
  | 0,.fork .. => 0
  | h+1,.fork l r => weight h l+weight h r

theorem code_length (h : ℕ) (t : Tree) : (codes h t).length=weight h t := by
  induction h generalizing t with
  | zero => cases t <;> simp [codes,weight]
  | succ h ih => cases t <;> simp [codes,weight,ih]

theorem unique (h : ℕ) (t : Tree) : (codes h t).Nodup := by
  induction h generalizing t with
  | zero => cases t <;> simp [codes]
  | succ h ih =>
    cases t with
    | miss => simp [codes]
    | hit => exact List.nodup_range
    | fork l r =>
      rw [codes,List.nodup_append]
      refine ⟨(ih l).map (fun _ _ h=>by omega),(ih r).map (fun _ _ h=>by omega),?_⟩
      intro x hx y hy
      obtain ⟨a,_,rfl⟩:=List.mem_map.mp hx
      obtain ⟨b,_,rfl⟩:=List.mem_map.mp hy
      omega

theorem sound (h : ℕ) (t : Tree) (s : ℕ) (mem : s%2^h∈codes h t) : passes t s=true := by
  induction h generalizing t s with
  | zero => cases t <;> simp_all [codes,passes]
  | succ h ih =>
    cases t with
    | miss => simp [codes] at mem
    | hit => rfl
    | fork l r =>
      rw [codes,List.mem_append] at mem
      have rem : s%(2^(h+1))=2*((s/2)%2^h)+s%2 := by
        have id:=Nat.mod_add_div s 2
        have id2:=Nat.mod_add_div (s/2) (2^h)
        have small:=Nat.mod_lt (s/2) (Nat.two_pow_pos h)
        have even:=Nat.mod_lt s (by decide : 0<2)
        have eqn : s=(2*((s/2)%2^h)+s%2)+2^(h+1)*(s/2/2^h) := by rw [pow_succ];ring_nf at id id2 ⊢;omega
        conv_lhs => rw [eqn]
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by rw [pow_succ];omega)]
      rcases mem with a|a <;> obtain ⟨v,mem,eq⟩:=List.mem_map.mp a
      · have k : s%2=0 := by omega
        rw [passes,ite_eq_left k];apply ih _ _;rwa [show s/2%2^h=v by omega]
      · have k : s%2≠0 := by omega
        rw [passes,ite_eq_right k];apply ih _ _;rwa [show s/2%2^h=v by omega]

def valid : Tree → ℕ → ℕ → Bool
  | .miss,_,_ => true
  | .hit r h,p,m => decide (1<8*m ∧ 1+8*r<8*m ∧ Nat.powMod 3 (766+54*p) (8*m)=1+8*r ∧
      Nat.powMod 3 (54*m) (8*m)=1 ∧ ok (8*r,8*m) (2+24*r,24*m) h h=true)
  | .fork l r,p,m => valid l p (2*m) && valid r (p+m) (2*m)

private theorem phase (s p m r : ℕ) (idx : s%m=p) (large : 1<8*m) (less : 1+8*r<8*m)
    (base : Nat.powMod 3 (766+54*p) (8*m)=1+8*r) (step : Nat.powMod 3 (54*m) (8*m)=1) :
    3^(766+54*s)%(8*m)=1+8*r := by
  have low : 3^(766+54*p) ≡ 1+8*r [MOD 8*m] := by
    change _%_=_%_;rw [Nat.mod_eq_of_lt less,←Nat.powMod_def,base]
  have per : (3:ℕ)^(54*m) ≡ 1 [MOD 8*m] := by
    change _%_=_%_;rw [Nat.mod_eq_of_lt large,←Nat.powMod_def,step]
  have addr:=Nat.mod_add_div s m
  rw [idx] at addr
  have e : 766+54*s=766+54*p+(54*m)*(s/m) := by rw [Nat.mul_assoc];omega
  have out : (3:ℕ)^(766+54*s) ≡ 1+8*r [MOD 8*m] := by
    rw [e,pow_add,pow_mul];simpa using low.mul (per.pow (s/m))
  change _=(1+8*r)%(8*m) at out
  rwa [Nat.mod_eq_of_lt less] at out

theorem closes {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : Tree) (s p m z : ℕ)
    (yes : valid t p m=true) (idx : s=p+m*z) (pos : p < m) (hit : passes t z=true) :
    P (2^(a (9*s)-4)-1) ↔ P (2^(a (9*s)-3)-1) := by
  induction t generalizing p m z with
  | miss => simp [passes] at hit
  | fork l r il ir =>
    obtain ⟨one,two⟩:=Bool.and_eq_true_iff.mp yes
    have cut:=Nat.mod_add_div z 2
    have e : m*z=m*(z%2)+(2*m)*(z/2) := by
      calc
        m*z=m*(z%2+2*(z/2)) := congrArg (m*·) cut.symm
        _=_ := by ring
    by_cases even : z%2=0
    · rw [passes,ite_eq_left even] at hit
      rw [even,Nat.mul_zero,zero_add] at e
      exact il _ _ _ one (by omega) (by omega) hit
    rw [passes,ite_eq_right even] at hit
    rw [show z%2=1 by omega,Nat.mul_one] at e
    exact ir _ _ _ two (by omega) (by omega) hit
  | hit r h =>
    obtain ⟨large,small,base,step,trial⟩:=of_decide_eq_true yes
    have addr : s%m=p := by rw [idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt pos]
    have hn:=phase s p m r addr large small base step
    let n:=a (9*s)-4
    have exp : n=766+54*s := by unfold n a;omega
    rw [←exp] at hn
    let k:=3^n/(8*m)
    have coord:=Nat.mod_add_div (3^n) (8*m)
    rw [hn] at coord
    have x : 3^n-1=MersenneFiveWords.val k (8*r,8*m) := by dsimp only [MersenneFiveWords.val,k];omega
    have y : 3^(n+1)-1=MersenneFiveWords.val k (2+24*r,24*m) := by
      rw [pow_succ];dsimp only [MersenneFiveWords.val,k]
      rw [show 24*m=3*(8*m) by omega,Nat.mul_assoc];omega
    have path:=follow inv k _ _ _ _ trial
    rw [←x,←y] at path
    rw [show a (9*s)-3=n+1 by unfold n a;omega]
    exact (to_three inv n).trans (path.trans (to_three inv (n+1)).symm)

#print axioms unique
#print axioms sound
#print axioms closes
end CollatzConjecture.AdjacentPhaseTree
