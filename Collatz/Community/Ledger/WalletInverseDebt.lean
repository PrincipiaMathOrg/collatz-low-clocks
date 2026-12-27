import Collatz.Community.Ledger.WalletScaledSignedLift

namespace CollatzConjecture.WalletInverseDebt
open WalletMatchedCycles (advance follow)
open WalletScaledSignedLift (physical)
open private step from Collatz.Community.Ledger.WalletScaledSignedLift
local notation "T" => shortcutStep

def ones : List Bool → ℕ
  | [] => 0
  | b::w => ones w+if b then 1 else 0

def debt : List Bool → ℕ
  | [] => 0
  | b::w => 2*debt w+if b then 3^ones w else 0

/-- Every proper suffix is a predecessor encountered before the final purchase. -/
def prior (a b : ℕ) : List Bool → Prop
  | [] => True
  | _::w => a*3^ones w≤b*2^w.length ∧ prior a b w

theorem budget {a b : ℕ} (w : List Bool) (first : prior a b w) :
    2*a*debt w≤ones w*(b*2^w.length) :=by
  induction w with
  | nil =>simp [ones,debt]
  | cons v w ih =>
    obtain ⟨last,prior'⟩:=first
    have h:=ih prior'
    cases v <;> simp only [List.length_cons,ones,debt,pow_succ,ite_false,ite_true,Nat.add_zero, Bool.false_eq_true] <;> nlinarith only [last,h]

theorem candidates {a b k : ℕ} (w : List Bool) (pos : 0<a) (keep : prior a b w)
    (fee : b*2^w.length≤k*(a*3^ones w)) :
    2*debt w≤k*ones w*3^ones w :=by
  have l:=budget w keep
  have r:=Nat.mul_le_mul_left (ones w) fee
  have h : a*(2*debt w)≤a*(k*ones w*3^ones w) :=by nlinarith only [l,r]
  exact Nat.le_of_mul_le_mul_left h pos

def word (n : ℕ) : ℕ→ List Bool
  | 0 => []
  | j+1 => decide (n%2=1)::word (T n) j

theorem length (n h : ℕ) : (word n h).length=h :=by
  induction h generalizing n with
  | zero =>rfl
  | succ h ih=>simp [word,ih]

theorem affine (h n : ℕ) :
    2^h*(T^[h] n)=3^(ones (word n h))*n+debt (word n h) :=by
  induction h generalizing n with
  | zero=>simp [word,ones,debt]
  | succ h ih=>
    have t:=ih (T n)
    rw [Function.iterate_succ_apply,pow_succ]
    by_cases p:n%2=1
    · have odd : ¬Even n :=by rw [Nat.even_iff];omega
      have step':2*T n=3*n+1:=by unfold shortcutStep;rw [if_neg odd];omega
      simp only [word,p,decide_true,ones,debt,ite_true,pow_succ]
      have m:=congrArg (fun x=>3^(ones (word (T n) h))*x) step'
      nlinarith only [t,m]
    · have even : Even n :=by rw [Nat.even_iff];omega
      have step':2*T n=n:=by unfold shortcutStep;rw [if_pos even];omega
      simp only [word,p,decide_false,ones,debt,Bool.false_eq_true,ite_false,Nat.add_zero]
      have m:=congrArg (fun x=>3^(ones (word (T n) h))*x) step'
      nlinarith only [t,m]

theorem labels {q : ℕ} (odd : Odd q) (n h : ℕ) :
    follow (q:ℤ) h ((q:ℤ)*n)=((q:ℤ)*(T^[h] n),ones (word n h)) :=by
  induction h generalizing n with
  | zero =>rfl
  | succ h ih =>
    have qo:((q:ℤ)%2)=1:=by exact_mod_cast Nat.odd_iff.mp odd
    have ip:((q:ℤ)*(n:ℤ))%2=(n:ℤ)%2 :=by rw [Int.mul_emod,qo,one_mul,Int.emod_emod]
    simp only [follow,step odd,ih,Function.iterate_succ_apply,ip,word,ones]
    rcases Nat.mod_two_eq_zero_or_one n with ev|ov
    · have ev':(n:ℤ)%2=0:=by exact_mod_cast ev
      simp [ev,ev']
    · have ov':(n:ℤ)%2=1:=by exact_mod_cast ov
      simp [ov,ov',Nat.add_comm]

theorem zero_iff {n t h f D : ℕ} (aff : 3^f*n+D=2^h*t)
    (grade : ones (word n h)=f) :
    T^[h] n=t ↔ follow (3^f) h (-(D:ℤ))=(0,f) :=by
  have st:((3^f:ℕ):ℤ)*n= -(D:ℤ)+2^h*(t:ℤ):=by
    have eq:(3:ℤ)^f*n+D=2^h*(t:ℤ):=by exact_mod_cast aff
    push_cast;linarith only [eq]
  have tr:=labels (q:=3^f) (Odd.pow (by decide : Odd 3)) n h
  rw [st,WalletScaledSignedLift.lift,grade] at tr
  have sg:=congrArg Prod.snd tr
  change (follow ((3^f:ℕ):ℤ) h (-(D:ℤ))).2=f at sg
  have dyn:=congrArg Prod.fst tr
  change (follow ((3^f:ℕ):ℤ) h (-(D:ℤ))).1+3^(follow ((3^f:ℕ):ℤ) h (-(D:ℤ))).2*(t:ℤ)=((3^f:ℕ):ℤ)*(T^[h] n) at dyn
  rw [sg] at dyn
  push_cast at sg dyn
  constructor
  · intro hit;rw [hit] at dyn
    exact Prod.ext (by dsimp;linarith only [dyn]) sg
  · intro good;rw [good] at dyn
    apply Int.ofNat_inj.mp
    exact mul_left_cancel₀ (show (3:ℤ)^f≠0 by positivity) (by simpa only [zero_add] using dyn.symm)

#print axioms candidates
#print axioms affine
#print axioms zero_iff
end CollatzConjecture.WalletInverseDebt
