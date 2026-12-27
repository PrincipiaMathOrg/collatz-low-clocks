import Collatz.Community.Ledger.OriginalPhysicalComponents
import Mathlib.Data.Nat.Factorization.Basic
namespace CollatzConjecture.OriginalOddPreimageTree
open OriginalPhysicalComponents (rep)
abbrev Node := {n : ℕ // n%2=1 ∧ n%3≠0}

def ex (r : ℕ) (hi : Bool) : ℕ :=
  match r with
  | 1 => if hi then 4 else 2
  | 2 => if hi then 3 else 1
  | 4 => if hi then 6 else 2
  | 5 => if hi then 5 else 3
  | 7 => if hi then 6 else 4
  | _ => if hi then 5 else 1

private theorem residue (n : Node) :
    n.val%9=1 ∨ n.val%9=2 ∨ n.val%9=4 ∨ n.val%9=5 ∨ n.val%9=7 ∨ n.val%9=8 := by
  have := n.2.2;omega
private theorem data (n : Node) (i : Bool) :
    let e:=ex (n.val%9) i
    let v:=(2^e*n.val-1)/3
    3*v+1=2^e*n.val ∧ v%2=1 ∧ v%3≠0 ∧ 0<e ∧ e≤(if i then 6 else 4) := by
  have pos:=n.2.1
  rcases residue n with h|h|h|h|h|h <;> cases i <;> simp [ex,h] <;> omega

def child (n : Node) (i : Bool) : Node :=
  ⟨(2^(ex (n.val%9) i)*n.val-1)/3,(data n i).2.1,(data n i).2.2.1⟩

theorem child_eq (n : Node) (i : Bool) : 3*(child n i).val+1=2^(ex (n.val%9) i)*n.val := (data n i).1

theorem slope (n : Node) (i : Bool) : 3*(child n i).val+1 ≤ (if i then 64 else 16)*n.val := by
  rw [child_eq]
  have p:=(data n i).2.2.2.2
  cases i <;> exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) p)

theorem down (k x : ℕ) : rep (2^k*x)=rep x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    refine (OriginalPhysicalComponents.step _).trans ?_
    have e : shortcutStep (2*(2^k*x))=2^k*x := by unfold shortcutStep;split <;> simp_all [Nat.even_iff] <;> omega
    rw [e];exact ih

theorem same (n : Node) (i : Bool) : rep (child n i).val=rep n.val := by
  have data' := data n i
  let e:=ex (n.val%9) i
  have pos : 0<e := data'.2.2.2.1
  have exp : e=(e-1)+1 := by omega
  have h : 3*(child n i).val+1=2*(2^(e-1)*n.val) := by
    have a : 3*(child n i).val+1=2^e*n.val :=data'.1
    nth_rw 1 [exp] at a
    rw [pow_succ',Nat.mul_assoc] at a
    exact a
  refine (OriginalPhysicalComponents.step _).trans ?_
  have odd := (child n i).2.1
  have s : shortcutStep (child n i).val=2^(e-1)*n.val := by
    unfold shortcutStep
    rw [if_neg (fun even=>by have mod:=(Nat.even_iff).mp even;omega),h]
    omega
  rw [s];exact down _ _

private theorem factors {a b x y : ℕ} (hx : x%2=1) (hy : y%2=1)
    (h : 2^a*x=2^b*y) : a=b ∧ x=y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using h
    | succ b => rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h;omega
  | succ a ih =>
    cases b with
    | zero => rw [pow_zero,one_mul,pow_succ',Nat.mul_assoc] at h;omega
    | succ b =>
      rw [pow_succ' 2 a,pow_succ' 2 b,Nat.mul_assoc,Nat.mul_assoc] at h
      obtain ⟨e,q⟩:=ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h)
      exact ⟨congrArg Nat.succ e,q⟩

theorem child_inj {n m : Node} {i j : Bool} (eq : child n i=child m j) : n=m ∧ i=j := by
  have h:=congrArg (fun z : Node=>3*z.val+1) eq
  change 3*(child n i).val+1=3*(child m j).val+1 at h
  rw [child_eq,child_eq] at h
  obtain ⟨e,eqv⟩:=factors n.2.1 m.2.1 h
  obtain rfl : n=m := Subtype.ext eqv
  refine ⟨rfl,?_⟩
  rcases residue n with r|r|r|r|r|r <;> cases i <;> cases j <;> simp_all [ex]

def walk (n : Node) : List Bool → Node
  | [] => n
  | i::w => child (walk n w) i
theorem walk_rep (n : Node) (w : List Bool) : rep (walk n w).val=rep n.val := by
  induction w with
  | nil => rfl
  | cons i w ih =>exact (same _ _).trans ih
theorem walk_inj {n m : Node} {v w : List Bool} (len : v.length=w.length)
    (eq : walk n v=walk m w) : n=m ∧ v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all [walk]
  | cons i v ih =>
    cases w with
    | nil => simp at len
    | cons j w =>
      obtain ⟨e,rfl⟩:=child_inj eq
      obtain ⟨rfl,rfl⟩:=ih (by simpa using len) e
      exact ⟨rfl,rfl⟩
#print axioms child_inj
#print axioms walk_inj
end CollatzConjecture.OriginalOddPreimageTree
