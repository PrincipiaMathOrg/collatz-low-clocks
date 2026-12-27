import Collatz.Community.Ledger.K24Join
namespace CollatzConjecture.K24JoinMini
open K24Join
set_option maxHeartbeats 4000000
set_option Elab.async false

abbrev Edge := Fin 4 × Fin 4
def digit (f : Edge) : ℕ :=
  let uv := fun i j => (f.1==i && f.2==j) || (f.1==j && f.2==i)
  if uv 0 1 then 1 else if uv 0 2 then 2 else if uv 0 3 then 3 else
  if uv 1 2 then 4 else if uv 1 3 then 5 else 0

def allowed (a b : ℕ) : Bool :=
  a==1 || b==1 || (a==2 && b==4) || (a==3 && b==5) ||
  (a==4 && b==2) || (a==5 && b==3)

theorem one : ∀ i j k l : Fin 4,
    accepts 0 1 (i,j) (k,l) = allowed (digit (i,j)) (digit (k,l)) := by
  decide +kernel

def covers : List ℕ → List ℕ → Prop
  | [],[] => True
  | u::us, x::xs => (u=1 ∨ x=0 ∨ u=x) ∧ covers us xs
  | _,_ => False

def wins : List ℕ → List ℕ → Bool
  | [],[] => true
  | x::xs,y::ys => allowed x y && wins xs ys
  | _,_ => false

def works : List Edge → List Edge → Prop
  | [],[] => True
  | x::xs,y::ys => good 0 1 x y ∧ works xs ys
  | _,_ => False

theorem monotone {a b x y : ℕ} (ax : a=1 ∨ x=0 ∨ a=x) (by' : b=1 ∨ y=0 ∨ b=y)
    (p : allowed x y=true) : allowed a b=true := by
  simp only [allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at *
  grind

theorem project {a b : List ℕ} {xs ys : List Edge}
    (ca : covers a (xs.map digit)) (cb : covers b (ys.map digit))
    (p : works xs ys) : wins a b=true := by
  induction xs generalizing ys a b with
  | nil =>
    cases ys <;> cases a <;> cases b <;> simp_all [wins,works,covers]
  | cons x xs ih =>
    cases ys with
    | nil => simp [works] at p
    | cons y ys =>
      cases a with
      | nil => simp [covers] at ca
      | cons i a =>
        cases b with
        | nil => simp [covers] at cb
        | cons j b =>
          simp only [List.map_cons,covers] at ca cb
          simp only [works] at p
          rw [wins,Bool.and_eq_true]
          refine ⟨monotone ca.1 cb.1 ?_,ih ca.2 cb.2 p.2⟩
          rw [←one x.1 x.2 y.1 y.2]
          exact (accepts_iff (by decide : (0:Fin 4)≠1) x y).mpr p.1

def upper : List (List ℕ) := [
  [0,0,3,1,1,0,3],
  [1,1,2,2,1,2,1],
  [1,1,3,2,5,5,1],
  [1,1,5,1,5,1,4],
  [1,1,5,5,1,2,1],
  [1,1,5,5,1,5,1],
  [1,5,1,5,1,1,5],
  [1,5,2,1,2,2,1],
  [2,0,3,2,1,1,3],
  [2,1,1,1,2,5,2],
  [2,1,1,2,2,1,1],
  [2,1,2,1,1,1,2],
  [2,2,2,1,1,1,1],
  [3,3,3,1,5,5,2],
  [5,1,1,5,5,1,1],
  [5,1,5,1,1,5,5],
  [5,1,5,4,1,5,1],
  [5,5,1,1,5,2,1],
  [5,5,4,1,1,3,2]
]

theorem exhaustive : upper.all (fun a => upper.all fun b => !(wins a b))=true := by
  decide +kernel

def Listed (xs : List Edge) := ∃ a ∈ upper, covers a (xs.map digit)

theorem exclude {xs ys : List Edge} (hx : Listed xs) (hy : Listed ys) : ¬works xs ys := by
  rintro ok
  obtain ⟨a,ha,ca⟩:=hx
  obtain ⟨b,hb,cb⟩:=hy
  have n := List.all_eq_true.mp (List.all_eq_true.mp exhaustive a ha) b hb
  have yes := project ca cb ok
  simp [yes] at n

#print axioms one
#print axioms exhaustive
#print axioms exclude
end CollatzConjecture.K24JoinMini
