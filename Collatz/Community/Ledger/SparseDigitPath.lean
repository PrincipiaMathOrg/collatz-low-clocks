import Collatz.Community.Ledger.SparseReverseClock
namespace CollatzConjecture.SparseDigitPath
open Function
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

def scores : Array ℕ := #[0, 4, 2, 0, 4, 5, 0, 6, 2, 0, 3, 3, 0, 0, 4, 0, 7, 1, 0, 4, 1, 0, 2, 7, 0, 8, 0, 0, 2, 3, 0, 6, 5, 0, 9, 5, 0, 2, 2, 0, 1, 6, 0, 7, 0, 0, 5, 1, 0, 3, 6, 0, 9, 2, 0, 5, 0, 0, 7, 4, 0, 8, 4, 0, 3, 4, 0, 4, 7, 0, 6, 0, 0, 6, 0, 0, 0, 8, 0, 10, 0]
def choices : Array ℕ := #[0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 4, 1, 0, 2, 5, 0, 6, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 3, 0, 2, 3, 0, 4, 1, 0, 4, 3, 0, 2, 5, 0, 6, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 3, 0, 2, 3, 0, 6, 1, 0, 4, 1, 0, 2, 5, 0, 6, 1, 0, 2, 1, 0, 2, 5, 0, 4, 1, 0, 2, 3, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 5, 0, 6, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 4, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 2, 3, 0, 2, 3, 0, 6, 1, 0, 4, 1, 0, 2, 3, 0, 6, 1, 0, 2, 1, 0, 2, 5, 0, 4, 1, 0, 2, 3, 0, 2, 3, 0, 4, 1, 0, 4, 3, 0, 2, 5, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1, 0, 4, 1, 0, 2, 3, 0, 4, 1, 0, 2, 1, 0, 2, 3, 0, 4, 1]
def score (n : ℕ) := scores.getD (n%81) 0
def step (r : ℕ) := choices.getD r 0

def valid (r : ℕ) : Bool :=
  let j:=step r
  let y:=2^j*r/3
  decide (r%3=0 ∨ (0 < j ∧ j≤6 ∧ 2^j*r=3*y+1 ∧ y%3≠0 ∧ 2*j+score y≤5+score r))

theorem test : (List.range 243).all valid=true := by decide +kernel

theorem descend {x : ℕ} (unit : x%3≠0) :
    ∃ j y, 0 < j ∧ j≤6 ∧ 2^j*x=3*y+1 ∧ y%3≠0 ∧ 2*j+score y≤5+score x := by
  let r:=x%243
  have chk:=List.all_eq_true.mp test r (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simp only [valid,decide_eq_true_eq] at chk
  have ru : r%3≠0 := by unfold r;omega
  obtain ⟨jp,sm,eq,un,cost⟩:=chk.resolve_left ru
  let y:=2^step r*r/3
  let t:=2^step r*(x/243)
  have rx : x=r+243*(x/243) := (Nat.mod_add_div x 243).symm
  have high : 2^step r*x=3*(y+81*t)+1 := by
    calc
      _ = 2^step r*(r+243*(x/243)) := congrArg (2^step r*·) rx
      _ = _ := by unfold y t;linear_combination eq
  have h1 : score x=score r := by
    unfold score
    rw [show x%81=r%81 by unfold r;omega]
  have h2 : score (y+81*t)=score y := by unfold score;rw [Nat.add_mul_mod_self_left]
  refine ⟨step r,y+81*t,jp,sm,high,?_,?_⟩
  · change y%3≠0 at un
    omega
  rw [h1,h2];exact cost

theorem backward {x j y : ℕ} (jp : 0 < j) (eq : 2^j*x=3*y+1) (v : ℕ) :
    shortcutStep^[j] (y+2^j*v)=x+3*v := by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_succ_of_ne_zero jp.ne'
  rw [pow_succ',mul_assoc] at eq
  have odd : ¬Even (y+2^(l+1)*v) := by rw [Nat.even_iff,pow_succ',mul_assoc];omega
  have e : shortcutStep (y+2^(l+1)*v)=2^l*(x+3*v) := by
    rw [shortcutStep,ite_eq_right odd,pow_succ',mul_assoc,
        show 2^l*(x+3*v)=2^l*x+3*(2^l*v) by ring]
    omega
  rw [iterate_succ_apply,e,Row314HeavyEscape.halve]

theorem read (q x : ℕ) (unit : x%3≠0) :
    ∃ g y, y%3≠0 ∧ 2*g+score y≤5*q+score x ∧ 3^q*y≤2^g*x ∧
      ∀ v : ℕ, shortcutStep^[g] (y+2^g*v)=x+3^q*v := by
  induction q generalizing x with
  | zero => exact ⟨0,x,unit,by simp,by simp,by simp⟩
  | succ q ih =>
    obtain ⟨j,y,jp,_,eq,un,cost⟩:=descend unit
    obtain ⟨g,z,uz,cash,bound,travel⟩:=ih y un
    refine ⟨j+g,z,uz,by omega,?_,?_⟩
    · calc
        _ = 3*(3^q*z) := by rw [pow_succ',mul_assoc]
        _ ≤ 3*(2^g*y) := Nat.mul_le_mul_left _ bound
        _ = 2^g*(3*y) := by ring
        _ ≤ 2^g*(2^j*x) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by rw [←mul_assoc,←pow_add,Nat.add_comm g]
    intro v
    rw [iterate_add_apply,pow_add,show 2^j*2^g*v=2^g*(2^j*v) by ring,travel,
      show 3^q*(2^j*v)=2^j*(3^q*v) by ring,backward jp eq,pow_succ',mul_assoc]

#print axioms test
#print axioms descend
#print axioms backward
#print axioms read
end CollatzConjecture.SparseDigitPath
