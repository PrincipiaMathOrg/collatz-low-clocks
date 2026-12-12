import Collatz.Community.Ledger.OriginalMeetingCylinder
import Collatz.Community.Ledger.OriginalSparseMeetingResidualWitness
import Collatz.Community.Ledger.OriginalCycleCenterDescent

/-! # A smaller admitted representative for the finite ordinary meeting question

For an original parent, all synchronous meeting decisions in a prescribed
part of its physical window can be read from one parent of the same
residue modulo nine, of size less than ten times the dyadic period.
The result applies to the previously certified pair of fourth-residual
parents as well as inputs outside that example.
-/
namespace CollatzConjecture.OriginalMeetingRepresentative

open Function OriginalMeetingCylinder TowerClockChart
open OneFamilyChainEndToEnd (V)
open OriginalPairSparseInheritance (B C)
open OriginalSparseMeetingResidualWitness (parameter)
open private rank_bounds from Collatz.Community.Ledger.OriginalCycleCenterDescent
local notation "T" => shortcutStep

/-- Keep an entire dyadic period beneath the representative when possible,
so its own binary observation also reaches the requested clock. -/
def repr (B n : ℕ) := if B < 2^n then B else 2^n+(B-2^n)%(9*2^n)

theorem shape {B n : ℕ} (bp : 0 < B) (room : 2^n ≤ 2*B) :
    let C:=repr B n
    0 < C ∧ C ≤ B ∧ C < 10*2^n ∧ 2^n ≤ 2*C ∧ ∃ q, B=C+9*2^n*q := by
  let m:=2^n
  have mp : 0 < m := by dsimp only [m];positivity
  by_cases small : B < m
  · change 0 < (if B < m then B else _) ∧ _
    simp only [small,ite_true,repr,show B < 2^n from small]
    exact ⟨bp,by omega,by omega,room,0,by simp⟩
  · have md : 0 < 9*m := by positivity
    have remainder:=Nat.mod_lt (B-m) md
    have form:=Nat.mod_add_div (B-m) (9*m)
    change 0 < (if B < m then B else _) ∧ _
    simp only [small,ite_false,repr,show ¬B < 2^n from small]
    change 0 < m+(B-m)%(9*m) ∧ m+(B-m)%(9*m) ≤ B ∧ m+(B-m)%(9*m) < 10*m ∧
      m ≤ 2*(m+(B-m)%(9*m)) ∧ ∃ q, B=(m+(B-m)%(9*m))+9*m*q
    exact ⟨by omega,by omega,by omega,by omega,(B-m)/(9*m),by omega⟩

/-- The same admitted representative answers every synchronized meeting
question in the window. Above the displayed threshold it is also below
the original rank even at the full nonsparse price. -/
theorem finite_reduction {B n : ℕ} (bp : 0 < B) (room : 2^n ≤ 2*B) :
    let C:=repr B n
    0 < C ∧ C%9=B%9 ∧ C < 10*2^n ∧
      (17694810*2^n ≤ B → V C < V B) ∧ (∀ i ≤ n, Sync B i ↔ Sync C i) := by
  let C:=repr B n
  obtain ⟨pos,_,bound,access,q,form⟩:=shape bp room
  change B=C+9*2^n*q at form
  have phase : C%9=B%9 := by rw [form,show 9*2^n*q=9*(2^n*q) by ring];simp
  refine ⟨pos,phase,bound,fun h => ?_,fun i hi => ?_⟩
  · have weighted:=Nat.mul_lt_mul_of_pos_left bound (by decide : 0 < 1769481)
    have pay : 1769481*C < B := weighted.trans_le (by change 1769481*(10*2^n) ≤ B;omega)
    exact (rank_bounds C).2.trans_lt (pay.trans_le (rank_bounds B).1)
  · have cap:=(Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi).trans access
    have eq : 9*2^n*q=2^i*(9*2^(n-i)*q) := by
      rw [show 2^n=2^i*2^(n-i) by rw [←pow_add,show i+(n-i)=n by omega]];ring
    have id : B=C+2^i*(9*2^(n-i)*q) := form.trans (congrArg (C+·) eq)
    exact (Iff.of_eq (congrArg (fun b => Sync b i) id)).trans (OriginalMeetingCylinder.translate pos cap _)

private theorem first_on_class {b n z : ℕ} (bp : 0 < b) (clock : n ≤ b.log2+1)
    (first : FirstPair b (9*b-1) n z) (t : ℕ) :
    FirstPair (b+2^n*t) (9*(b+2^n*t)-1) n (z+shortcutSlope n b*t) := by
  have equality:=((window bp clock t n le_rfl).mpr (first.lower.trans first.upper.symm))
  have low : T^[n] (b+2^n*t)=z+shortcutSlope n b*t := by rw [shortcutIterate_add_pow,first.lower]
  refine ⟨low,equality.symm.trans low,?_⟩
  intro i early yes
  exact first.earlier i early ((window bp clock t i early.le).mp yes)

private theorem seed {b n z : ℕ} (atn : Sync b (n+1)) (early : ¬Sync b n)
    (value : T^[n+1] b=z) : FirstPair b (9*b-1) (n+1) z := by
  refine ⟨value,atn.symm.trans value,?_⟩
  intro i hi hit
  apply early
  change T^[n] b=T^[n] (9*b-1)
  rw [show n=(n-i)+i by omega,iterate_add_apply,iterate_add_apply,hit]

/-- These two complete dyadic classes contain the earlier actual simultaneous
sparse/fourth-residual witness and its lower-rank child. -/
theorem residual_classes (t : ℕ) :
    FirstPair (277412524330890+2^48*t) (9*(277412524330890+2^48*t)-1) 48
      (2505179764811+2541865828329*t) ∧
    FirstPair (7137796346+2^33*t) (9*(7137796346+2^33*t)-1) 33
      (26076055700+31381059609*t) := by
  have lo := first_on_class (b:=277412524330890) (n:=48) (by decide) (by decide)
    (seed (n:=47) (by unfold Sync;decide +kernel) (by unfold Sync;decide +kernel) (by decide +kernel : T^[48] 277412524330890=2505179764811)) t
  have hi := first_on_class (b:=7137796346) (n:=33) (by decide) (by decide)
    (seed (n:=32) (by unfold Sync;decide +kernel) (by unfold Sync;decide +kernel) (by decide +kernel : T^[33] 7137796346=26076055700)) t
  rw [show shortcutSlope 48 277412524330890=2541865828329 by decide +kernel] at lo
  rw [show shortcutSlope 33 7137796346=31381059609 by decide +kernel] at hi
  exact ⟨lo,hi⟩

theorem witness_address : B parameter=277412524330890+2^48*5202619 ∧
    C parameter=7137796346+2^33*421412218 := by decide +kernel

#print axioms finite_reduction
#print axioms residual_classes
end CollatzConjecture.OriginalMeetingRepresentative
