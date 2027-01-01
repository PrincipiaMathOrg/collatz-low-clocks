import Collatz.Community.Ledger.OriginalPhysicalNarrowSteps
import Collatz.Community.Ledger.OneFamilyEvenCoverLow0
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.OriginalAffineClockWindow
import Collatz.Reduction
namespace CollatzConjecture.OriginalSparseEvenCriterion
open Finset Function
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

def gate (k : ℕ):=10+288*k
def grade (k : ℕ):=k.log2/20
def clock (k : ℕ):=20*grade k+5
def Keep (k : ℕ):=gate k≤444^2*shortcutStep^[clock k] (gate k) ∨
  gate k≤444^2*shortcutStep^[clock k] (9*gate k-1)
instance (k : ℕ) : Decidable (Keep k) :=inferInstanceAs (Decidable (_ ∨ _))
theorem five (k : ℕ) : shortcutStep^[5] (gate k)=1+27*k ∧
    shortcutStep^[5] (9*gate k-1)=76+2187*k :=by
  let f : Form:=⟨10,288⟩
  have l:=endpoint_value f 5 k (by decide)
  have u:=endpoint_value (upper f) 5 k (by decide)
  rw [upper_value _ _ (by decide)] at u
  rw [show endpoint f 5=⟨1,27⟩ by decide_cbv] at l
  rw [show endpoint (upper f) 5=⟨76,2187⟩ by decide_cbv] at u
  exact ⟨l,u⟩

private theorem positive {x : ℕ} (pos : 0<x) (i : ℕ) : 0<shortcutStep^[i] x :=by
  obtain ⟨j,eq⟩:=exists_collatzIterate_eq_shortcutIterate i x
  rw [←eq];exact iterate_collatzStep_pos pos j
private theorem walk {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (x i : ℕ) :
    P x↔P (shortcutStep^[i] x) :=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

/-- At any omitted gate the literal even-cover induction uses strictly smaller gates on both sides. -/
theorem smaller {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (skip : ¬Keep k) (below : ∀ j,j<k → (P (gate j)↔P (9*gate j-1))) :
    P (gate k)↔P (9*gate k-1) :=by
  have xy {x : ℕ} (pos : 0<x) (price : 444^2*shortcutStep^[clock k] x<gate k) : P x↔P 1 :=by
    let y:=shortcutStep^[clock k] x
    have lim : 196609*y<gate k :=by dsimp [y];omega
    have sub:=EvenCoverCert.invariant_below_of_low0 inv y
      (fun j less=>below j (by unfold gate at lim;omega)) y (positive pos _) le_rfl
    exact (walk inv x _).trans sub
  have pos : 0<gate k :=by unfold gate;omega
  have l:=xy pos (lt_of_not_ge (fun high=>skip (.inl high)))
  have r:=xy (show 0<9*gate k-1 by omega) (lt_of_not_ge (fun high=>skip (.inr high)))
  exact l.trans r.symm

theorem all {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n))
    (paid : ∀ k,Keep k → (P (gate k)↔P (9*gate k-1))) (k : ℕ) : P (gate k)↔P (9*gate k-1) :=by
  induction k using Nat.strong_induction_on with
  | ind k ih=>
    by_cases tag : Keep k
    · exact paid k tag
    · exact smaller inv tag ih

theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n,0<n → (P n↔P 1)) ↔ ∀ k,Keep k → (P (gate k)↔P (9*gate k-1)) :=by
  constructor
  · intro yes k _
    have pos : 0<gate k :=by unfold gate;omega
    exact (yes _ pos).trans (yes _ (show 0<9*gate k-1 by omega)).symm
  · intro paid
    exact EvenCoverCert.invariant_of_low0 inv (all inv paid)

theorem collatz_iff : (∀ n,0<n → ReachesOne n) ↔
    ∀ k,Keep k → (ReachesOne (gate k)↔ReachesOne (9*gate k-1)) :=by
  have inv (n : ℕ) : ReachesOne n↔ReachesOne (shortcutStep n) :=by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  constructor
  · intro all k _
    have p : 0<gate k :=by unfold gate;omega
    exact ⟨fun _=>all _ (by omega),fun _=>all _ p⟩
  · intro paid
    exact EvenCoverCert.collatz_of_low0 (all inv paid)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ k,Keep k → (ReachesOne (gate k)↔ReachesOne (9*gate k-1)) :=
  (show (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ (∀ n,0<n → ReachesOne n) from
    ⟨fun h=>collatz_of_open_steps h.1 h.2,open_steps_of_collatz⟩).trans collatz_iff

theorem capacity {n : ℕ} (size : 3≤n) : 444^2*3^(20*n)≤4^(20*n) :=by
  induction n, size using Nat.le_induction with
  | base=>decide +kernel
  | succ n _ ih=>
    rw [Nat.mul_succ,pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul ih (Nat.pow_le_pow_left (by decide) 20)

def failed (n lo : ℕ) :=OriginalAffineClockWindow.bad gate 444 n lo 1 27 76 2187
theorem block {n lo : ℕ} (big : 3≤n) (size : (2:ℕ)^(20*n)≤lo) : (failed n lo).card≤4440*2^(19*n) :=
  OriginalAffineClockWindow.count (capacity big) (by intro v;unfold gate;omega) (by decide) (by decide)
    (by intro t;unfold gate;omega) (by intro t;unfold gate;omega)

theorem test {n lo v : ℕ} (inBlock : v<2^(20*n)) (gradeEq : grade (lo+v)=n) :
    Keep (lo+v) → v∈failed n lo :=by
  intro keep
  by_contra absent
  have costs:=OriginalAffineClockWindow.prices inBlock absent
  have clockEq : clock (lo+v)=20*n+5 :=by unfold clock;rw [gradeEq]
  rcases keep with l|r
  · rw [clockEq,Function.iterate_add_apply,(five _).1] at l
    exact costs.1.not_ge l
  · rw [clockEq,Function.iterate_add_apply,(five _).2] at r
    exact costs.2.not_ge r
#print axioms smaller
#print axioms criterion
#print axioms collatz_iff
#print axioms open_steps_iff
#print axioms block
#print axioms test
end CollatzConjecture.OriginalSparseEvenCriterion
