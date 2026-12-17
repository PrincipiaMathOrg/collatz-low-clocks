import Collatz.Community.Ledger.OneFamilySparseMaximalSubrows

namespace CollatzConjecture.OneFamilySparseJointSiblings
open OneFamilySparseMaximalSubrows (Row)
open OneFamilyResidual (StepOn)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)
open TriplingFullHorizonResidual (Residual4)
open HeightOneSparseJacobiOriginal (Accepts)
open private contact label coeff affine from Collatz.Community.Ledger.OneFamilySparseTwoSiblings

def base : Row → ℕ | .first => 559128018826 | .second => 20911358738314
def stride : Row → ℕ | .first => 2028908190892032 | .second => 24346898290704384
def clock : Row → ℕ | .first => 25 | .second => 29
def cheap (r : Row) (q : ℕ) := base r + stride r*q

/-- The raw paper cofactors are 17+65536q and 55+65536q respectively. -/
theorem original_cheap (r : Row) (q : ℕ) :
    cheap r q = match r with
      | .first => 288*(113994523+107495424*(17+65536*q))+298
      | .second => 288*(1661904667+1289945088*(55+65536*q))+298 := by
  cases r <;> simp [cheap,base,stride] <;> omega

/-- The lower and upper cheap ports meet at the same physical clock. -/
theorem meeting (r : Row) (q : ℕ) :
    shortcutStep^[clock r] (cheap r q) = shortcutStep^[clock r] (9*cheap r q-1) := by
  have pos : 0 < base r := by cases r <;> decide
  have eqn : 9*cheap r q-1 = (9*base r-1)+(9*stride r)*q := by
    simp only [cheap,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [eqn]
  cases r <;> apply contact <;> decide +kernel

private theorem penultimate (r : Row) (q : ℕ) :
    shortcutStep^[clock r-1] (9*cheap r q-1) < shortcutStep^[clock r-1] (cheap r q) := by
  have pos : 0 < base r := by cases r <;> decide
  have eqn : 9*cheap r q-1 = (9*base r-1)+(9*stride r)*q := by
    simp only [cheap,Nat.mul_add,←Nat.mul_assoc]
    omega
  rw [eqn,cheap,affine _ _ _ _ (by cases r <;> decide +kernel),
                 affine _ _ _ _ (by cases r <;> decide +kernel)]
  apply Nat.add_lt_add_of_lt_of_le
  · cases r <;> decide +kernel
  · apply Nat.mul_le_mul_right
    cases r <;> decide +kernel

theorem first_meeting (r : Row) (q j : ℕ) (early : j<clock r) :
    shortcutStep^[j] (cheap r q) ≠ shortcutStep^[j] (9*cheap r q-1) := by
  intro h
  have eqn := congrArg (shortcutStep^[clock r-1-j]) h
  have k : clock r-1-j+j=clock r-1 := by omega
  rw [←Function.iterate_add_apply,←Function.iterate_add_apply,k] at eqn
  exact (penultimate r q).ne eqn.symm

theorem comparison {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : Row) (q : ℕ) :
    Q P (cheap r q) :=
  (label inv (clock r) _).trans ((Iff.of_eq (congrArg P (meeting r q))).trans (label inv (clock r) _).symm)

def Hits (b : ℕ) : Prop := ∃ r : Row, Accepts b (base r) (stride r)

theorem reading (r : Row) (b : ℕ) : Accepts b (base r) (stride r) ↔ ∃ q, b=cheap r q := by
  cases r with
  | first => exact HeightOneSparseJacobiOriginal.actual_membership b _ 35 10
  | second => exact HeightOneSparseJacobiOriginal.actual_membership b _ 37 11

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (h : Hits b) :
    Q P b := by
  obtain ⟨r,flag⟩ := h
  obtain ⟨q,rfl⟩ := (reading r b).mp flag
  exact comparison inv r q

theorem original_step : StepOn Hits := by
  intro P inv b _ _ seen _
  exact pay inv seen

theorem remaining : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Hits b) := by
  constructor
  · intro all P inv b pos live h below
    exact all P inv b pos live h.1 below
  · intro rest P inv b pos live h below
    by_cases seen : Hits b
    · exact pay inv seen
    · exact rest P inv b pos live ⟨h,seen⟩ below

def highIndex (r : Row) (n : ℕ) := (match r with | .first => 33711 | .second => 7911)+65536*n
def cheapIndex (r : Row) (n : ℕ) := match r with | .first => 375+729*n | .second => 264+2187*n

theorem same_sibling (r : Row) (n : ℕ) :
    OneFamilySparseMaximalSubrows.sibling r (highIndex r n) = cheap r (cheapIndex r n) := by
  cases r <;> simp [OneFamilySparseMaximalSubrows.sibling, OneFamilySparseMaximalSubrows.source,
                     OneFamilySparseMaximalSubrows.profile,highIndex,cheapIndex,cheap,base,stride] <;> omega

private theorem advance (k : ℕ) {x y i j : ℕ} (h : shortcutStep^[i] x = shortcutStep^[j] y) :
    shortcutStep^[k+i] x = shortcutStep^[k+j] y := by
  simpa only [Function.iterate_add_apply] using congrArg (shortcutStep^[k]) h

/-- The common source meets the high buyer's genuinely smaller upper sender.
The paired clocks are 20/42 on the first row and 24/49 on the second row. -/
theorem source_meeting (r : Row) (n : ℕ) :
    shortcutStep^[clock r-5] (OneFamilySparseMaximalSubrows.source r (highIndex r n)) =
    shortcutStep^[clock r-15+(OneFamilySparseMaximalSubrows.profile r).upperClock]
      (OneFamilySparseMaximalSubrows.upSender r (highIndex r n)) := by
  have lo := advance (clock r-10) (OneFamilySparseMaximalSubrows.sibling_lower r (highIndex r n))
  have hi := advance (clock r-15) ((OneFamilySparseMaximalSubrows.sibling_upper r (highIndex r n)).trans
    (OneFamilySparseMaximalSubrows.upper_clock r (highIndex r n)).symm)
  rw [same_sibling,show clock r-10+10=clock r by cases r <;> decide,
      show clock r-10+5=clock r-5 by cases r <;> decide] at lo
  rw [same_sibling,show clock r-15+15=clock r by cases r <;> decide] at hi
  exact lo.symm.trans ((meeting r _).trans hi)

theorem smaller_sender (r : Row) (n : ℕ) :
    0 < OneFamilySparseMaximalSubrows.upSender r (highIndex r n) ∧
    OneFamilySparseMaximalSubrows.upSender r (highIndex r n) <
      OneFamilySparseMaximalSubrows.source r (highIndex r n) := by
  obtain ⟨_,_,pos,cash,cap⟩ := OneFamilySparseMaximalSubrows.prices r (highIndex r n)
  exact ⟨pos,by omega⟩

/-- A least ordinary counterexample cannot be the common source of this pair.
No rank, Below, or assertion of global convergence is used. -/
theorem source_if_earlier {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : Row) (n : ℕ)
    (prior : ∀ y, 0<y → y<OneFamilySparseMaximalSubrows.source r (highIndex r n) → P y) :
    P (OneFamilySparseMaximalSubrows.source r (highIndex r n)) := by
  by_contra failed
  obtain ⟨_,_,lower,upper⟩ := OneFamilySparseMaximalSubrows.exact_separator inv r (highIndex r n) failed prior
  rw [same_sibling] at lower upper
  exact lower ((comparison inv r (cheapIndex r n)).mpr upper)

/-- Below at the high buyer pays both high arms. The joint upper contact and
cheap synchronous comparison pay both cheap arms with the same hypothesis. -/
theorem both_buyers {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (r : Row) (n : ℕ)
    (below : TriplingAgreementBelowWith V P (OneFamilySparseMaximalSubrows.buyer r (highIndex r n))) :
    (P (OneFamilySparseMaximalSubrows.buyer r (highIndex r n)) ↔ P 1) ∧
    (P (9*OneFamilySparseMaximalSubrows.buyer r (highIndex r n)-1) ↔ P 1) ∧
    (P (cheap r (cheapIndex r n)) ↔ P 1) ∧ (P (9*cheap r (cheapIndex r n)-1) ↔ P 1) := by
  have flag : OneFamilySparseMaximalSubrows.Hits (OneFamilySparseMaximalSubrows.buyer r (highIndex r n)) :=
    ⟨r,(OneFamilySparseMaximalSubrows.reading _ r).mpr ⟨_,rfl⟩⟩
  obtain ⟨highL,highU⟩ := OneFamilySparseMaximalSubrows.pay inv flag below
  have h := OneFamilySparseMaximalSubrows.sibling_upper r (highIndex r n)
  rw [same_sibling] at h
  have cheapU := (label inv 15 _).trans ((Iff.of_eq (congrArg P h)).trans ((label inv 26 _).symm.trans highU))
  exact ⟨highL,highU,(comparison inv r _).trans cheapU,cheapU⟩

#print axioms meeting
#print axioms first_meeting
#print axioms reading
#print axioms original_step
#print axioms source_meeting
#print axioms smaller_sender
#print axioms remaining
#print axioms source_if_earlier
#print axioms both_buyers
end CollatzConjecture.OneFamilySparseJointSiblings
