import Collatz.Community.Ledger.Row314CriticalOriginal
import Collatz.Community.Ledger.Row314BatchFloorDoubling
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314SharperInterval
import Collatz.Community.Ledger.Ray40IntervalGeometry

namespace CollatzConjecture.Row314PositiveFloor
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314CostedPointed (K)
open Row314LocalizedFootprints (LowDonors)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private stock Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

set_option maxRecDepth 90000
set_option maxHeartbeats 70000000
set_option exponentiation.threshold 8192

abbrev Ticket (c : ℕ) : Prop :=
  c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧
    Row314StratifiedPrice.Floor LowDonors c

theorem cap {c : ℕ} (paid : Ticket c) : old c ≤ K*c := by
  obtain ⟨five,nr,fl⟩ := paid
  classical
  by_cases dis : Discounted c
  · rw [show old c=c from Row314CostlyTerminalLift.at_discount dis]
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have fee : stock c=c := stock_floor five nr fl
  rw [show old c=K*stock c from Row314CostlyTerminalLift.at_retained dis,fee]

theorem line {P : ℕ → Prop} (inv : Inv P) (j a : ℕ) :
    P a ↔ P (shortcutStep^[j] a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply'];exact ih.trans (inv _)

/-- A translated comparison need only have its actual request on the Floor.
The center a can lie outside the priced progression. -/
theorem at_center {P : ℕ → Prop} (inv : Inv P) (z a j x p y q : ℕ)
    (test : 0 < a ∧ shortcutStep^[j] a=x ∧ shortcutSlope j a=3^p ∧
      shortcutStep^[j] (9*a-1)=y ∧ shortcutSlope j (9*a-1)*9=3^q)
    (hit : Q P (a+2^j*z)) : P (x+3^p*z) ↔ P (y+3^q*z) := by
  obtain ⟨pos,lo,sl,hi,sh⟩ := test
  have l := line inv j (a+2^j*z)
  have r := line inv j (9*(a+2^j*z)-1)
  have add : 9*(a+2^j*z)-1=9*a-1+2^j*(9*z) := by
    rw [Nat.mul_add,show 9*(2^j*z)=2^j*(9*z) by ring]
    omega
  rw [shortcutIterate_add_pow,lo,sl] at l
  have step : P (9*(a+2^j*z)-1) ↔ P (y+3^q*z) := by
    apply r.trans
    rw [add,shortcutIterate_add_pow,hi,← Nat.mul_assoc,sh]
  exact l.symm.trans (Iff.trans hit step)


def Pool (P : ℕ → Prop) (M : ℕ) : Prop :=
  ∀ c, 0 < c → c%9=1 → old c < M → Q P c

variable {P : ℕ → Prop} {M n w m : ℕ}

theorem cheap {c x : ℕ} (funds : Pool P M) (ticket : Ticket c)
    (small : c < 2^30*x) (budget : L*x ≤ M) : Q P c := by
  have five := ticket.1
  apply funds c (by omega) (by omega)
  have step := Nat.mul_lt_mul_of_pos_left small (show 0 < K from Nat.succ_pos _)
  rw [L,Nat.mul_assoc] at budget
  exact (cap ticket).trans_lt (step.trans_le budget)

theorem ticketA (u : ℕ) : Ticket (674009650+2^131*(9*u)) := by
  change Ticket (674009650+2722258935367507707706996859454145691648*(9*u))
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_23140,.b41472_23140Path,
    Row314JointInterior.b41472_23140[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (674009650+2722258935367507707706996859454145691648*(9*u))%1207959552=1881969202%1207959552
  omega

theorem ticketB (u : ℕ) : Ticket (674009650+2^130*(9*u)) := by
  change Ticket (674009650+1361129467683753853853498429727072845824*(9*u))
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_23140,.b41472_23140Path,
    Row314JointInterior.b41472_23140[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (674009650+1361129467683753853853498429727072845824*(9*u))%1207959552=1881969202%1207959552
  omega

theorem ticketC (u : ℕ) : Ticket (93473074+2^143*(9*u)) := by
  change Ticket (93473074+11150372599265311570767859136324180752990208*(9*u))
  refine ⟨by omega,by unfold Row314OwnThreeFourFive.Raised; omega,?_⟩
  apply Or.inl; apply Or.inr; apply Or.inl
  refine ⟨Row314JointInterior.b41472_100,.b41472_100Path,
    Row314JointInterior.b41472_100[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (93473074+11150372599265311570767859136324180752990208*(9*u))%38654705664=77402884402%38654705664
  omega


def Phase (P : ℕ → Prop) (x y : ℕ) : Prop :=
  (P (1+x) ↔ P (1+y)) ∧ (P (2+x) ↔ P (2+y))

theorem lower (inv : Inv P) (funds : Pool P M) (u : ℕ) (pos : 0 < u)
    (fit : L*(3^66*u) ≤ M) : Phase P (3^66*u) (3^65*u) := by
  have a := at_center inv (9*u) 674009650 131 1 63 1 64 (by decide +kernel)
    (cheap funds (ticketA u) (by norm_num <;> omega) fit)
  have b := at_center inv (9*u) 674009650 130 2 63 2 64 (by decide +kernel)
    (cheap funds (ticketB u) (by norm_num <;> omega) fit)
  rw [show 3^63*(9*u)=3^65*u by ring,show 3^64*(9*u)=3^66*u by ring] at a b
  exact ⟨a.symm,b.symm⟩

theorem cross (inv : Inv P) (funds : Pool P M) (u : ℕ) (pos : 0 < u)
    (fit : L*(3^76*u) ≤ M) : P (2+3^76*u) ↔ P (1+3^73*u) := by
  have a := at_center inv (9*u) 93473074 143 2 74 1 71 (by decide +kernel)
    (cheap funds (ticketC u) (by norm_num <;> omega) fit)
  rw [show 3^74*(9*u)=3^76*u by ring,show 3^71*(9*u)=3^73*u by ring] at a
  exact a

theorem weaken (le : n ≤ m) (fit : L*(3^m*w) ≤ M) : L*(3^n*w) ≤ M :=
  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 3) le))).trans fit

/-- Every induction step uses the initial absolute wallet. -/
theorem descend (inv : Inv P) (funds : Pool P M) (wp : 0 < w)
    (lo : 65 ≤ n) (fit : L*(3^n*w) ≤ M) : Phase P (3^n*w) (3^65*w) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
  clear lo
  induction d with
  | zero => exact ⟨Iff.rfl,Iff.rfl⟩
  | succ d ih =>
    have earlier := ih (weaken (by omega : 65+d ≤ 65+d.succ) fit)
    have next : L*(3^66*(3^d*w)) ≤ M := by
      rw [← Nat.mul_assoc (3^66),← pow_add,show 66+d=65+d.succ by omega]
      exact fit
    have e := lower inv funds (3^d*w) (by positivity) next
    rw [← Nat.mul_assoc (3^66),← Nat.mul_assoc (3^65),← pow_add,← pow_add,
      show 66+d=65+d.succ by omega] at e
    exact ⟨e.1.trans earlier.1,e.2.trans earlier.2⟩

theorem merge (inv : Inv P) (funds : Pool P M) (wp : 0 < w)
    {i j : ℕ} (ip : 65 ≤ i) (jp : 76 ≤ j)
    (room1 : L*(3^i*w) ≤ M) (room2 : L*(3^j*w) ≤ M) :
    P (1+3^i*w) ↔ P (2+3^j*w) := by
  have left := (descend inv funds wp ip room1).1
  have right := (descend inv funds wp (show 65 ≤ j by omega) room2).2
  have a := (descend inv funds wp (by decide : 65 ≤ 73) (weaken (by omega : 73 ≤ j) room2)).1
  have b := (descend inv funds wp (by decide : 65 ≤ 76) (weaken jp room2)).2
  have turn := cross inv funds w wp (weaken jp room2)
  exact (((left.trans a.symm).trans turn.symm).trans b).trans right.symm

theorem anchored (inv : Inv P) (funds : Pool P M) (wp : 0 < w) (lo : 65 ≤ n)
    (room : L*(3^n*w) ≤ M) (base : 2^2131*(2+3^65*w) ≤ M) :
    (P (1+3^n*w) ↔ P 1) ∧ (P (2+3^n*w) ↔ P 1) := by
  have small : Row314SharperInterval.A*(196609*(2+3^65*w)) ≤ M := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ Row314SharperInterval.arithmetic.2.2.2).trans base
  have root := Row314SharperInterval.interval Row314SharperInterval.old inv small funds
  have edge := descend inv funds wp lo room
  exact ⟨edge.1.trans (root _ (by omega) (by omega)),edge.2.trans (root _ (by omega) le_rfl)⟩

#print axioms cap
#print axioms at_center
#print axioms cheap
#print axioms lower
#print axioms cross
#print axioms descend
#print axioms merge
#print axioms anchored
end CollatzConjecture.Row314PositiveFloor
