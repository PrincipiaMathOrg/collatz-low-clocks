import Collatz.Community.Ledger.OneFamilySparseEarlierReturn
import Collatz.Community.Ledger.OneFamilyResidual

namespace CollatzConjecture.OneFamilySparseReturnWalk
open OneFamilyChainEndToEnd TriplingOneFamilySparseRequests
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

/-- Each comparison is connected by literal ordinary contacts and a numerical decrease. -/
structure Link (a b x y : ℕ) : Prop where
  positive : 0 < y
  price : b*y ≤ a*x
  contact : ∃ (l k : ℕ) (swap : Bool),
    shortcutStep^[l] x = shortcutStep^[k] (if swap then 9*y-1 else y) ∧
    shortcutStep^[l] (9*x-1) = shortcutStep^[k] (if swap then y else 9*y-1)

inductive Walk (a b : ℕ) : ℕ → ℕ → ℕ → Prop where
  | stay (x : ℕ) : Walk a b 0 x x
  | via {n x y z : ℕ} : Link a b x y → Walk a b n y z → Walk a b (n+1) x z

theorem link_labels {a b x y : ℕ} (link : Link a b x y) {P : ℕ → Prop}
    (inv : ∀ v,P v↔P (shortcutStep v)) : Q P x ↔ Q P y := by
  obtain ⟨l,k,s,lo,hi⟩ := link.contact
  have left := label_iterate inv l x
  have right := label_iterate inv l (9*x-1)
  rw [lo] at left
  rw [hi] at right
  cases s
  · exact iff_congr (left.trans (label_iterate inv k y).symm) (right.trans (label_iterate inv k (9*y-1)).symm)
  · exact (iff_congr (left.trans (label_iterate inv k (9*y-1)).symm) (right.trans (label_iterate inv k y).symm)).trans Iff.comm

theorem transport {a b n x z : ℕ} (w : Walk a b n x z) {P : ℕ → Prop}
    (inv : ∀ v,P v↔P (shortcutStep v)) : Q P x ↔ Q P z := by
  induction w with
  | stay => exact Iff.rfl
  | via step _ ih => exact (link_labels step inv).trans ih

theorem bound {a b n x z : ℕ} (w : Walk a b n x z) : b^n*z ≤ a^n*x := by
  induction w with
  | stay => simp
  | @via n x y z step _ ih =>
    calc b^(n+1)*z = b*(b^n*z) := by rw [pow_succ]; ac_rfl
         _ ≤ b*(a^n*y) := Nat.mul_le_mul_left _ ih
         _ = a^n*(b*y) := by ac_rfl
         _ ≤ a^n*(a*x) := Nat.mul_le_mul_left _ step.price
         _ = a^(n+1)*x := by rw [pow_succ]; ac_rfl

theorem funded {a b n x z : ℕ} (w : Walk a b n x z) (pa : 0<a) (pz : 0<z)
    (gain : 1769481 * a^n ≤ b^n) : OneFamilySparseEarlierReturn.Funded x := by
  intro B budget P inv below
  have lim : a^n*(1769481*z) ≤ a^n*x := calc
    a^n*(1769481*z) = (1769481*a^n)*z := by ac_rfl
    _ ≤ b^n*z := Nat.mul_le_mul_right _ gain
    _ ≤ a^n*x := bound w
  have cheap : 1769481*z ≤ x := Nat.le_of_mul_le_mul_left lim (pow_pos pa _)
  have rankBound : B≤V B := by unfold V rank; split <;> omega
  have low := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below pz
    (show 196609*z≤V B by omega)
  have high := interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (show 0<9*z-1 by omega)
    (show 196609*(9*z-1)≤V B by omega)
  exact (transport w inv).mpr (low.trans high.symm)

/-- A checkable condition on the raw buyer with no intermediate issuance hypothesis. -/
def HasRun (x : ℕ) : Prop := ∃ z, 0<z ∧ Walk 345029 363317 279 x z

theorem original {x : ℕ} (run : HasRun x) : OneFamilySparseEarlierReturn.Funded x := by
  obtain ⟨z,hz,w⟩ := run
  exact funded w (by decide) hz (by decide +kernel)

theorem remaining_iff (R : ℕ → Prop) : StepOn R ↔ StepOn (fun x => R x ∧ ¬HasRun x) := by
  constructor
  · intro base P inv x pos src h below
    exact base P inv x pos src h.1 below
  · intro left P inv x pos src h below
    by_cases run : HasRun x
    · exact original run x (by rfl) P inv below
    · exact left P inv x pos src ⟨h,run⟩ below

theorem residual : StepOn Residual4 ↔ StepOn (fun x => Residual4 x ∧ ¬HasRun x) :=
  remaining_iff Residual4

#print axioms funded
#print axioms original
#print axioms residual
end CollatzConjecture.OneFamilySparseReturnWalk
