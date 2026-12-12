import Collatz.Community.Ledger.Row314Owner60WholePayment
import Collatz.Community.Ledger.Row314OwnGradeReplay
import Collatz.Community.Ledger.Row314SixGradeReplay
import Collatz.Community.Ledger.Row314OwnGradeBoundaryFacts

namespace CollatzConjecture.Row314Whole60ReplayCriterion

open Row314CommonRank (parent Guard Paid Below)
open Row314BatchPointed (Discounted Callback weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private guard_one from Collatz.Community.Ledger.Row314OwnTwoLift

private noncomputable abbrev stock :=
  Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale

/-- The first non-own ticket may be a five, or an actual six ticket may lead to it. -/
def FiveExit (b d : ℕ) : Prop :=
  d%2304=2098 ∧ (Row314OwnGradeReplay.Boundary b d ∨
    ∃ g, Row314OwnGradeReplay.Boundary b g ∧ g%4608=946 ∧ Row314SixGradeReplay.Boundary g d)

/-- The same physical six gate joins the two selected boundary witnesses. -/
def OwnReturn (b d : ℕ) : Prop :=
  d%576=82 ∧ ∃ g, Row314OwnGradeReplay.Boundary b g ∧ g%4608=946 ∧
    Row314SixGradeReplay.Boundary g d

/-- Boundary facts derived from the two fixed ticket catalogues. -/
private structure CatalogueFacts : Prop where
  firstKind {b g : ℕ} : b%576=82 → Row314OwnGradeReplay.Boundary b g →
    g%2304=2098 ∨ g%4608=946
  firstSixSize {b g : ℕ} : b%576=82 → Row314OwnGradeReplay.Boundary b g →
    g%4608=946 → g ≤ 2^157*b
  returnShield {b d : ℕ} : b%576=82 → OwnReturn b d → ¬Discounted d → Shield d

private theorem actual_catalogue : CatalogueFacts := by
  constructor
  · intro b g one hit
    exact (Row314OwnGradeBoundaryFacts.boundary_spec one hit).imp And.left And.left
  · intro b g one hit six
    rcases Row314OwnGradeBoundaryFacts.boundary_spec one hit with ⟨five,_⟩ | ⟨_,small⟩
    · omega
    · exact small.le
  · intro b d one hit _
    obtain ⟨oneD,g,first,six,last⟩ := hit
    exact Row314SixGradeReplay.boundary_own_shield six
      (Row314OwnGradeBoundaryFacts.boundary_six one first six) last oneD

/-- Exactly the guards in the existing Whole60 reduction. -/
structure Active (h : ℕ) : Prop where
  guard : Guard h
  callback : Callback h
  unpaid : ¬Paid weight h
  uncovered : ¬Row314BatchSeedCriterion.Covered h
  outside3247 : ¬∃ u : ℕ, parent h =
    3897238274136643644007641497808658+4158527794048706551609934865235968*u
  outside60 : ¬∃ t : ℕ, parent h =
    2225797782693413404164454470034+2406555436370779254403897491456*t

/-- False retains equal H1 returns. True may be used with the no-self certificate. -/
def ReturnSize (strict : Bool) (b d : ℕ) : Prop := if strict then b < d else b ≤ d

def Remaining (strict : Bool) (P : ℕ → Prop) : Prop :=
  ∀ h : ℕ, Active h → Below weight P (parent h) →
    (Discounted (parent h) → Q P (parent h)) ∧
    (¬Discounted (parent h) →
      (∀ d, FiveExit (parent h) d → weight (parent h) ≤ weight d → Q P d) ∧
      (∀ d, OwnReturn (parent h) d → ¬Discounted d → Shield d →
        ReturnSize strict (parent h) d → Q P d))

private theorem stock_shield {d : ℕ} (one : d%576=82) (live : Live d) (inside : Shield d) :
    stock d=2^30*d := by
  change ThreeRow314Price.weight ThreeRow224Closed.scale _ _ d = _
  rw [ThreeRow314Price.at_open314 live (by omega), Row314TwoFamilyPrice.off_six _ (by omega),
    Row314FlexiblePrice.at_low _ one inside]
  <;> rfl

private theorem unmarked_price {d : ℕ} (one : d%576=82) (live : Live d) (inside : Shield d)
    (unmarked : ¬Discounted d) : weight d=Row314CostedPointed.K*(2^30*d) := by
  classical
  calc
    weight d=Row314CostedPointed.K*stock d := Row314CostlyTerminalLift.at_retained unmarked
    _ = _ := by rw [stock_shield one live inside]

private theorem live_one {d : ℕ} (one : d%576=82) : Live d := by
  have addr : parent (2*(d/576)) = d := by unfold parent; omega
  exact addr ▸ (show Live (parent (2*(d/576))) from
    ⟨Or.inr (Or.inr ⟨_,rfl,guard_one (d/576)⟩),Or.inr (by unfold parent; omega)⟩)

private theorem root_price {h : ℕ} (guard : Guard h) (callback : Callback h)
    (unmarked : ¬Discounted (parent h)) :
    weight (parent h) = Row314CostedPointed.K*(2^30*parent h) := by
  have one := (Row314BatchPointed.only_height_one callback).1
  have live : Live (parent h) :=
    ⟨Or.inr (Or.inr ⟨h,rfl,guard⟩),Or.inr (by unfold parent; omega)⟩
  refine unmarked_price one live ?_ unmarked
  rcases callback with ⟨residual,_⟩ | marked
  · rcases residual.1 with ⟨_,shield⟩ | ⟨five,_⟩
    · exact shield
    · unfold parent at one
      omega
  · exact (unmarked marked).elim

/-- Use both concrete replay APIs at their actual selected addresses. Every
comparison purchased here uses the Below of the initial parent. -/
theorem comparison {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) {h : ℕ}
    (guard : Guard h) (callback : Callback h) (unmarked : ¬Discounted (parent h))
    (below : Below weight P (parent h))
    (five : ∀ d, FiveExit (parent h) d → weight (parent h) ≤ weight d → Q P d)
    (returned : ∀ d, OwnReturn (parent h) d → ¬Discounted d → Shield d →
      parent h ≤ d → Q P d) : Q P (parent h) := by
  classical
  have data := actual_catalogue
  have one := (Row314BatchPointed.only_height_one callback).1
  have root := root_price guard callback unmarked
  have positive : 0 < parent h := by unfold parent; omega
  have cash : 2^186*parent h < weight (parent h) := by
    rw [root,←Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right
      (by decide +kernel : (2:ℕ)^186 < Row314CostedPointed.K*2^30) positive
  have payFive (d : ℕ) (hit : FiveExit (parent h) d) : Q P d := by
    by_cases cheap : weight d < weight (parent h)
    · have phase := hit.1
      exact below d (by omega) (by omega) cheap
    · exact five d hit (Nat.le_of_not_gt cheap)
  apply Row314OwnGradeReplay.replay_of_leaves inv one
  intro g first
  rcases data.firstKind one first with fiveG | six
  · exact payFive g ⟨fiveG,Or.inl first⟩
  · apply Row314SixGradeReplay.replay_of_leaves inv six
    intro d last
    obtain ⟨kind,size⟩ := Row314SixGradeReplay.boundary_spec six last
    rcases kind with oneD | fiveD
    · have hit : OwnReturn (parent h) d := ⟨oneD,g,first,six,last⟩
      by_cases marked : Discounted d
      · have amount : weight d=d := Row314CostlyTerminalLift.at_discount marked
        have physical : d < 2^186*parent h := calc
          d < 2^29*g := size
          _ ≤ 2^29*(2^157*parent h) := Nat.mul_le_mul_left _ (data.firstSixSize one first six)
          _ = _ := by rw [←Nat.mul_assoc,←pow_add]
        exact below d (by omega) (by omega) (by rw [amount]; exact physical.trans cash)
      · have shield := data.returnShield one hit marked
        by_cases less : d < parent h
        · have amount := unmarked_price oneD (live_one oneD) shield marked
          apply below d (by omega) (by omega)
          rw [amount,root]
          exact Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left less (Nat.two_pow_pos 30)) (Nat.succ_pos _)
        · exact returned d hit marked shield (Nat.le_of_not_gt less)
    · exact payFive d ⟨fiveD,Or.inr ⟨g,first,six,last⟩⟩

private theorem criterion_with_size (strict : Bool)
    (noSelf : strict = true → ∀ {h d}, Active h → ¬Discounted (parent h) →
      OwnReturn (parent h) d → ¬Discounted d → d ≠ parent h) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining strict ReachesOne := by
  constructor
  · intro solved h active below
    have all := collatz_of_open_steps solved.1 solved.2
    have label (d : ℕ) (pos : 0 < d) : Q ReachesOne d :=
      iff_of_true (all d pos) (all (9*d-1) (by omega))
    constructor
    · intro marked
      exact label (parent h) (by unfold parent; omega)
    · intro unmarked
      constructor
      · intro d hit high
        have phase := hit.1
        exact label d (by omega)
      · intro d hit mark shield size
        have phase := hit.1
        exact label d (by omega)
  · intro frontier
    apply Row314Owner60WholePayment.open_steps_iff_remaining.mpr
    intro h guard callback unpaid uncovered outside3247 outside60 below
    have active : Active h := ⟨guard,callback,unpaid,uncovered,outside3247,outside60⟩
    have obligations := frontier h active below
    by_cases marked : Discounted (parent h)
    · exact obligations.1 marked
    · obtain ⟨five,returned⟩ := obligations.2 marked
      apply comparison invariant
        guard callback marked below five
      intro d hit unmarked shield le
      apply returned d hit unmarked shield
      by_cases enable : strict = true
      · have lt : parent h < d :=
          lt_of_le_of_ne le (fun same => noSelf enable active marked hit unmarked same.symm)
        simpa [ReturnSize,enable] using lt
      · have off : strict = false := by cases strict <;> simp_all
        simpa [ReturnSize,off] using le

theorem open_steps_iff :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining false ReachesOne :=
  criterion_with_size false (fun contra => by cases contra)

theorem open_steps_iff_strict_of_no_self
    (noSelf : ∀ {h d}, Active h → ¬Discounted (parent h) →
      OwnReturn (parent h) d → ¬Discounted d → d ≠ parent h) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining true ReachesOne :=
  criterion_with_size true (fun _ => noSelf)

#print axioms comparison
#print axioms open_steps_iff
#print axioms open_steps_iff_strict_of_no_self
end CollatzConjecture.Row314Whole60ReplayCriterion
