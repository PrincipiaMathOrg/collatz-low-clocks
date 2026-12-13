import Collatz.Community.Ledger.Row314Whole60ReplayCriterion

namespace CollatzConjecture.Row314FourRoundEscape

open Row314CommonRank (parent)
open Row314Whole60ReplayCriterion (FiveExit OwnReturn)
open Row314OwnTwoLift (OwnOne)
open ThreeLowPairRank (Q)
open private five from Collatz.Community.Ledger.Row314CostedPointed
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

/-- An unrestricted numerical own-one replay, using the actual physical
Own/Six boundary and, in the five branch, the actual selected terminal. -/
def Step (b d : ℕ) : Prop :=
  b%576=82 ∧ (Row314Whole60ReplayCriterion.OwnReturn b d ∨
    ∃ j : ℕ, Row314Whole60ReplayCriterion.FiveExit b (Row314CommonRank.parent j) ∧
      Row314CostedPointed.terminal j d ∧ Row314OwnTwoLift.OwnOne d ∧
      d ≤ Row314CostedPointed.cap*Row314CommonRank.parent j)

/-- The concrete four-round arithmetic certificate is an explicit input.
Only the first three outputs are constrained relative to the initial b0. -/
def FourGrowth : Prop :=
  ∀ b0 b1 b2 b3 b4 : ℕ, Step b0 b1 → Step b1 b2 → Step b2 b3 → Step b3 b4 →
    b1≤b0 → b2≤b0 → b3≤b0 → b0<b4

/-- Arbitrarily far positive open multiplicative intervals with no failed
own-one comparison. The same fixed multiplier is used in every interval. -/
def CleanIntervals (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ a : ℕ, N≤a ∧ 0<a ∧
    ∀ d : ℕ, a<d → d<2^515*a → d%576=82 → ThreeLowPairRank.Q P d

private theorem step_one {b d : ℕ} (step : Step b d) : d%576=82 := by
  rcases step.2 with returned | ⟨j,exit,terminal,one,size⟩
  · exact returned.1
  · exact one.1

private theorem six_source_bound {b g : ℕ} (one : b%576=82)
    (first : Row314OwnGradeReplay.Boundary b g) (six : g%4608=946) :
    g<2^157*b := by
  rcases Row314OwnGradeBoundaryFacts.boundary_spec one first with small | small
  · have phase := small.1
    omega
  · exact small.2

private theorem return_bound {b d : ℕ} (one : b%576=82) (hit : OwnReturn b d) :
    d<2^186*b := by
  obtain ⟨phase,g,first,six,last⟩ := hit
  have size := (Row314SixGradeReplay.boundary_spec six last).2
  calc
    d < 2^29*g := size
    _ ≤ 2^29*(2^157*b) :=
      Nat.mul_le_mul_left _ (six_source_bound one first six).le
    _ = 2^186*b := by rw [←Nat.mul_assoc,←pow_add]

private theorem five_source_bound {b g : ℕ} (one : b%576=82) (hit : FiveExit b g) :
    g<2^186*b := by
  obtain ⟨phase,direct | ⟨s,first,six,last⟩⟩ := hit
  · rcases Row314OwnGradeBoundaryFacts.boundary_spec one direct with small | impossible
    · exact small.2.trans_le (Nat.mul_le_mul_right b
        (by decide +kernel : (2:ℕ)^147 ≤ 2^186))
    · have other := impossible.1
      omega
  · calc
      g < 2^29*s := (Row314SixGradeReplay.boundary_spec six last).2
      _ ≤ 2^29*(2^157*b) :=
        Nat.mul_le_mul_left _ (six_source_bound one first six).le
      _ = 2^186*b := by rw [←Nat.mul_assoc,←pow_add]

private theorem step_bound {b d : ℕ} (step : Step b d) : d<2^515*b := by
  obtain ⟨one,returned | ⟨j,exit,terminal,own,size⟩⟩ := step
  · exact (return_bound one returned).trans_le (Nat.mul_le_mul_right b
      (by decide +kernel : (2:ℕ)^186 ≤ 2^515))
  · have source := five_source_bound one exit
    calc
      d ≤ Row314CostedPointed.cap*parent j := size
      _ ≤ 2^329*parent j := Nat.mul_le_mul_right _
        (by decide +kernel : Row314CostedPointed.cap ≤ 2^329)
      _ < 2^329*(2^186*b) := Nat.mul_lt_mul_of_pos_left source (Nat.two_pow_pos 329)
      _ = 2^515*b := by rw [←Nat.mul_assoc,←pow_add]

/-- No Guard, Live, Residual, price, or Below premise occurs here. -/
private theorem replay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b : ℕ} (one : b%576=82) (buy : ∀ d,Step b d → Q P d) : Q P b := by
  have payFive (g : ℕ) (exit : FiveExit b g) : Q P g := by
    have phase := exit.1
    have address : parent (g/288)=g := by unfold parent; omega
    have branch : (g/288)%8=7 := by omega
    have atFive : FiveExit b (parent (g/288)) := by simpa only [address] using exit
    have paid : Q P (parent (g/288)) := by
      apply five inv branch
      intro d terminal own size
      exact buy d ⟨one,Or.inr ⟨g/288,atFive,terminal,own,size⟩⟩
    simpa only [address] using paid
  apply Row314OwnGradeReplay.replay_of_leaves inv one
  intro g first
  rcases Row314OwnGradeBoundaryFacts.boundary_spec one first with ⟨phase,_⟩ | ⟨six,_⟩
  · exact payFive g ⟨phase,Or.inl first⟩
  · apply Row314SixGradeReplay.replay_of_leaves inv six
    intro d last
    rcases (Row314SixGradeReplay.boundary_spec six last).1 with own | phase
    · exact buy d ⟨one,Or.inl ⟨own,g,first,six,last⟩⟩
    · exact payFive d ⟨phase,Or.inr ⟨g,first,six,last⟩⟩

private theorem failed_step {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    {b : ℕ} (one : b%576=82) (failed : ¬Q P b) :
    ∃ d : ℕ,Step b d ∧ ¬Q P d := by
  classical
  by_contra absent
  apply failed
  apply replay inv one
  intro d step
  by_contra bad
  exact absent ⟨d,step,bad⟩

/-- Stop at the first growing failed output. Its predecessor is still at
most the initial b, so the bound is one multiplier, not its fourth power. -/
theorem failure_escape {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (growth : FourGrowth) {b : ℕ} (one : b%576=82) (failed : ¬ThreeLowPairRank.Q P b) :
    ∃ d : ℕ,d%576=82 ∧ ¬ThreeLowPairRank.Q P d ∧ b<d ∧ d<2^515*b := by
  classical
  obtain ⟨b1,s1,f1⟩ := failed_step inv one failed
  by_cases g1 : b<b1
  · exact ⟨b1,step_one s1,f1,g1,step_bound s1⟩
  have l1 : b1≤b := Nat.le_of_not_gt g1
  obtain ⟨b2,s2,f2⟩ := failed_step inv (step_one s1) f1
  by_cases g2 : b<b2
  · exact ⟨b2,step_one s2,f2,g2,
      (step_bound s2).trans_le (Nat.mul_le_mul_left _ l1)⟩
  have l2 : b2≤b := Nat.le_of_not_gt g2
  obtain ⟨b3,s3,f3⟩ := failed_step inv (step_one s2) f2
  by_cases g3 : b<b3
  · exact ⟨b3,step_one s3,f3,g3,
      (step_bound s3).trans_le (Nat.mul_le_mul_left _ l2)⟩
  have l3 : b3≤b := Nat.le_of_not_gt g3
  obtain ⟨b4,s4,f4⟩ := failed_step inv (step_one s3) f3
  exact ⟨b4,step_one s4,f4,growth b b1 b2 b3 b4 s1 s2 s3 s4 l1 l2 l3,
    (step_bound s4).trans_le (Nat.mul_le_mul_left _ l3)⟩

/-- A clean interval beyond any proposed failure blocks the finite ascent
of failed points at the first crossing. The descent measure is a-b. -/
theorem all_iff_clean {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (growth : FourGrowth) :
    (∀ b : ℕ,b%576=82 → ThreeLowPairRank.Q P b) ↔ CleanIntervals P := by
  constructor
  · intro all N
    refine ⟨N+1,by omega,by omega,?_⟩
    intro d lower upper one
    exact all d one
  · intro bands b one
    classical
    by_contra bad
    obtain ⟨a,bounded,positive,clean⟩ := bands b
    have stop : ∀ n x : ℕ,a-x=n → x≤a → x%576=82 → ¬Q P x → False := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro x distance inside phase failed
        obtain ⟨d,own,failedD,grows,small⟩ := failure_escape inv growth phase failed
        by_cases stay : d≤a
        · exact ih (a-d) (by omega) d rfl stay own failedD
        · have crossed : a<d := Nat.lt_of_not_ge stay
          exact failedD (clean d crossed
            (small.trans_le (Nat.mul_le_mul_left _ inside)) own)
    exact stop (a-b) b rfl bounded one bad

/-- The final global equivalence uses the accepted original Whole60
criterion. There is no budget premise in failure propagation or clean bands. -/
theorem open_steps_iff_clean (growth : FourGrowth) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ CleanIntervals ReachesOne := by
  constructor
  · intro solved
    apply (all_iff_clean invariant growth).mp
    intro b one
    have all := collatz_of_open_steps solved.1 solved.2
    exact iff_of_true (all b (by omega)) (all (9*b-1) (by omega))
  · intro bands
    have all := (all_iff_clean invariant growth).mpr bands
    apply Row314Owner60WholePayment.open_steps_iff_remaining.mpr
    intro h guard callback unpaid uncovered outside3247 outside60 below
    exact all (parent h) (Row314BatchPointed.only_height_one callback).1

#print axioms failure_escape
#print axioms all_iff_clean
#print axioms open_steps_iff_clean
end CollatzConjecture.Row314FourRoundEscape
