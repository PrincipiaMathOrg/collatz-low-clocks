import Collatz.Community.Ledger.Row314Ray40ThreeGates
import Collatz.Community.Ledger.Row314PairedSeparation
import Collatz.Community.Ledger.TriplingProfile214Core
import Collatz.Community.Ledger.Thin43Transport

namespace CollatzConjecture.Row314SourceOrbitArithmetic

def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i+1, n => odds i (step n) + n % 2

private theorem step_shift (n t : ℕ) :
    step (n + 2*t) = step n + (if n%2=0 then t else 3*t) := by
  have same : (n+2*t)%2 = n%2 := by omega
  simp only [step, same]
  split <;> omega

theorem iterate_shift (i n t : ℕ) :
    (step^[i]) (n+2^i*t) = (step^[i]) n + 3^(odds i n)*t := by
  induction i generalizing n t with
  | zero => simp [odds]
  | succ i ih =>
    have rewrite : n + 2^(i+1)*t = n + 2*(2^i*t) := by rw [pow_succ]; ring
    rw [rewrite, Function.iterate_succ_apply, step_shift]
    rw [Function.iterate_succ_apply]
    by_cases even : n%2=0
    · rw [ite_eq_left even, ih]
      simp [odds, even]
    · have odd : n%2=1 := by omega
      rw [ite_eq_right even, show 3*(2^i*t) = 2^i*(3*t) by ring, ih]
      simp only [odds, odd, pow_succ]
      ring

end CollatzConjecture.Row314SourceOrbitArithmetic

namespace CollatzConjecture.Row314SourceOrbitExclusion

open Row314ExternalBudget (External previous)
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314TwoFamilyIndependentPointed (fee)
open Row314ResidualBuyerRank (Source Live)
open Row314CommonRank (parent Guard)
open Row314SmallerTransfers (Meets)
open ThreeLowPairRank (Q)
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def index (t : ℕ) : ℕ := 7+2^23*t
abbrev externalHelper (t : ℕ) : ℕ := parent (index t)

theorem address (t : ℕ) : externalHelper t = 2098+9*2^28*t := by
  unfold externalHelper parent index
  omega

theorem structural_guard (t : ℕ) : Guard (index t) := by
  change ¬ (2^6 ∣ 46+162*index t ∨ 2^7 ∣ 56+216*index t ∨
    ∃ g w : ℕ, 3*externalHelper t=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19)
  rintro (lo|hi|⟨g,w,eq,_⟩)
  · obtain ⟨s,hs⟩ := lo
    unfold index at hs
    omega
  · obtain ⟨s,hs⟩ := hi
    unfold index at hs
    omega
  · have div : (256:ℕ) ∣ 4^(g+11)*w := by
      rw [pow_add]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : (256:ℕ) ∣ 4^11) _) _
    obtain ⟨s,hs⟩ := div
    rw [hs,address] at eq
    omega

theorem external_helper_facts (t : ℕ) :
    0<externalHelper t ∧ externalHelper t%9=1 ∧ External (externalHelper t) ∧
      externalHelper t % 288=82 := by
  unfold External
  rw [address]
  omega

theorem original_fee_floor (t : ℕ) : externalHelper t ≤ previous (externalHelper t) := by
  classical
  obtain ⟨_,_,outside,row⟩ := external_helper_facts t
  have live : ThreeRow224Price.Live (externalHelper t) :=
    ⟨Or.inr (Or.inr ⟨index t,rfl,structural_guard t⟩),Or.inr row⟩
  have noMark : ¬Thin43Transport.Mark (externalHelper t) := fun hit => outside hit.1.1
  have orig : old (externalHelper t) =
      Row314OwnTwoLift.subsetFee Thin43Transport.Mark fee K (externalHelper t) *
        externalHelper t := ThreeRow314Price.at_open314 live row
  rw [Row314OwnTwoLift.subsetFee, ite_eq_right noMark] at orig
  apply Row314PrepaidRank.physical
  rw [orig]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos _) (positive _))

theorem ordinary_merge (t : ℕ) : Meets (externalHelper t) (9*externalHelper t-1) := by
  have arith : (Row314SourceOrbitArithmetic.step^[28]) (externalHelper t) =
      (Row314SourceOrbitArithmetic.step^[28]) (9*externalHelper t-1) := by
    have lower : externalHelper t=2098+2^28*(9*t) := by rw [address]; ring
    have upper : 9*externalHelper t-1=18881+2^28*(81*t) := by rw [address]; omega
    rw [upper,lower,Row314SourceOrbitArithmetic.iterate_shift,
      Row314SourceOrbitArithmetic.iterate_shift]
    have base :
        (Row314SourceOrbitArithmetic.step^[28]) 2098=38 ∧
        Row314SourceOrbitArithmetic.odds 28 2098=14 ∧
        (Row314SourceOrbitArithmetic.step^[28]) 18881=38 ∧
        Row314SourceOrbitArithmetic.odds 28 18881=12 := by decide +kernel
    rw [base.1,base.2.1,base.2.2.1,base.2.2.2]
    ring
  have stepEq : Row314SourceOrbitArithmetic.step=shortcutStep :=
    funext TriplingProfile214.stepN_eq
  exact ⟨28,28,by simpa only [stepEq] using arith⟩

theorem external_purchased_of_ordinary_meet {b : ℕ} (phase : b%576=82)
    (meet : Meets b (9*b-1)) : Row314ExternalBudget.Purchased b := by
  let c := externalHelper (previous b)
  obtain ⟨pos,unit,external,_⟩ := external_helper_facts (previous b)
  have denied : ¬previous c<previous b := by
    have addressBound : previous b≤c := by dsimp [c]; rw [address]; omega
    exact Nat.not_lt_of_ge (addressBound.trans (original_fee_floor (previous b)))
  have supports : Row314CertifiedBudgetRank.Supports previous c (previous b) := by
    intro P inv _
    exact meet_labels inv (ordinary_merge (previous b))
  have bought : Row314ExternalBudget.rank c<Row314ExternalBudget.rank b :=
    (Row314CertifiedBudgetRank.purchase_iff (fun ext => ext phase) external denied).mpr supports
  exact ⟨c,pos,unit,external,denied,bought,fun _ inv _ => meet_labels inv meet⟩

theorem source_arms_disjoint {h : ℕ} (source : Source h) :
    ¬Meets (parent h) (9*parent h-1) := by
  intro meet
  have live : Live (parent h) := ⟨h,rfl,source⟩
  exact source.external (external_purchased_of_ordinary_meet
    (Row314ResidualBuyerRank.live_facts live).1 meet)

theorem source_implies_counterexample {h : ℕ} (source : Source h) :
    ∃ n, 0<n ∧ ¬ReachesOne n := by
  classical
  by_cases lower : ReachesOne (parent h)
  · refine ⟨9*parent h-1, by unfold parent; omega,?_⟩
    intro upper
    obtain ⟨i,first⟩ := (reachesOne_iff_shortcut _).mp lower
    obtain ⟨j,second⟩ := (reachesOne_iff_shortcut _).mp upper
    exact source_arms_disjoint source ⟨i,j,first.trans second.symm⟩
  · exact ⟨parent h,by unfold parent; omega,lower⟩

theorem empty_source_iff_open_steps :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ (∀ h, ¬Source h) := by
  constructor
  · rintro ⟨noCycle,noDivergence⟩ h source
    obtain ⟨n,pos,away⟩ := source_implies_counterexample source
    exact away (collatz_of_open_steps noCycle noDivergence n pos)
  · intro empty
    apply Row314Ray40ThreeGates.open_steps_iff.mpr
    intro h source
    exact (empty h source).elim

#print axioms empty_source_iff_open_steps
#print axioms structural_guard
#print axioms original_fee_floor
#print axioms ordinary_merge
#print axioms external_purchased_of_ordinary_meet
#print axioms source_arms_disjoint
#print axioms source_implies_counterexample

end CollatzConjecture.Row314SourceOrbitExclusion
