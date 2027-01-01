import Collatz.Community.Ledger.SublinearPhiGainDichotomy
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.PeriodThreeSparseSources

/-! Connect the class-discount arithmetic to the genuine one-family sparse set and
its ranked comparison. The shortcut-invariant comparison hypotheses stay explicit. -/
namespace CollatzConjecture.SublinearPhiCatalogueBridge

open SublinearPhiGainDichotomy (SRow H VH Below exampleBuyer exampleHelper)
open TriplingMersenneSupport (S paperRequests)
open TriplingOneFamilySparseRequests (Q rank rank_at_sparse sparse_profile)
open OneFamilyChainEndToEnd (V StepOnS)

theorem actual_row {B : ℕ} (s : S B) : SRow B :=
  sparse_profile (fuel := Nat.size) (rays := paperRequests) s

theorem actual_rank_at_S {B : ℕ} (s : S B) : V B = B :=
  rank_at_sparse (fuel := Nat.size) (rays := paperRequests) s

theorem actual_rank_off_S {c : ℕ} (s : ¬S c) : V c = 1769481 * c := by
  change ¬(TriplingOneFamilySparseRequests.sparse Nat.size paperRequests c = true) at s
  change (if TriplingOneFamilySparseRequests.sparse Nat.size paperRequests c = true
    then c else 9*196609*c) = 1769481*c
  simp only [ite_eq_right s]

theorem actual_rank_floor (c : ℕ) : c ≤ V c := by
  by_cases s : S c
  · rw [actual_rank_at_S s]
  · rw [actual_rank_off_S s]
    exact Nat.le_mul_of_pos_left _ (by decide)

private theorem discount_at_S {B : ℕ} (s : S B) : VH B = B := by
  have nh : ¬H B := fun h => SublinearPhiGainDichotomy.H_disjoint_S h (actual_row s)
  simp [VH, SublinearPhiGainDichotomy.phiH, nh]

theorem replay_actual {B c : ℕ} (s : S B) (afford : V c < V B) : VH c < VH B := by
  rw [actual_rank_at_S s] at afford
  exact SublinearPhiGainDichotomy.discount_below_size (actual_row s)
    ((actual_rank_floor c).trans_lt afford)

/-- The exact set of new comparisons: an off-S unit in the ordinary size interval
or an H unit in the square-root window above it. Both must be unaffordable at V. -/
theorem extra_iff {B c : ℕ} (s : S B) :
    (VH c < VH B ∧ V B ≤ V c) ↔
      ¬S c ∧ B ≤ 1769481*c ∧ (c < B ∨ H c ∧ B ≤ c ∧ c-B < Nat.sqrt c) := by
  rw [actual_rank_at_S s]
  by_cases sc : S c
  · rw [actual_rank_at_S sc, discount_at_S sc, discount_at_S s]
    simp only [sc, not_true_eq_false, false_and, iff_false]
    exact fun ⟨gain, order⟩ => (not_lt_of_ge (by exact_mod_cast order : (B : ℤ) ≤ c)) gain
  · rw [actual_rank_off_S sc]
    simp only [sc, not_false_eq_true, true_and]
    constructor
    · intro ⟨gain, price⟩
      refine ⟨price, ?_⟩
      by_cases small : c < B
      · exact Or.inl small
      · have le : B ≤ c := Nat.le_of_not_gt small
        have hc : H c := by
          by_contra nh
          rw [discount_at_S s] at gain
          simp only [VH, SublinearPhiGainDichotomy.phiH, ite_eq_right nh, add_zero] at gain
          exact (not_lt_of_ge (by exact_mod_cast le : (B : ℤ) ≤ c)) gain
        exact Or.inr ⟨hc, le,
          (SublinearPhiGainDichotomy.discount_gain_iff (actual_row s) hc le).mp gain⟩
    · rintro ⟨price, small | ⟨hc, le, gap⟩⟩
      · exact ⟨SublinearPhiGainDichotomy.discount_below_size (actual_row s) small, price⟩
      · exact ⟨(SublinearPhiGainDichotomy.discount_gain_iff (actual_row s) hc le).mpr gap, price⟩

/-- Every actual sparse buyer already has a new unit below it outside H. -/
theorem extra_below_outside_H {B : ℕ} (s : S B) :
    let c := B - 9
    0 < c ∧ c % 9 = 1 ∧ ¬H c ∧ VH c < VH B ∧ V B ≤ V c := by
  dsimp only
  have row : B % 144 = 10 := actual_row s
  have positive : 0 < B-9 := by omega
  have small : B-9 < B := by omega
  have modOne : (B-9)%144=1 := by omega
  have unit : (B-9)%9=1 := by omega
  have notSparse : ¬S (B-9) := fun h => by
    have bad : (B-9)%144=10 := actual_row h
    omega
  have outside : ¬H (B-9) := by
    change (B-9)%576 ≠ 82
    omega
  have smallPrice : B ≤ 10 * (B-9) := by omega
  have price : B ≤ 1769481 * (B-9) :=
    smallPrice.trans (Nat.mul_le_mul_right (B-9) (by decide))
  exact ⟨positive, unit, outside, (extra_iff s).2 ⟨notSparse, price, Or.inl small⟩⟩

/-- Above any sufficiently large genuine S buyer there is a new H unit of
arbitrarily prescribed minimum size excess. -/
theorem gain_at_large_S {B : ℕ} (s : S B) (N : ℕ)
    (large : (576*(N+2)+1)^2 ≤ B) : ∃ c : ℕ, H c ∧ B < c ∧ N < c-B ∧
      VH c < VH B ∧ V B ≤ V c := by
  let c := 82 + 576*(B/576+N+1)
  have hc : H c := by dsimp only [H, c]; omega
  have division := Nat.mod_add_div B 576
  have order : B < c := by dsimp only [c]; omega
  have gap : N < c-B := by dsimp only [c]; omega
  have upper : c-B ≤ 576*(N+2) := by dsimp only [c]; omega
  have root : 576*(N+2)+1 ≤ Nat.sqrt c := Nat.le_sqrt'.mpr (large.trans order.le)
  have gain := (SublinearPhiGainDichotomy.discount_gain_iff (actual_row s) hc order.le).2
    (by omega)
  exact ⟨c, hc, order, gap, gain, by rw [actual_rank_at_S s]; exact order.le.trans (actual_rank_floor c)⟩

private theorem progression_lower_bound (j p : ℕ)
    (e : 253 + 4374*j + 1 < 27*p + 4) : j < 10 + 144*p := by
  omega

theorem cofinal_actual_gain (N M : ℕ) : ∃ B c : ℕ, M < B ∧ S B ∧ H c ∧ B < c ∧
    N < c-B ∧ VH c < VH B ∧ V B ≤ V c := by
  let j := M + (576*(N+2)+1)^2
  let B := 10 + 144 * TriplingMersenneArithmetic.parentIndex j
  have s : S B := TriplingMersenneSupport.in_sparse j
  have power := TriplingMersenneArithmetic.power_eq j
  have exp := (TriplingMersenneArithmetic.exponent j+1).lt_two_pow_self
  rw [power] at exp
  simp only [TriplingMersenneArithmetic.exponent] at exp
  have big : j < B := progression_lower_bound j _ exp
  obtain ⟨c, hc, order, gap, gain, price⟩ := gain_at_large_S s N (by
    have threshold : (576*(N+2)+1)^2 ≤ j := Nat.le_add_left _ _
    exact threshold.trans big.le)
  exact ⟨B,c,(Nat.le_add_right _ _).trans_lt big,s,hc,order,gap,gain,price⟩

theorem actual_example : S exampleBuyer ∧ H exampleHelper ∧
    VH exampleHelper < VH exampleBuyer ∧ V exampleBuyer ≤ V exampleHelper ∧
    shortcutStep^[34] exampleBuyer = shortcutStep^[34] (9*exampleBuyer-1) := by
  have src := PeriodThreeSparseSources.actual_residual_example
  have member : S exampleBuyer := src.1
  have price : V exampleBuyer ≤ V exampleHelper := by
    rw [actual_rank_at_S member]
    exact (by decide : exampleBuyer ≤ exampleHelper).trans (actual_rank_floor _)
  exact ⟨member, by decide +kernel, by decide +kernel, price, src.2.2.2⟩

/-- New obligations relative to the actual one-family rank. -/
def ActualAddedBelow (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c, 0 < c → c % 9 = 1 → VH c < VH B → V B ≤ V c → Q P c

theorem actual_below_iff {P : ℕ → Prop} {B : ℕ} (s : S B) :
    Below VH (Q P) B ↔ TriplingAgreementBelowWith V P B ∧ ActualAddedBelow P B := by
  constructor
  · intro below
    exact ⟨fun c pos unit pay => below c pos unit (replay_actual s pay),
      fun c pos unit pay _ => below c pos unit pay⟩
  · rintro ⟨below, extra⟩ c pos unit pay
    by_cases h : V c < V B
    · exact below c pos unit h
    · exact extra c pos unit pay (Nat.le_of_not_gt h)

/-- The discounted callback at the same genuine buyers. -/
def DiscountedStepOnS : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → S B →
    Below VH (Q P) B → Q P B

/-- A discharge of the added obligations from the original induction hypothesis. -/
def AddedComparisonRule : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → ∀ B, 0 < B → S B →
    TriplingAgreementBelowWith V P B → ActualAddedBelow P B

theorem actual_stepOnS_of_catalogue (catalogue : DiscountedStepOnS)
    (added : AddedComparisonRule) : StepOnS := by
  intro P inv B pos s below
  exact catalogue P inv B pos s ((actual_below_iff s).2 ⟨below, added P inv B pos s below⟩)

theorem official_of_catalogue (catalogue : DiscountedStepOnS) (added : AddedComparisonRule)
    (n : ℕ) (hn : n > 0) : ∃ m, collatzStep^[m] n = 1 :=
  OneFamilyPaperSourceRule.official_of_stepOnS (actual_stepOnS_of_catalogue catalogue added) n hn

#print axioms actual_row
#print axioms actual_rank_at_S
#print axioms actual_rank_off_S
#print axioms actual_rank_floor
#print axioms replay_actual
#print axioms extra_iff
#print axioms extra_below_outside_H
#print axioms gain_at_large_S
#print axioms cofinal_actual_gain
#print axioms actual_example
#print axioms actual_below_iff
#print axioms actual_stepOnS_of_catalogue
#print axioms official_of_catalogue
end CollatzConjecture.SublinearPhiCatalogueBridge
