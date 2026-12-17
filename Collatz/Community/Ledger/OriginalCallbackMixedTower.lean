import Collatz.Community.Ledger.SecondaryComparisonForms
import Collatz.Community.Ledger.OneFamilyResidualLadder
import Collatz.Community.Ledger.ThreeRowsUnfundedIsCollatz

namespace CollatzConjecture.OriginalCallbackMixedTower

/-- The dyadic member and the tower share the same odd cofactor. -/
def Mixed (P : ℕ → Prop) (g w : ℕ) : Prop :=
  P (4*w+1) ↔ P (3^g*w-1)

private theorem odd_sibling {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w : ℕ} (hw : w % 2 = 1) : P (4*w+1) ↔ P w := by
  have oddStep (x : ℕ) (h : x%2=1) : shortcutStep x = (3*x+1)/2 := by
    simp [shortcutStep, show ¬ Even x by rw [Nat.even_iff]; omega]
  have evenStep (x : ℕ) (h : x%2=0) : shortcutStep x = x/2 := by
    simp [shortcutStep, Nat.even_iff.mpr h]
  have a := hp (4*w+1)
  have b := hp (6*w+2)
  have c := hp (3*w+1)
  have e := hp w
  rw [oddStep _ (by omega), show (3*(4*w+1)+1)/2 = 6*w+2 by omega] at a
  rw [evenStep _ (by omega), show (6*w+2)/2 = 3*w+1 by omega] at b
  rw [evenStep _ (by omega)] at c
  rw [oddStep _ hw] at e
  exact a.trans (b.trans (c.trans e.symm))

theorem callback_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {B d w : ℕ} (hw : w%2=1) (hB : B=2^d*w) :
    (P B ↔ P (9*B-1)) ↔ Mixed P (d+2) w := by
  unfold Mixed
  rw [odd_sibling hp hw]
  exact SecondaryComparisonForms.Q_of_dyadic hp hw hB

/-- The domain retains the original occupancy, residual and rank hypotheses. -/
def SparseMixed : Prop :=
  ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ k, TriplingMersenneSupport.S (10+144*k) →
      TriplingFullHorizonResidual.Residual4 (10+144*k) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k) →
      Mixed P 3 (5+72*k)

theorem sparse_iff :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔ SparseMixed := by
  constructor
  · intro step P hp k hs hr below
    exact (callback_iff (B := 10+144*k) (d := 1) hp (by omega) (by norm_num; omega)).mp
      (step P hp _ (by omega) hs hr below)
  · intro h P hp B _ hs hr below
    have profile : B % 144 = 10 := TriplingOneFamilySparseRequests.sparse_profile hs
    obtain ⟨k, rfl⟩ : ∃ k, B = 10+144*k := ⟨B/144, by omega⟩
    exact (callback_iff (B := 10+144*k) (d := 1) hp (by omega) (by norm_num; omega)).mpr
      (h P hp k hs hr below)

theorem collatz_iff_sparse_mixed : (∀ n, 0 < n → ReachesOne n) ↔ SparseMixed :=
  OneFamilyResidualLadder.collatz_iff_stepOn_R4.trans sparse_iff

/-- The three physical rows, including all their walled shells. -/
theorem bottom_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ) :
    ((P (244+288*k) ↔ P (9*(244+288*k)-1)) ↔ Mixed P 4 (61+72*k)) ∧
    ((P (91+144*k) ↔ P (9*(91+144*k)-1)) ↔ Mixed P 2 (91+144*k)) ∧
    ((P (82+288*k) ↔ P (9*(82+288*k)-1)) ↔ Mixed P 3 (41+144*k)) := by
  exact ⟨callback_iff (d := 2) hp (by omega) (by norm_num; omega),
    callback_iff (d := 0) hp (by omega) (by simp),
    callback_iff (d := 1) hp (by omega) (by norm_num; omega)⟩


/-- Original Three Below at the unfunded own heights; the grade is the
one attached to the physical parent, not the height of its shell. -/
def UnfundedMixed (P : ℕ → Prop) : Prop :=
  (∀ k j n : ℕ, n%2=1 → 56+72*k=2^j*n → ¬(j=20 ∨ 22≤j) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244+288*k) →
    Mixed P 4 (61+72*k)) ∧
  (∀ i a n : ℕ, n%2=1 → 272+432*i=2^a*n → ¬(a=37 ∨ a=39 ∨ 41≤a) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91+144*i) →
    Mixed P 2 (91+144*i)) ∧
  (∀ k a n : ℕ, n%2=1 → 46+162*k=2^a*n → ¬(a=38 ∨ a=40 ∨ 42≤a) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82+288*k) →
    Mixed P 3 (41+144*k))

theorem collatz_iff_unfunded_mixed :
    (∀ n, 0 < n → ReachesOne n) ↔ UnfundedMixed ReachesOne := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  constructor
  · intro all
    have mix (g w : ℕ) (h : 1 < 3^g*w) : Mixed ReachesOne g w :=
      ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
    exact ⟨fun k _ _ _ _ _ _ => mix _ _ (by norm_num; omega),
      fun i _ _ _ _ _ _ => mix _ _ (by norm_num; omega),
      fun k _ _ _ _ _ _ => mix _ _ (by norm_num; omega)⟩
  · rintro ⟨x224,x303,x314⟩ n pos
    refine TriplingNineStackedThree.collatz_of ?_ n pos
    intro b _ _ _ bot below
    rcases bot with hb | hb | hb
    · obtain ⟨k, rfl⟩ : ∃ k, b = 244+288*k := ⟨b/288, by omega⟩
      obtain ⟨j,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd
        (show 56+72*k ≠ 0 by omega)
      have hm := Nat.odd_iff.mp odd
      by_cases hj : j=20 ∨ 22≤j
      · exact ThreeRowsOriginalStatus.q224_funded hp k j m hm fac hj below
      · exact (bottom_iff hp k).1.mpr (x224 k j m hm fac hj below)
    · obtain ⟨k, rfl⟩ : ∃ k, b = 91+144*k := ⟨b/144, by omega⟩
      obtain ⟨j,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd
        (show 272+432*k ≠ 0 by omega)
      have hm := Nat.odd_iff.mp odd
      by_cases hj : j=37 ∨ j=39 ∨ 41≤j
      · exact ThreeRowsOriginalStatus.q303_funded hp k j m hm fac hj below
      · exact (bottom_iff hp k).2.1.mpr (x303 k j m hm fac hj below)
    · obtain ⟨k, rfl⟩ : ∃ k, b = 82+288*k := ⟨b/288, by omega⟩
      obtain ⟨j,m,odd,fac⟩ := Nat.exists_eq_two_pow_mul_odd
        (show 46+162*k ≠ 0 by omega)
      have hm := Nat.odd_iff.mp odd
      by_cases hj : j=38 ∨ j=40 ∨ 42≤j
      · exact ThreeRowsOriginalStatus.q314_funded hp k j m hm fac hj below
      · exact (bottom_iff hp k).2.2.mpr (x314 k j m hm fac hj below)

end CollatzConjecture.OriginalCallbackMixedTower
