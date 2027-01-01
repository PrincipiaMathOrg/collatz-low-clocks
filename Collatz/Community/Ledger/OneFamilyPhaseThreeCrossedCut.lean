import Collatz.Community.Ledger.OriginalSparseFirstFailure
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.OneFamilyPhaseThreeCrossedCut

open Function Row314AffineWordReplay
open OneFamilyChainEndToEnd (V label_iterate S_mod_nine)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def buyer (n : ℕ) := 106966272169548288442 + 3361919107433565782016*n
def lowerRep (n : ℕ) := 1591855038477718 + 50031545098999707*n
def upperRep (n : ℕ) := 58758328218135655 + 1846757322198614016*n

/-- The original lower rail reaches its representative. The original upper rail
and the inverse representative meet at clocks 62 and 48. -/
theorem paths (n : ℕ) :
    shortcutStep^[62] (buyer n) = lowerRep n ∧
    shortcutStep^[62] (9*buyer n-1) = shortcutStep^[48] (upperRep n) := by
  constructor
  · exact sound 62 106966272169548288442 3361919107433565782016
      1591855038477718 50031545098999707 (by decide +kernel) n
  · have h : 9*buyer n-1 = 962696449525934595977+30257271966902092038144*n := by
      unfold buyer
      omega
    rw [h]
    exact (sound 62 962696449525934595977 30257271966902092038144
      845977033503636649310 26588814358957503287787 (by decide +kernel) n).trans
      (sound 48 58758328218135655 1846757322198614016
        845977033503636649310 26588814358957503287787 (by decide +kernel) n).symm

private theorem labels (n : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) :
    (P (buyer n) ↔ P (lowerRep n)) ∧ (P (9*buyer n-1) ↔ P (upperRep n)) := by
  obtain ⟨lo,hi⟩ := paths n
  have low := label_iterate inv 62 (buyer n)
  have high := label_iterate inv 62 (9*buyer n-1)
  rw [lo] at low
  rw [hi] at high
  exact ⟨low, high.trans (label_iterate inv 48 (upperRep n)).symm⟩

/-- Agreement below M and failure at this buyer force the affine cut. -/
theorem minimum_cut (n M : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : ∀ x, 0 < x → x < M → (P x ↔ P 1)) (failure : ¬ Q P (buyer n)) :
    16384*M + 24458 ≤ 9*buyer n := by
  have bound : M ≤ upperRep n := by
    apply le_of_not_gt
    intro gt
    obtain ⟨low,high⟩ := labels n inv
    have posL : 0 < lowerRep n := by unfold lowerRep; omega
    have posU : 0 < upperRep n := by unfold upperRep; omega
    have le : lowerRep n ≤ upperRep n := by unfold lowerRep upperRep; omega
    exact failure ((low.trans (prior _ posL (lt_of_le_of_lt le gt))).trans
      (high.trans (prior _ posU gt)).symm)
  have eqn : 16384*upperRep n + 24458 = 9*buyer n := by
    unfold upperRep buyer
    omega
  omega

theorem incompatible (n M : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : ∀ x, 0 < x → x < M → (P x ↔ P 1)) (failure : ¬ Q P (buyer n)) :
    ¬ buyer n ≤ 288*M + 298 := by
  have cut := minimum_cut n M inv prior failure
  omega

def tritIndex (t : ℕ) := 45826946956203210114 + 328256967394537077627*t
def paidLower (t : ℕ) := 742277750739366579525117381489721343 + 5316911983139663491615228241121378304*t
def paidUpper (t : ℕ) := 723940760036602023561749525949775871 + 5185564700393904675858028766416601088*t

theorem trit_paths (t : ℕ) :
    shortcutStep^[122] (paidLower t) = lowerRep (tritIndex t) ∧
    shortcutStep^[28] (paidUpper t) = upperRep (tritIndex t) := by
  constructor
  · have eqn : lowerRep (tritIndex t) =
        2292792963388748257333297618783914316 + 16423203268260658146231467800709255289*t := by
      unfold lowerRep tritIndex
      omega
    rw [eqn]
    exact sound 122 742277750739366579525117381489721343 5316911983139663491615228241121378304
      2292792963388748257333297618783914316 16423203268260658146231467800709255289 (by decide +kernel) t
  · have eqn : upperRep (tritIndex t) =
        84631249845375765573983208709051493479 + 606210958098573045482354700342402220032*t := by
      unfold upperRep tritIndex
      omega
    rw [eqn]
    exact sound 28 723940760036602023561749525949775871 5185564700393904675858028766416601088
      84631249845375765573983208709051493479 606210958098573045482354700342402220032 (by decide +kernel) t

theorem original (t : ℕ) : OriginalSparseFirstFailure.Callback (buyer (tritIndex t)) := by
  intro P inv below
  have floor (b : ℕ) : b ≤ V b := by
    unfold V TriplingOneFamilySparseRequests.rank
    split <;> omega
  have earlier (c : ℕ) (pos : 0 < c) (hit : TriplingMersenneSupport.S c)
      (lt : c < buyer (tritIndex t)) : Q P c := by
    apply below c pos (S_mod_nine hit)
    rw [show V c = c from rank_at_sparse hit]
    exact lt_of_lt_of_le lt (floor _)
  have paidL := OriginalSparseFirstFailure.paid_of_earlier inv earlier
    (show 0 < paidLower t by unfold paidLower; omega)
    (show 196609*paidLower t ≤ buyer (tritIndex t) by unfold paidLower buyer tritIndex; omega)
  have paidU := OriginalSparseFirstFailure.paid_of_earlier inv earlier
    (show 0 < paidUpper t by unfold paidUpper; omega)
    (show 196609*paidUpper t ≤ buyer (tritIndex t) by unfold paidUpper buyer tritIndex; omega)
  have yl := label_iterate inv 122 (paidLower t)
  have yu := label_iterate inv 28 (paidUpper t)
  obtain ⟨hl,hu⟩ := trit_paths t
  rw [hl] at yl
  rw [hu] at yu
  obtain ⟨lo,hi⟩ := labels (tritIndex t) inv
  exact (lo.trans (yl.symm.trans paidL)).trans (hi.trans (yu.symm.trans paidU)).symm

#print axioms paths
#print axioms minimum_cut
#print axioms incompatible
#print axioms trit_paths
#print axioms original

end CollatzConjecture.OneFamilyPhaseThreeCrossedCut
