import Mathlib
import Collatz.Community.Ledger.B19SurvivorId
import Collatz.Community.Ledger.B19Survivor
import Collatz.Community.Ledger.Row314JointPhysicalCharges
import Collatz.Community.Ledger.Row314RelaySpan

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 exclusion (stage 11, DRAFT do-not-submit until
B19SurvivorId stage10c lands)

Mark Extra B(t) gives, via survivor_of_mark, the sole survivor
h = 12783 + 248832 s, t = 1011 + 19683 s.  SparsePrior B(t) with
the stage-1 margins (393218 * clock <= B) gives, via
interval_of_prior, ReachesOne of both clock values
T^[9] O and T^[15] (9O-1), O = parent h = 3681586 + 71663616 s.
Shortcut invariance lifts these to ReachesOne O and
ReachesOne (9O-1); Row314RelayCrown.block (Guard, Base=Residual,
h%8=7) contradicts.  Hence Mark Extra B(t) /\ SparsePrior B(t)
is impossible for all t, and the i.val=18 case of MarkedRows
is vacuous.

UNVERIFIED shapes to fix at first check: T = shortcutStep
unfolding; Base Extra h defeq Residual h for block;
parent n = 82 + 288 n unfolding; Member/boardIndex cell 18
for the corollary.
-/

namespace CollatzConjecture.B19Exclusion

open private Extra Residual from
  Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem T_eq_shortcut (x : ℕ) :
    CollatzConjecture.B17YForms.T x = shortcutStep x := by
  by_cases hx : Even x
  · have h0 : x % 2 = 0 := Nat.even_iff.mp hx
    unfold CollatzConjecture.B17YForms.T shortcutStep
    simp [hx, h0]
  · have hodd : Odd x := Nat.not_even_iff_odd.mp hx
    have h1 : x % 2 = 1 := Nat.odd_iff.mp hodd
    unfold CollatzConjecture.B17YForms.T shortcutStep
    simp [hx, h1]

theorem reachesOne_of_T_iterate {k x : ℕ}
    (h : ReachesOne (CollatzConjecture.B17YForms.T^[k] x)) :
    ReachesOne x := by
  have hfun : CollatzConjecture.B17YForms.T = shortcutStep :=
    funext T_eq_shortcut
  rw [hfun] at h
  exact (CollatzConjecture.OneFamilyChainEndToEnd.label_iterate
    CollatzConjecture.OneFamilyChainEndToEnd.reachesOne_shortcut_invariant
    k x).mpr h

/-- The joint B19 exclusion: Mark and SparsePrior cannot both
hold on the B19 tile. -/
theorem not_mark_and_sparsePrior (t : ℕ) :
    ¬ (CollatzConjecture.Row314NestedSiblingRule.Mark Extra
        (53767954 + 301989888 * t) ∧
      CollatzConjecture.Row314JointPhysicalCharges.SparsePrior
        (53767954 + 301989888 * t)) := by
  rintro ⟨mark, prior⟩
  obtain ⟨h, s, gd, res, phase, hh, ht, -⟩ :=
    CollatzConjecture.B19SurvivorId.survivor_of_mark mark
  obtain ⟨hB, -, -, hT9, hT15, hm9, hm15⟩ :=
    CollatzConjecture.B19Survivor.survivor s
  have hBt : 53767954 + 301989888 * t
      = 305365544722 + 5944066965504 * s := by omega
  have hparent : CollatzConjecture.Row314CommonRank.parent h
      = 3681586 + 71663616 * s := by
    unfold CollatzConjecture.Row314CommonRank.parent
    omega
  have hreach9 : ReachesOne (582439 + 11337408 * s) :=
    CollatzConjecture.Row314JointPhysicalCharges.interval_of_prior
      prior (by omega) (by omega)
  have hreach15 : ReachesOne (737149 + 14348907 * s) :=
    CollatzConjecture.Row314JointPhysicalCharges.interval_of_prior
      prior (by omega) (by omega)
  rw [← hT9] at hreach9
  rw [← hT15] at hreach15
  have hO : ReachesOne
      (CollatzConjecture.Row314CommonRank.parent h) := by
    rw [hparent]
    exact reachesOne_of_T_iterate hreach9
  have h9O : ReachesOne
      (9 * CollatzConjecture.Row314CommonRank.parent h - 1) := by
    have heq : 9 * (3681586 + 71663616 * s) - 1
        = 9 * CollatzConjecture.Row314CommonRank.parent h - 1 := by
      rw [hparent]
    rw [← heq]
    exact reachesOne_of_T_iterate hreach15
  exact CollatzConjecture.Row314RelayCrown.block gd res phase hO h9O

/-- MarkedRows i.val = 18 is vacuous: its premises contradict
the exclusion. -/
theorem markedRows18 (i : Fin 19) (hi : i.val = 18) (u : ℕ)
    (accepts : CollatzConjecture.HeightOneSparseJacobiOriginal.Accepts
      (CollatzConjecture.Row314CommonRank.parent (2 * u))
      (CollatzConjecture.Row314JointPhysicalCharges.chargeRadius i)
      (CollatzConjecture.Row314JointPhysicalCharges.modulus i))
    (mark : CollatzConjecture.Row314NestedSiblingRule.Mark Extra
      (CollatzConjecture.Row314CommonRank.parent (2 * u)))
    (_small : CollatzConjecture.Row314JointPhysicalCharges.SmallSource
      (CollatzConjecture.Row314CommonRank.parent (2 * u)))
    (prior : CollatzConjecture.Row314JointPhysicalCharges.SparsePrior
      (CollatzConjecture.Row314CommonRank.parent (2 * u))) :
    CollatzConjecture.Row314BoardOriginalRemaining.Required
      ReachesOne u := by
  have hmem := (CollatzConjecture.Row314JointPhysicalCharges.degree_selects
    i u).mp accepts
  have hboard : CollatzConjecture.Row314JointPhysicalCharges.boardIndex i
      = ⟨18, by omega⟩ := Fin.ext hi
  rw [hboard] at hmem
  have hmod : u % 524288 = 93347 := hmem
  obtain ⟨t, ht⟩ : ∃ t, u = 93347 + 524288 * t :=
    ⟨u / 524288, by omega⟩
  have hparent : CollatzConjecture.Row314CommonRank.parent (2 * u)
      = 53767954 + 301989888 * t := by
    unfold CollatzConjecture.Row314CommonRank.parent
    omega
  rw [hparent] at mark prior
  exact absurd ⟨mark, prior⟩ (not_mark_and_sparsePrior t)

#print axioms not_mark_and_sparsePrior
#print axioms markedRows18

end CollatzConjecture.B19Exclusion
