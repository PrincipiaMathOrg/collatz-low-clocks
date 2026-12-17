import Collatz.Community.Ledger.Row314SynchronizedDeepStable

namespace CollatzConjecture.Row314WideSixSynchronized
open ThreeHeightSixGateCertificates (Gate Avoids value)
open ThreeLowPairRank (Q)
open Row314OwnOneSwaps (Receipt)
open Row314RebookedFootprints (Shield)
open Row314LocalizedFootprints (LowDonors)
open private Checked receipt_step live_at from Collatz.Community.Ledger.Row314OwnOneSwaps
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheapCells spliceCells part0Cells part1Cells part2Cells from Collatz.Community.Ledger.Row314SynchronizedDeepStable
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

def callerIndex (z : ℕ) : ℕ := 2695478342+12230590464*z

private def receipt : Receipt :=
  ⟨⟨776297762578,3522410053632⟩,⟨9714678994,44079842304⟩,25,6,25,6⟩

private theorem checked : Checked receipt := by decide +kernel

private theorem caller_shape (z : ℕ) : value receipt.caller z = 82+288*callerIndex z := by
  change 776297762578+3522410053632*z = _
  unfold callerIndex
  omega

private def callerGate : Gate := ⟨⟨395792146,214990848⟩,15,true⟩
private def helperGate : Gate := ⟨⟨26653906,6718464⟩,10,false⟩
private def helperFoot : Gate := ⟨⟨111826,82944⟩,10,false⟩

private theorem caller_phase (z : ℕ) : value receipt.caller z%576=82 := by
  change (776297762578+3522410053632*z)%576=82
  omega

private theorem helper_phase (z : ℕ) : value receipt.helper z%576=82 := by
  change (9714678994+44079842304*z)%576=82
  omega

theorem caller_shield (z : ℕ) : Shield (value receipt.caller z) := by
  apply Shield.seed
  apply Or.inl
  have known : Row314FootRank.CompanionBook Row314FootRank.b2187_1839 := .of2187_1839
  have different : Row314RebookCompSix.seeds Row314FootRank.b2187_1839 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  have mem : callerGate ∈ Row314FootRank.b2187_1839 :=
    List.mem_iff_getElem.mpr ⟨14, by decide, rfl⟩
  refine ⟨caller_phase z,_,known,different,callerGate,mem,?_⟩
  change (776297762578+3522410053632*z)%214990848=395792146%214990848
  omega

theorem helper_shield (z : ℕ) : Shield (value receipt.helper z) := by
  apply Shield.seed
  apply Or.inr
  apply Or.inl
  have mem : helperGate ∈ Row314WideSix.book78 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have footMem : helperFoot ∈ Row314FootRank.b81_28 :=
    List.mem_iff_getElem.mpr ⟨1, by decide, rfl⟩
  have foot : Row314FootRank.Foot (value receipt.helper z) := by
    refine ⟨_,.of81_28,helperFoot,footMem,?_⟩
    change (9714678994+44079842304*z)%82944=111826%82944
    omega
  refine ⟨helper_phase z,foot,_,.b78,helperGate,mem,1442+6561*z,?_⟩
  change 9714678994+44079842304*z=26653906+6718464*(1442+6561*z)
  omega

theorem family_paid {X : ℕ → Prop} {L : ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ) :
    Row314TariffBottom.Goal (Row314GradedCriterion.weight X L) P (callerIndex z) := by
  intro below
  change TriplingAgreementBelowWith (Row314GradedCriterion.weight X L) P (82+288*callerIndex z) at below
  change Q P (82+288*callerIndex z)
  rw [← caller_shape] at below ⊢
  apply receipt_step inv checked z _ below
  have lb := (live_at checked.1 z).1
  have lc := (live_at checked.2.1 z).1
  rw [Row314SynchronizedDeepStable.shield_weight L lb (caller_phase z) (caller_shield z),
    Row314SynchronizedDeepStable.shield_weight L lc (helper_phase z) (helper_shield z)]
  change 2^30*(9714678994+44079842304*z) < 2^30*(776297762578+3522410053632*z)
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  omega

private def avoidsCell (cell : ℕ × ℕ) : Bool :=
  decide (cell.1<cell.2 ∧ Avoids 2695478342 12230590464 cell.2 cell.1)

private theorem excludesMod {cells : List (ℕ × ℕ)} (ok : cells.all avoidsCell=true)
    {z : ℕ} (hit : cells.any (fun cell => decide (callerIndex z%cell.2=cell.1))=true) : False := by
  obtain ⟨cell,mem,eq⟩ := List.any_eq_true.mp hit
  have cap : cell.1<cell.2 ∧ Avoids 2695478342 12230590464 cell.2 cell.1 :=
    of_decide_eq_true (List.all_eq_true.mp ok cell mem)
  exact avoids_at cap.2 z (of_decide_eq_true eq)

private theorem excludesAffine {cells : List (ℕ × ℕ)} (ok : cells.all avoidsCell=true)
    {z t : ℕ} (hit : cells.any (fun cell => decide (callerIndex z=cell.1+cell.2*t))=true) : False := by
  obtain ⟨cell,mem,eq⟩ := List.any_eq_true.mp hit
  have cap : cell.1<cell.2 ∧ Avoids 2695478342 12230590464 cell.2 cell.1 :=
    of_decide_eq_true (List.all_eq_true.mp ok cell mem)
  have equality : callerIndex z=cell.1+cell.2*t := of_decide_eq_true eq
  apply avoids_at cap.2 z
  change callerIndex z%cell.2=cell.1
  rw [equality,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt cap.1]

theorem not_checked {X : ℕ → Prop} (z : ℕ) : ¬ Row314GradedCriterion.Checked X (callerIndex z) := by
  rintro (cheap|splice|inside|⟨v,phase,_⟩)
  · obtain ⟨t,hit⟩ := cheap
    apply excludesAffine (cells:=cheapCells) (by decide +kernel) (z:=z) (t:=t)
    simpa only [cheapCells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
      Bool.false_eq_true,or_false] using hit
  · obtain ⟨t,hit⟩ := splice
    apply excludesAffine (cells:=spliceCells) (by decide +kernel) (z:=z) (t:=t)
    simpa only [spliceCells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
      Bool.false_eq_true,or_false] using hit
  · rcases inside with p0|p1|p2
    · unfold Row314JointInterior.Part0 at p0
      apply excludesMod (cells:=part0Cells) (by decide +kernel) (z:=z)
      simpa only [part0Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
        Bool.false_eq_true,or_false] using p0
    · unfold Row314JointInterior.Part1 at p1
      apply excludesMod (cells:=part1Cells) (by decide +kernel) (z:=z)
      simpa only [part1Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
        Bool.false_eq_true,or_false] using p1
    · unfold Row314JointInterior.Part2 at p2
      apply excludesMod (cells:=part2Cells) (by decide +kernel) (z:=z)
      simpa only [part2Cells,List.any_cons,Bool.or_eq_true,decide_eq_true_eq,List.any_nil,
        Bool.false_eq_true,or_false] using p2
  · dsimp only [callerIndex] at phase
    omega

theorem explicit_location {X : ℕ → Prop} (z : ℕ) :
    Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors X) (callerIndex z) ∧
    (callerIndex z)%32768≠20871 ∧ ¬ Row314CompSixCuts.Six (callerIndex z) ∧
    ¬ Row314GradedCriterion.Checked X (callerIndex z) := by
  refine ⟨Or.inl ⟨by unfold callerIndex; omega, ?_⟩, ?_, ?_, not_checked z⟩
  · change Shield (82+288*callerIndex z)
    rw [← caller_shape]
    exact caller_shield z
  · unfold callerIndex
    omega
  · rintro ⟨u,h⟩
    dsimp only [callerIndex] at h
    rcases h with h|h|h|h|h|h <;> omega

def Selected (h : ℕ) : Prop := ∃ z, h=callerIndex z

def RemainingAt (X : ℕ → Prop) (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314TariffBottom.Tight Shield (Row314StratifiedPrice.Keep LowDonors X) h →
    h%32768≠20871 → ¬ Row314CompSixCuts.Six h →
    ¬ Row314CommonRank.Paid (Row314GradedCriterion.weight X L) h →
    ¬ Row314GradedCriterion.Checked X h →
    ¬ Row314SynchronizedDeepStable.Selected h → ¬ Selected h →
    Row314TariffBottom.Goal (Row314GradedCriterion.weight X L) P h

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (X : ℕ → Prop) (L : ℕ) :
    Row314SynchronizedDeepStable.RemainingAt X L P ↔ RemainingAt X L P := by
  constructor
  · intro old h scope special six paid checked oldCut _ below
    exact old h scope special six paid checked oldCut below
  · intro next h scope special six paid checked oldCut below
    by_cases cut : Selected h
    · obtain ⟨z,rfl⟩ := cut
      exact family_paid inv z below
    · exact next h scope special six paid checked oldCut cut below

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingAt Row314DeepStableFootprints.Donors L ReachesOne :=
  (Row314SynchronizedDeepStable.open_steps_iff_remaining big).trans (remaining_iff invariant _ L)

#print axioms caller_shield
#print axioms helper_shield
#print axioms family_paid
#print axioms explicit_location
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314WideSixSynchronized
