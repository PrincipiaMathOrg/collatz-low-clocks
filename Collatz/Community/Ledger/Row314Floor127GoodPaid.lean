import Collatz.Community.Ledger.Row314Floor127PairRenewal
import Collatz.Community.Ledger.Row314ShieldFloor

/-!
# The `Good` 127-image callers are already `Paid` at every weight

Audit of the proposed extra cut of lean-f189b8fe0bc4. Every certificate of
`Row314Floor127PairRenewal` (transitions, merges, and the 11-step entry
`enter_odd` / `enter_even`) applies the SAME number of shortcut steps to both
arms. So `Good` at the 11-step image is an ordinary equal-clock merger of the
two arms of the caller `C t = parent (127+288 t)`, i.e.
`OriginalPaidRayResidual.Merged (C t)`, which is the first disjunct of
`Row314CommonRank.Paid W h` for every weight `W`.

`Row314TariffBottom.Sparse` already assumes `¬Paid W h`. Hence adding the
`Good` callers as an `Extra` disjunct changes nothing: `sparse_cut_iff`
holds for every `W F K Extra P`, and the `Good` callers meet the open
obligation in no `h` (`not_good_of_open`). The instances at
`Row314ShieldFloor.joint L` and `Row314MiddleFootprints.weight L` are
`open_steps_iff_shieldFloor_good` and `open_steps_iff_middle_good`.
-/

namespace CollatzConjecture.Row314Floor127GoodPaid
open Function
open OriginalPaidRayResidual (Merged)
open Row314CommonRank (Paid)

/-- The proposed extra cut: `h = 127+288 t` with `Good` at the 11-step image. -/
def GoodCut (h : ℕ) : Prop :=
  ∃ t, h = 127+288*t ∧
    ((t%2=1 ∧ Row314Floor127PairRenewal.Good 0 (14192+19683*(t/2))) ∨
     (t%2=0 ∧ Row314Floor127PairRenewal.Good 1 (1450+6561*(t/2))))

theorem merged_odd {s : ℕ} (g : Row314Floor127PairRenewal.Good 0 (14192+19683*s)) :
    Merged (Row314Floor127PairRenewal.C (1+2*s)) := by
  obtain ⟨e1,e2⟩ := Row314Floor127PairRenewal.enter_odd s
  obtain ⟨k,hk⟩ := Row314Floor127PairRenewal.good_meet g
  refine ⟨k+11, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, e1, e2]
  exact hk

theorem merged_even {s : ℕ} (g : Row314Floor127PairRenewal.Good 1 (1450+6561*s)) :
    Merged (Row314Floor127PairRenewal.C (2*s)) := by
  obtain ⟨e1,e2⟩ := Row314Floor127PairRenewal.enter_even s
  obtain ⟨k,hk⟩ := Row314Floor127PairRenewal.good_meet g
  refine ⟨k+11, ?_⟩
  rw [iterate_add_apply, iterate_add_apply, e1, e2]
  exact hk

/-- Every `Good` caller is an equal-clock merger. -/
theorem good_merged {h : ℕ} (g : GoodCut h) : Merged (Row314CommonRank.parent h) := by
  obtain ⟨t, rfl, ⟨odd, g⟩ | ⟨even, g⟩⟩ := g
  · have e : Row314CommonRank.parent (127+288*t) = Row314Floor127PairRenewal.C (1+2*(t/2)) := by
      unfold Row314CommonRank.parent Row314Floor127PairRenewal.C; omega
    rw [e]; exact merged_odd g
  · have e : Row314CommonRank.parent (127+288*t) = Row314Floor127PairRenewal.C (2*(t/2)) := by
      unfold Row314CommonRank.parent Row314Floor127PairRenewal.C; omega
    rw [e]; exact merged_even g

/-- Every `Good` caller is `Paid` at every weight (first disjunct). -/
theorem good_paid (W : ℕ → ℕ) {h : ℕ} (g : GoodCut h) : Paid W h :=
  Or.inl (good_merged g)

/-- No open caller of any `Sparse` obligation is a `Good` caller. -/
theorem not_good_of_open {W : ℕ → ℕ} {h : ℕ} (open_ : ¬Paid W h) : ¬GoodCut h :=
  fun g => open_ (good_paid W g)

/-- Adding the `Good` callers as an extra cut leaves every `Sparse` statement unchanged. -/
theorem sparse_cut_iff {W : ℕ → ℕ} {F K Extra P : ℕ → Prop} :
    Row314TariffBottom.Sparse W F K Extra P ↔
      Row314TariffBottom.Sparse W F K (fun h => Extra h ∨ GoodCut h) P := by
  constructor
  · intro s h tight sp six np ne
    exact s h tight sp six np (fun e => ne (Or.inl e))
  · intro s h tight sp six np ne
    exact s h tight sp six np (fun e => e.elim ne (fun g => np (good_paid W g)))

open Row314TwoFamilyIndependentFootprints (Shield Checked)

theorem open_steps_iff_shieldFloor_good {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (Row314ShieldFloor.joint L) Shield Row314ShieldFloor.Kept'
        (fun h => Checked h ∨ GoodCut h) ReachesOne :=
  (Row314ShieldFloor.open_steps_iff_remaining' big).trans sparse_cut_iff

theorem open_steps_iff_middle_good {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Row314TariffBottom.Sparse (Row314MiddleFootprints.weight L) Shield Row314MiddleFootprints.Kept
        (fun h => Checked h ∨ GoodCut h) ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining big).trans sparse_cut_iff

#print axioms good_merged
#print axioms good_paid
#print axioms sparse_cut_iff
#print axioms open_steps_iff_shieldFloor_good
#print axioms open_steps_iff_middle_good
end CollatzConjecture.Row314Floor127GoodPaid
