import Collatz.Community.Ledger.TriplingProfile313TierCover
import Collatz.Community.Ledger.TriplingJoint224225Six
import Collatz.Community.Ledger.TriplingClockTwoNineVerified

/-! # Row (3;1,3): the tier successors of the Six and Nine ranks

Instances of `TriplingProfile313TierCover` at two landed class lists.

* `six`: the Six list `M9 ++ [(288,244),(288,28),(576,460)]`, helpers the three rows (2;3,5),
  (3;0,3), (3;1,4) that are free there.  `six_target`: a cover of the row closes every parent of
  (3;1,3) under `Below` at `sixRank K`.  `six_collatz`: with the interval cover of the Six list,
  the free parents outside the row give `ReachesOne n` for all positive `n`.
* `nine`: the Nine list, helpers the six rows of the landed interface
  `TriplingProfile313Elimination`, with its own `check`.  The interval cover is the landed
  `TriplingClockTwoNineVerified.certified`.

The interval cover of the Six list and the covers of the row are explicit hypotheses here. -/

namespace CollatzConjecture.TriplingProfile313TierRanks
open TriplingLowClockTree (NCover)
open TriplingProfile313Elimination (Q Cert)
open TriplingProfile313TierCover

private theorem q_iff {P : ℕ → Prop} {c : ℕ} : Q P c ↔ (P c ↔ P (9*c-1)) := Iff.rfl

private theorem free_of_table {bl : List (ℕ × ℕ)} {M : ℕ}
    (dv : bl.all (fun c => decide (c.1 ∣ M))=true) {n : ℕ}
    (h : bl.all (fun c => decide ((n%M)%c.1 ≠ c.2))=true) :
    TriplingChargedClassRank.Free bl n := by
  intro c hc
  have d : c.1 ∣ M := of_decide_eq_true (List.all_eq_true.mp dv c hc)
  have e : (n%M)%c.1 ≠ c.2 := of_decide_eq_true (List.all_eq_true.mp h c hc)
  rwa [Nat.mod_mod_of_dvd n d] at e

/-- The six rows of the `TriplingProfile313Elimination` interface. -/
def nineHelpers : List (ℕ × ℕ) := [(288,244),(288,28),(576,568),(144,91),(288,82),(576,460)]

private theorem six_dvd :
    TriplingJoint224225Six.marks.all (fun c => decide (c.1 ∣ 576))=true := by decide +kernel

private theorem nine_dvd :
    TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576))=true := by decide +kernel

private theorem six_table : ∀ r : Fin 576,
    (r.val%288=118 ∨ inU sixHelpers r.val=true) →
    TriplingJoint224225Six.marks.all (fun c => decide (r.val%c.1 ≠ c.2))=true := by
  decide +kernel

private theorem nine_table : ∀ r : Fin 576,
    (r.val%288=118 ∨ inU nineHelpers r.val=true) →
    TriplingClockTwoNine.marks.all (fun c => decide (r.val%c.1 ≠ c.2))=true := by
  decide +kernel

private theorem helper_table : ∀ r : Fin 576, inU nineHelpers r.val=true → r.val%288 ≠ 118 := by
  decide +kernel

private theorem helper_table_six : ∀ r : Fin 576, inU sixHelpers r.val=true → r.val%288 ≠ 118 := by
  decide +kernel

private theorem inU_mod {U : List (ℕ × ℕ)} (dv : U.all (fun c => decide (c.1 ∣ 576))=true)
    {n : ℕ} (h : inU U n=true) : inU U (n%576)=true := by
  obtain ⟨x,hx,ok⟩ := List.any_eq_true.mp h
  refine List.any_eq_true.mpr ⟨x,hx,?_⟩
  have d : x.1 ∣ 576 := of_decide_eq_true (List.all_eq_true.mp dv x hx)
  show ((n%576)%x.1 == x.2)=true
  rw [Nat.mod_mod_of_dvd n d]
  exact ok

theorem six_target_free (n : ℕ) (h : Target n) :
    TriplingChargedClassRank.Free TriplingJoint224225Six.marks n := by
  apply free_of_table six_dvd
  have t : n%288=118 := h
  exact six_table ⟨n%576,Nat.mod_lt _ (by decide)⟩ (Or.inl (by show (n%576)%288=118; omega))

theorem six_helper_free (c : ℕ) (h : inU sixHelpers c=true) :
    TriplingChargedClassRank.Free TriplingJoint224225Six.marks c ∧ ¬Target c := by
  have hm : inU sixHelpers (c%576)=true := inU_mod (by decide) h
  refine ⟨free_of_table six_dvd (six_table ⟨c%576,Nat.mod_lt _ (by decide)⟩ (Or.inr hm)), ?_⟩
  have ne := helper_table_six ⟨c%576,Nat.mod_lt _ (by decide)⟩ hm
  intro t
  have t' : c%288=118 := t
  apply ne
  show (c%576)%288=118
  omega

theorem nine_target_free (n : ℕ) (h : Target n) :
    TriplingChargedClassRank.Free TriplingClockTwoNine.marks n := by
  apply free_of_table nine_dvd
  have t : n%288=118 := h
  exact nine_table ⟨n%576,Nat.mod_lt _ (by decide)⟩ (Or.inl (by show (n%576)%288=118; omega))

theorem nine_helper_free (c : ℕ) (h : inU nineHelpers c=true) :
    TriplingChargedClassRank.Free TriplingClockTwoNine.marks c ∧ ¬Target c := by
  have hm : inU nineHelpers (c%576)=true := inU_mod (by decide) h
  refine ⟨free_of_table nine_dvd (nine_table ⟨c%576,Nat.mod_lt _ (by decide)⟩ (Or.inr hm)), ?_⟩
  have ne := helper_table ⟨c%576,Nat.mod_lt _ (by decide)⟩ hm
  intro t
  have t' : c%288=118 := t
  apply ne
  show (c%576)%288=118
  omega

/-! ## The two instances -/

/-- The successor of the Six rank at the row (3;1,3). -/
abbrev sixRank (K : ℕ) : ℕ → ℕ :=
  TriplingTierSuccessorRank.rank TriplingJoint224225Six.marks Target K

/-- Six list: a three-row cover gives the comparison at every parent of the row (3;1,3), under
`Below` at the successor rank.  No interval premise. -/
theorem six_target {K : ℕ} (hK : 0 < K) (cover : Covers sixHelpers K 0 1)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (tb : Target b)
    (below : TriplingAgreementBelowWith (sixRank K) P b) : P b ↔ P (9*b-1) :=
  target_step hK six_target_free six_helper_free cover hp tb below

/-- Six list: the interval cover, a three-row cover of the row, and the free parents outside
the row (3;1,3) at the successor rank give `ReachesOne n` for all positive `n`.  Those parents are
the rows (2;1,3), (2;1,4), (2;3,5), (3;0,3), (3;1,4) (`TriplingJoint224225Six.free_iff_profile`). -/
theorem six_collatz {K : ℕ} (hK : 0 < K) (interval : TriplingJoint224225Six.Certified)
    (cover : Covers sixHelpers K 0 1)
    (callback : ∀ b, 0<b → b%9=1 → TriplingJoint224225Six.Free b → ¬Target b →
      TriplingAgreementBelowWith (sixRank K) ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  obtain ⟨t,ht⟩ := interval
  exact collatz_of_cover hK six_target_free six_helper_free ht cover callback n pos

/-- The successor of the Nine rank at the row (3;1,3), with the factor of the landed
interface. -/
abbrev nineRank : ℕ → ℕ :=
  TriplingTierSuccessorRank.rank TriplingClockTwoNine.marks Target TriplingProfile313Elimination.K

private theorem inU_nine (c : ℕ) : TriplingProfile313Elimination.inU c=inU nineHelpers c := rfl

/-- Nine list: `Below` at the successor rank supplies the hypotheses of the landed six-row
interface `TriplingProfile313Elimination.Hyps`. -/
theorem nine_hyps {P : ℕ → Prop} {B : ℕ} (tB : Target B)
    (below : TriplingAgreementBelowWith nineRank P B) :
    TriplingProfile313Elimination.Hyps P B := by
  refine ⟨fun c pc ac hu lt => ?_, fun c pc hc lt => ?_⟩
  · have hu' : inU nineHelpers c=true := by rw [← inU_nine]; exact hu
    exact q_iff.mpr (below c pc ac (TriplingTierSuccessorRank.free_helper tB
      (nine_helper_free c hu').2 (nine_helper_free c hu').1 lt))
  · have ac : c%9=1 := by omega
    exact q_iff.mpr (below c pc ac
      (TriplingTierSuccessorRank.own_helper (by decide) tB hc lt))

/-- Nine list: the landed interval cover, an accepted six-row certificate of the landed
interface, and the eight other rows at the successor rank give `ReachesOne n` for all positive
`n`. -/
theorem nine_collatz {look : ℕ → List ℕ} {cert : Cert}
    (accepted : TriplingProfile313Elimination.check look cert 0 1=true)
    (callback : ∀ b, 0<b → b%9=1 → TriplingClockTwoNine.Free b → ¬Target b →
      TriplingAgreementBelowWith nineRank ReachesOne b →
        (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (pos : 0<n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  obtain ⟨t,ht⟩ := TriplingClockTwoNineVerified.certified
  refine TriplingTierSuccessorRank.collatz_of ht (by decide) nine_target_free
    (fun b _ _ tb below => ?_) callback n pos
  have H := nine_hyps tb below
  obtain ⟨k,e⟩ : ∃ k, b=118+288*(0+1*k) := ⟨b/288,by have t : b%288=118 := tb; omega⟩
  subst e
  exact q_iff.mp (TriplingProfile313Elimination.check_sound hp look cert 0 1 k accepted H)

#print axioms six_target
#print axioms six_collatz
#print axioms nine_hyps
#print axioms nine_collatz
end CollatzConjecture.TriplingProfile313TierRanks
