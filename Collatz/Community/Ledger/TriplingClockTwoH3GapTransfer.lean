import Collatz.Community.Ledger.TriplingSelectiveValuationRank

/-! A complete two-case first-comparison transfer for exact H3 of physical214.
At the ORIGINAL parent, two old-free (313/213) helpers reduce this whole band
to additive gaps17 and11. Neither gap is assumed proved. No global interval
is required for the transfer. The literal M9 class list is unchanged.
Credit: existing canonical walk/charged-rank authors, Kolpakov's selective
rank, and Christian Kudeba / GPT-6.1-Sol for this two-case transfer. -/
namespace CollatzConjecture.TriplingClockTwoH3GapTransfer
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
open private g_label from Collatz.Community.Ledger.TriplingChargedClassRank
set_option maxHeartbeats 0
set_option maxRecDepth 10000

def marks : List (Nat×Nat) :=
 [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),
  (288,136),(576,172),(576,280)]

private def lowWord : List Nat := [2,1,1,2,2,2,1,1,3,0,3,3,0,4,0]
private def highWord : List Nat := [2,1,1,2,2,2,1,2,0,0,3,3,3,3,0,4,2,1,1,3,0]
private theorem low_checked :
    follow (pay marks 2170 4608) (1085,2304) lowWord=some (7306,15552) := by decide +kernel
private theorem high_checked :
    follow (pay marks 4474 4608) (2237,2304) highWord=some (15110,15552) := by decide +kernel
private theorem low_upper_checked :
    follow (fun _ => false) (21971,46656) [2,2,1,1]=some (12359,26244) := by decide +kernel
private theorem low_gap_checked :
    follow (fun _ => false) (7323,15552) [2,2,1,2]=some (12359,26244) := by decide +kernel
private theorem high_upper_checked :
    follow (fun _ => false) (45299,46656) [2,2,1,1]=some (25481,26244) := by decide +kernel
private theorem high_gap_checked :
    follow (fun _ => false) (15099,15552) [2,2,1,2]=some (25481,26244) := by decide +kernel

private theorem ordinary_label {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {w : List Nat} {x y : Form} {j : Nat} (h : follow (fun _ => false) x w=some y) :
    P (value x j) ↔ P (value y j) :=
  walk_label hp (fun _ _ _ impossible => by cases impossible) w x y h

/-- Entire even cofactor half: one strictly affordable old-free313 comparison. -/
theorem low_labels {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V) (j : Nat)
    (below : TriplingAgreementBelowWith V P (2170+4608*j))
    (fund : 2170+4608*j≤V (2170+4608*j)) :
    (P (1085+2304*j) ↔ P (7306+15552*j)) ∧
    (P (21971+46656*j) ↔ P (7323+15552*j)) := by
  have left := g_label hp price fund below low_checked
  have right := (ordinary_label hp (j:=j) low_upper_checked).trans
    (ordinary_label hp (j:=j) low_gap_checked).symm
  exact ⟨left,right⟩

/-- Entire odd cofactor half: one strictly affordable old-free213 comparison. -/
theorem high_labels {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V) (j : Nat)
    (below : TriplingAgreementBelowWith V P (4474+4608*j))
    (fund : 4474+4608*j≤V (4474+4608*j)) :
    (P (2237+2304*j) ↔ P (15110+15552*j)) ∧
    (P (45299+46656*j) ↔ P (15099+15552*j)) := by
  have left := g_label hp price fund below high_checked
  have right := (ordinary_label hp (j:=j) high_upper_checked).trans
    (ordinary_label hp (j:=j) high_gap_checked).symm
  exact ⟨left,right⟩

theorem gap17_iff {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V) (j : Nat)
    (below : TriplingAgreementBelowWith V P (2170+4608*j))
    (fund : 2170+4608*j≤V (2170+4608*j)) :
    (P (1085+2304*j) ↔ P (21971+46656*j)) ↔
      (P (7306+15552*j) ↔ P (7323+15552*j)) := by
  obtain ⟨left,right⟩ := low_labels hp price j below fund
  exact iff_congr left right

theorem gap11_iff {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V) (j : Nat)
    (below : TriplingAgreementBelowWith V P (4474+4608*j))
    (fund : 4474+4608*j≤V (4474+4608*j)) :
    (P (2237+2304*j) ↔ P (45299+46656*j)) ↔
      (P (15099+15552*j) ↔ P (15110+15552*j)) := by
  obtain ⟨left,right⟩ := high_labels hp price j below fund
  exact (iff_congr left right).trans Iff.comm

def HeightThree (V : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ j, TriplingAgreementBelowWith V P (2170+2304*j) →
    (P (1085+1152*j) ↔ P (21971+23328*j))
def Gap17 (V : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ j, TriplingAgreementBelowWith V P (2170+4608*j) →
    (P (7306+15552*j) ↔ P (7323+15552*j))
def Gap11 (V : Nat → Nat) (P : Nat → Prop) : Prop :=
  ∀ j, TriplingAgreementBelowWith V P (4474+4608*j) →
    (P (15099+15552*j) ↔ P (15110+15552*j))

/-- Exact whole-band reduction, all cofactors, at the SAME original parent.
The two additive-gap statements on the right are still open obligations. -/
theorem height_three_iff_gaps {P : Nat → Prop} {V : Nat → Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (price : Prices marks V)
    (fund : ∀ j, 2170+2304*j≤V (2170+2304*j)) :
    HeightThree V P ↔ Gap17 V P ∧ Gap11 V P := by
  constructor
  · intro h
    constructor
    · intro j below
      have b : 2170+2304*(2*j)=2170+4608*j := by omega
      have f := fund (2*j)
      rw [b] at f
      apply (gap17_iff hp price j below f).mp
      have r := h (2*j) (by simpa only [b] using below)
      have u : 1085+1152*(2*j)=1085+2304*j := by omega
      have v : 21971+23328*(2*j)=21971+46656*j := by omega
      simpa only [u,v] using r
    · intro j below
      have b : 2170+2304*(2*j+1)=4474+4608*j := by omega
      have f := fund (2*j+1)
      rw [b] at f
      apply (gap11_iff hp price j below f).mp
      have r := h (2*j+1) (by simpa only [b] using below)
      have u : 1085+1152*(2*j+1)=2237+2304*j := by omega
      have v : 21971+23328*(2*j+1)=45299+46656*j := by omega
      simpa only [u,v] using r
  · rintro ⟨lo,hi⟩ j below
    obtain ⟨i,h⟩ : ∃ i, j=2*i ∨ j=2*i+1 := ⟨j/2,by omega⟩
    rcases h with rfl|rfl
    · have b : 2170+2304*(2*i)=2170+4608*i := by omega
      have f := fund (2*i)
      rw [b] at below f
      have r := (gap17_iff hp price i below f).mpr (lo i below)
      have u : 1085+1152*(2*i)=1085+2304*i := by omega
      have v : 21971+23328*(2*i)=21971+46656*i := by omega
      simpa only [u,v] using r
    · have b : 2170+2304*(2*i+1)=4474+4608*i := by omega
      have f := fund (2*i+1)
      rw [b] at below f
      have r := (gap11_iff hp price i below f).mpr (hi i below)
      have u : 1085+1152*(2*i+1)=2237+2304*i := by omega
      have v : 21971+23328*(2*i+1)=45299+46656*i := by omega
      simpa only [u,v] using r

theorem old_rank_iff {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    HeightThree (rank marks) P ↔ Gap17 (rank marks) P ∧ Gap11 (rank marks) P := by
  apply height_three_iff_gaps hp (prices marks)
  intro j
  unfold rank
  split <;> omega

theorem selected_rank_iff {P : Nat → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    HeightThree (TriplingSelectiveValuationRank.weight marks) P ↔
      Gap17 (TriplingSelectiveValuationRank.weight marks) P ∧
      Gap11 (TriplingSelectiveValuationRank.weight marks) P := by
  apply height_three_iff_gaps hp (TriplingSelectiveValuationRank.prices marks)
  intro j
  have no : (2170+2304*j)%576≠568 := by omega
  rw [TriplingSelectiveValuationRank.weight,ite_eq_right no]
  unfold rank
  split <;> omega

theorem physical_coordinates (j : Nat) :
    2170+2304*j=10+144*(15+16*j) ∧
    1085+1152*j=5+72*(15+16*j) ∧
    21971+23328*j=101+1458*(15+16*j) ∧
    8∣1+9*(15+16*j) ∧ ¬16∣1+9*(15+16*j) := by omega

#print axioms low_labels
#print axioms high_labels
#print axioms gap17_iff
#print axioms gap11_iff
#print axioms height_three_iff_gaps
#print axioms old_rank_iff
#print axioms selected_rank_iff
#print axioms physical_coordinates
end CollatzConjecture.TriplingClockTwoH3GapTransfer
