import Collatz.Community.Ledger.Row314BuyerFootprints
import Collatz.Community.Ledger.row314_h2_port_two_sources
import Collatz.Community.Ledger.row314_h2_port

namespace CollatzConjecture.Row314H2PortBank
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open Row314LocalizedFootprints (LowDonors)
open Row314MiddleRaise (price weight)
open Row314OwnOneFullGradeTable (grade)
open private replay low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
open private affineMeet from Collatz.Community.Ledger.Row314SmallerTransfers
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
open private floor_to_low from Collatz.Community.Ledger.row314_h2_port_two_sources

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 2048

/-- The original caller may purchase this entire inner comparison at its discounted price. -/
def Bank (y : ℕ) : Prop := ∃ (f : Form) (j u : ℕ) (gs : List Gate), Row314CheapOne.Book f j gs ∧
    y=value f u ∧ ∀ g∈gs, Row314StratifiedPrice.Floor LowDonors (value g.form u)

theorem buy {P E : ℕ → Prop} {L b y : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (bank : Bank y) (cap : Row314FootRank.low*y≤weight E L b)
    (below : TriplingAgreementBelowWith (weight E L) P b) : Q P y := by
  obtain ⟨f,j,u,gs,book,rfl,low⟩ := bank
  apply replay inv book.2.1 u
  intro g hg
  obtain ⟨safe,five,flat,plain,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp book.2.2 g hg)
  have gr := mod_val g.form u _ _ five flat
  have row : value g.form u%288=82 := by omega
  have live := ThreeRow224Price.live_of_cheap (safe_at safe u).1 (Or.inr row)
  have floor := low g hg
  have keep := (Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl floor)
  have fee : price E (value g.form u)=1 := by
    rw [Row314MiddleRaise.at_floor floor,Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade gr (low_at plain u) keep floor
  have size : value g.form u < Row314FootRank.low*value f u := by
    unfold value; rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right u slope)
  apply below _ (by omega) (by omega)
  calc
    weight E L (value g.form u) = value g.form u := by
      rw [weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live row,fee,Nat.one_mul]
    _ < _ := size.trans_le cap

def Meets := Row314SmallerTransfers.Meets
def Link (b y : ℕ) : Prop :=
  (Meets b y ∧ Meets (9*b-1) (9*y-1)) ∨ (Meets b (9*y-1) ∧ Meets (9*b-1) y)

theorem transport {P : ℕ → Prop} {b y : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (hit : Link b y) (q : Q P y) : Q P b := by
  rcases hit with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact (meet_labels inv lo).trans (q.trans (meet_labels inv hi).symm)
  · exact (meet_labels inv lo).trans (q.symm.trans (meet_labels inv hi).symm)

def Funded (E : ℕ → Prop) (L h : ℕ) : Prop :=
  ∃ y, Link (Row314TariffBottom.parent h) y ∧ Bank y ∧ Row314FootRank.low*y≤weight E L (Row314TariffBottom.parent h)

theorem pay {P E : ℕ → Prop} {L h : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n)) (f : Funded E L h) :
    Row314TariffBottom.Goal (weight E L) P h := by
  obtain ⟨y,link,bank,cap⟩ := f
  exact fun below => transport inv link (buy inv bank cap below)

theorem sparse_iff {P E F K Extra : ℕ → Prop} {L : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Sparse (weight E L) F K Extra P ↔
      Row314TariffBottom.Sparse (weight E L) F K (fun h => Extra h ∨ Funded E L h) P := by
  constructor
  · intro old h tight sp six unpaid rest
    exact old h tight sp six unpaid (fun r => rest (Or.inl r))
  · intro next h tight sp six unpaid prior
    by_cases hit : Funded E L h
    · exact pay inv hit
    · exact next h tight sp six unpaid (fun both => both.elim prior hit)

theorem earlier_bank {k : ℕ} (hit : Row314H2Port.Booked k) : Bank (Row314H2Port.helper k) := hit

theorem ordinary_price {E : ℕ → Prop} {b : ℕ} (five : b%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised b)
    (nf : ¬Row314StratifiedPrice.Floor LowDonors b) : 2^65 ≤ price E b := by
  apply le_trans _ (Row314MiddleRaise.old_le E b)
  rw [Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  simp only [Row314StratifiedPrice.price,ite_eq_left (show b%2304=2098 ∧ _ from ⟨five,nr⟩),ite_eq_right nf]
  split_ifs <;> decide +kernel

private theorem align {a c : TriplingLowerAffineForm} {i j n l : ℕ}
    (ap : 0<a.seed) (cp : 0<c.seed) (lo : a.Joins c i j) (hi : a.upper.Joins c.upper n l) (z : ℕ) :
    Link (a.value z) (c.value z) := by
  have u := affineMeet hi z
  rw [upper_value ap z,upper_value cp z] at u
  exact Or.inl ⟨affineMeet lo z,u⟩

abbrev idx (z : ℕ) := 39+512*(509510+589824*z)
abbrev mid (z : ℕ) := Row314TariffBottom.parent (idx z)
abbrev first (z : ℕ) := 133565009554+154618822656*z
abbrev second (z : ℕ) := 1068520076434+1236950581248*z

theorem mid_links (z : ℕ) : Link (mid z) (first z) ∧ Link (mid z) (second z) := by
  let a : TriplingLowerAffineForm := ⟨75130317874,86973087744⟩
  have e : mid z=a.value z := by dsimp [mid,idx,Row314TariffBottom.parent,a,TriplingLowerAffineForm.value]; omega
  rw [e]
  constructor
  · exact align (a:=a) (c:=⟨133565009554,154618822656⟩) (i:=4) (j:=8) (n:=12) (l:=16)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) z
  · exact align (a:=a) (c:=⟨1068520076434,1236950581248⟩) (i:=11) (j:=18) (n:=12) (l:=19)
      (by decide) (by decide) (by decide +kernel) (by decide +kernel) z

theorem source_nonfloor (z : ℕ) : ¬Row314StratifiedPrice.Floor LowDonors (mid z) := by
  intro hit
  have eq : mid z=Row314H2PortTwoSources.source (509510+589824*z) := by
    unfold mid idx Row314TariffBottom.parent Row314H2PortTwoSources.source; omega
  rw [eq] at hit
  obtain ⟨w,e,_⟩ := floor_to_low _ hit
  change 11314+147456*(509510+589824*z)=290830429234+231928233984*w at e
  omega

theorem mid_funded {E : ℕ → Prop} (L z : ℕ)
    (hit : Bank (first z) ∨ Bank (second z)) : Funded E L (idx z) := by
  have form : mid z=value ⟨75130317874,86973087744⟩ z := by
    dsimp [mid,idx,Row314TariffBottom.parent,value]; omega
  have row : mid z%2304=2098 := by dsimp [mid,idx,Row314TariffBottom.parent]; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (mid z) := by unfold Row314OwnThreeFourFive.Raised mid idx Row314TariffBottom.parent; omega
  have live : Live (mid z) := by
    rw [form]
    exact ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨75130317874,86973087744⟩) (by decide +kernel) z).1 (Or.inr (by dsimp [value]; omega))
  have budget : 2^65*mid z≤weight E L (mid z) := by
    rw [weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (by omega)]
    exact Nat.mul_le_mul_right _ (ordinary_price row nr (source_nonfloor z))
  have links := mid_links z
  rcases hit with left|right
  · exact ⟨first z,links.1,left,le_trans (by dsimp [Row314FootRank.low,first,mid,idx,Row314TariffBottom.parent]; omega) budget⟩
  · exact ⟨second z,links.2,right,le_trans (by dsimp [Row314FootRank.low,second,mid,idx,Row314TariffBottom.parent]; omega) budget⟩

#print axioms sparse_iff
#print axioms mid_funded
end CollatzConjecture.Row314H2PortBank

