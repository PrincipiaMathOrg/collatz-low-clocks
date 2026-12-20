import Collatz.Community.Ledger.Row314Spectrum

/-! # Distinguishing the two row-314 purchase predicates

There is no purchase at the last transition from the external rank to
the residual rank, even for buyers outside the Live set. At the earlier
transition the price sign of a single external partner tests Live.
Cofinality of external partners is an explicit additional hypothesis
only for the final converse about the earlier purchase predicate. -/
namespace CollatzConjecture.Row314PurchaseSeparation
open ThreeLowPairRank (Q)
open Row314CertifiedBudgetRank (Supports weight Discounted budget ceiling)
open Row314ExternalBudget (External previous)
open Row314ResidualBuyerRank (Live rank live_facts)
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent)
open Row314SmallerTransfers (Meets)
open private attained least from Collatz.Community.Ledger.Row314CertifiedBudgetRank
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
local notation "E" => Row314ExternalBudget.rank
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 8192

variable {W : ℕ → ℕ} {M N : ℕ → Prop} {b c k : ℕ}

theorem selected_cap (sel : M b) (cert : Supports W b k) :
    weight W M b ≤ 2*k := by
  classical
  have bound := least (W:=W) (M:=M) (x:=b) (.inr ⟨sel,cert⟩)
  by_cases disc : Discounted W M b
  · rw [weight,if_pos disc]
    omega
  have eq : budget W M b = W b := (attained W M b).resolve_right disc
  have ne : budget W M b ≠ k := by
    intro h
    exact disc ⟨sel,h.symm ▸ cert⟩
  have := ceiling W M b
  omega

theorem selection_mono (inc : M b → N b) :
    weight W N b ≤ weight W M b := by
  classical
  by_cases disc : Discounted W M b
  · rw [show weight W M b=2*budget W M b by rw [weight,if_pos disc]]
    exact selected_cap (inc disc.1) disc.2
  · rw [show weight W M b=2*W b+1 by rw [weight,if_neg disc]]
    exact ceiling W N b

def Transfers (c b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → Q P c → Q P b

/-- A strictly cheaper transfer to a selected buyer must be unchanged:
it cannot have received a certified even price. -/
theorem strict_transfer (sel : M b) (move : Transfers c b)
    (lt : weight W M c < weight W M b) : weight W M c=2*W c+1 := by
  classical
  by_cases disc : Discounted W M c
  · have cert : Supports W b (budget W M c) :=
      fun P inv prior => move P inv (disc.2 P inv prior)
    have cap := selected_cap sel cert
    have eq : weight W M c=2*budget W M c := by rw [weight,if_pos disc]
    omega
  · rw [weight,if_neg disc]

/-- On nested selections, a newly affordable transfer is possible only
when the buyer is still protected. -/
theorem new_transfer (inc : M b → N b) (move : Transfers c b)
    (denied : ¬ weight W M c < weight W M b)
    (allowed : weight W N c < weight W N b) : ¬ N b := by
  intro bought
  have keep := strict_transfer bought move allowed
  have small := selection_mono (W:=W) inc
  have room := ceiling W M c
  omega

theorem residual_empty (b : ℕ) : ¬Row314ResidualBuyerRank.Purchased b := by
  intro hit
  have save := hit
  obtain ⟨c,_,_,denied,allowed,move⟩ := hit
  have live : Live b := not_not.mp (new_transfer (W:=previous) (M:=External)
    (N:=fun x => ¬Live x) (b:=b) (c:=c)
    (fun ext live => ext (live_facts live).1) move denied allowed)
  obtain ⟨h,rfl,src⟩ := live
  exact Row314ExternalPartners.not_purchased src save

theorem external_inside (hit : Row314ExternalBudget.Purchased b) :
    b%576=82 ∧ ¬Live b := by
  refine ⟨?_,?_⟩
  · obtain ⟨c,_,_,_,denied,allowed,move⟩ := hit
    by_contra out
    have eq := strict_transfer (W:=previous) (M:=External) (b:=b) (c:=c) out move allowed
    have bound := ceiling previous External b
    change weight previous External c < weight previous External b at allowed
    omega
  · rintro ⟨h,rfl,src⟩
    exact src.external hit

theorem external_rank_eq (out : External c) : E c = rank c :=
  le_antisymm
    (selection_mono (W:=previous) (M:=fun x => ¬Live x) (N:=External) (fun _ => out))
    (selection_mono (W:=previous) (M:=External) (N:=fun x => ¬Live x)
      (fun ext live => ext (live_facts live).1))

theorem off_support (bp : 0<b) (bu : b%9=1) (off : ¬Live b) :
    Supports previous b (previous b) := by
  have cert : Supports old b (old b) := by
    by_contra miss
    exact off ((Row314RankSpectrum.live_iff bp bu).mpr miss)
  exact fun P inv => (Row314PrepaidRank.step_iff inv b).mp (cert P inv)

def Pair (b c : ℕ) : Prop :=
  (Meets b c ∧ Meets (9*b-1) (9*c-1)) ∨ (Meets b (9*c-1) ∧ Meets (9*b-1) c)

def Partner (b c : ℕ) : Prop := 0<c ∧ c%9=1 ∧ External c ∧ Pair b c

theorem partners (one : b%576=82) : ∃ c, Partner b c :=
  Row314ExternalPartners.all_partners one

theorem pair_labels (pair : Pair b c) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) : Q P b ↔ Q P c := by
  unfold Q
  rcases pair with ⟨lo,hi⟩ | ⟨lo,hi⟩
  · rw [meet_labels inv lo,meet_labels inv hi]
  · rw [meet_labels inv lo,meet_labels inv hi]
    exact iff_comm

theorem partner_price (one : b%576=82) (partner : Partner b c) :
    (Live b ∧ E c=E b+1) ∨ (¬Live b ∧ E c=rank b ∧ E c<E b) := by
  obtain ⟨cp,cu,out,pair⟩ := partner
  have bp : 0<b := by omega
  have bu : b%9=1 := by omega
  rw [external_rank_eq out,Row314ExternalBudget.at_height_one one]
  by_cases live : Live b
  · left
    refine ⟨live,?_⟩
    have rb : rank b=2*previous b+1 :=
      Row314CertifiedBudgetRank.at_protected (not_not_intro live)
    obtain ⟨h,rfl,src⟩ := live
    exact (Row314RankSpectrum.external_gap src cp cu out pair).trans (by rw [rb])
  · have cap : rank c ≤ 2*previous b := by
      apply (Row314RankSpectrum.threshold cp cu _).mp
      have cert := Row314OriginalWallet.supports_iff.mp (off_support bp bu live)
      exact fun P inv prior => (pair_labels pair inv).mp (cert P inv prior)
    have cuts (k : ℕ) : rank c ≤ 2*k ↔ rank b ≤ 2*k := by
      rw [← Row314RankSpectrum.threshold cp cu,← Row314RankSpectrum.threshold bp bu]
      exact ⟨fun cert P inv pre => (pair_labels pair inv).mpr (cert P inv pre),
        fun cert P inv pre => (pair_labels pair inv).mp (cert P inv pre)⟩
    have be := mt (Row314RankSpectrum.odd_iff bp bu).mp live
    have ce : rank c%2 ≠ 1 :=
      fun odd => out (live_facts ((Row314RankSpectrum.odd_iff cp cu).mp odd)).1
    have x := cuts (rank c/2)
    have y := cuts (rank b/2)
    right
    exact ⟨live,by omega,by omega⟩

theorem sign (one : b%576=82) (partner : Partner b c) :
    E c < E b ↔ ¬Live b := by
  rcases partner_price one partner with ⟨live,above⟩ | ⟨off,_,lt⟩
  · exact iff_of_false (by omega) (not_not_intro live)
  · exact iff_of_true lt off

/-- At the external rank a single arbitrary partner tests the whole
Source predicate, without a cofinal supply. -/
theorem source_test {h : ℕ} (one : parent h%576=82) (partner : Partner (parent h) c) :
    Row314ResidualBuyerRank.Source h ↔ E (parent h) < E c := by
  have same : Row314ResidualBuyerRank.Source h ↔ Live (parent h) := by
    refine ⟨fun src => ⟨h,rfl,src⟩,?_⟩
    rintro ⟨g,e,src⟩
    unfold parent at e
    have : g=h := by omega
    exact this ▸ src
  rw [same]
  rcases partner_price one partner with ⟨live,above⟩ | ⟨off,_,lt⟩
  · exact iff_of_true live (by omega)
  · exact iff_of_false off (by omega)

#print axioms strict_transfer
#print axioms residual_empty
#print axioms external_inside
#print axioms partner_price
#print axioms source_test

open Row314BatchRetainedShield (stock K)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeRow224Closed (scale)
open private floor_old from Collatz.Community.Ledger.ThreeRow224Price
open private cap off_price from Collatz.Community.Ledger.ThreeHeightSixFullRank
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

private theorem low_floor (x : ℕ) : x ≤ ThreeRow303Closed.weight x := by
  classical
  by_cases bot : TriplingNineStackedThree.Bottom x
  · exact floor_old bot
  have base : x ≤ TriplingNineStackedThree.rank x := by
    unfold TriplingNineStackedThree.rank
    split
    · apply Nat.le_mul_of_pos_left
      unfold TriplingNineStackedThree.weight
      split <;> decide
    · exact (Nat.le_mul_of_pos_left x (show 0<152 by decide)).trans
        (Nat.le_mul_of_pos_left _ (by decide +kernel))
  have high : x ≤ ThreeHeightSixRank.W x := by
    rw [off_price x bot]
    exact base.trans (Nat.le_mul_of_pos_left _ (by decide +kernel))
  have pos : 0 < ThreeLowPairRank.factor ThreeRow303Closed.budget x := by
    unfold ThreeLowPairRank.factor
    split_ifs <;> decide
  exact high.trans (Nat.le_mul_of_pos_left _ pos)

theorem physical_old (x : ℕ) : x ≤ old x := by
  classical
  by_cases row : x%288=82
  · exact Row314LargeReentry.physical Extra row
  by_cases mark : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Extra x
  · exact (show old x=x from Row314CostlyTerminalLift.at_discount mark).ge
  have retained : old x=K*stock x := Row314CostlyTerminalLift.at_retained mark
  have pre : x ≤ Row224FourHeights.weight scale x := by
    unfold Row224FourHeights.weight ThreeRow224Price.W
    split
    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<scale))
    · exact (low_floor x).trans (Nat.le_mul_of_pos_left _ (by decide +kernel))
  have floor : x ≤ stock x := by
    change x ≤ ThreeRow314Price.weight scale fee
      (Row314TariffBottom.ceiling Row314FootRank.high) x
    rw [ThreeRow314Price.at_protected (fun yes => row yes.2)]
    exact pre.trans (Nat.le_mul_of_pos_left _ (by decide +kernel))
  rw [retained]
  exact floor.trans (Nat.le_mul_of_pos_left _ (by decide +kernel))

theorem physical_previous (x : ℕ) : x ≤ previous x :=
  Row314PrepaidRank.physical (physical_old x)

/-- A finite-domain closure test can supply this assumption. The
numerical table is intentionally separate from this implication. -/
def Growth (S : ℕ → Prop) : Prop :=
  (∀ b, b%576=82 → S b) ∧
  ∀ b, S b → ∃ c, b<c ∧ S c ∧ Partner b c

theorem cofinal {S : ℕ → Prop} (growth : Growth S) (one : b%576=82) (k : ℕ) :
    ∃ c, k<c ∧ 0<c ∧ c%9=1 ∧ External c ∧
      ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → (Q P b ↔ Q P c) := by
  have many (n : ℕ) : ∃ x, n≤x ∧ S x ∧
      ∀ P : ℕ → Prop, (∀ i, P i ↔ P (shortcutStep i)) → (Q P b ↔ Q P x) := by
    induction n with
    | zero => exact ⟨b,Nat.zero_le _,growth.1 b one,fun _ _ => Iff.rfl⟩
    | succ n ih =>
      obtain ⟨x,le,sx,move⟩ := ih
      obtain ⟨y,xy,sy,_,_,_,pair⟩ := growth.2 x sx
      exact ⟨y,le.trans_lt xy,sy,fun P inv => (move P inv).trans (pair_labels pair inv)⟩
  obtain ⟨x,le,sx,move⟩ := many k
  obtain ⟨y,xy,_,yp,yu,out,pair⟩ := growth.2 x sx
  exact ⟨y,le.trans_lt xy,yp,yu,out,fun P inv => (move P inv).trans (pair_labels pair inv)⟩

/-- Conditional only on the supply of growing partners. The new witness
can clear any demand on physical size and on the earlier price. -/
theorem unlimited {S : ℕ → Prop} (growth : Growth S) (one : b%576=82) (off : ¬Live b)
    (k : ℕ) : ∃ c, k<c ∧ 0<c ∧ c%9=1 ∧ External c ∧ previous b<previous c ∧
      E c<E b ∧ Transfers c b := by
  obtain ⟨d,big,pos,u,out,same⟩ := cofinal growth one (k+previous b)
  have above : previous b<previous d := by
    have := physical_previous d
    omega
  refine ⟨d,by omega,pos,u,out,above,?_,fun P inv => (same P inv).mpr⟩
  apply (Row314CertifiedBudgetRank.purchase_iff (W:=previous) (M:=External)
    (b:=b) (c:=d) (fun bad => bad one) out (not_lt_of_ge above.le)).mpr
  have cert := off_support (b:=b) (by omega) (by omega) off
  exact fun P inv prior => (same P inv).mp (cert P inv prior)

theorem external_iff {S : ℕ → Prop} (growth : Growth S) (b : ℕ) :
    Row314ExternalBudget.Purchased b ↔ b%576=82 ∧ ¬Live b := by
  refine ⟨external_inside,?_⟩
  rintro ⟨one,off⟩
  obtain ⟨c,_,pos,u,out,above,lt,move⟩ := unlimited growth one off 0
  exact ⟨c,pos,u,out,not_lt_of_ge above.le,lt,move⟩

#print axioms physical_old
#print axioms physical_previous
#print axioms cofinal
#print axioms unlimited
#print axioms external_iff
end CollatzConjecture.Row314PurchaseSeparation
