import Collatz.Community.Ledger.Row314D22Shield
import Collatz.Community.Ledger.Row314D22NoFloor
import Collatz.Community.Ledger.Row314MiddleFootprints
import Collatz.Community.Ledger.Row314RebookedCrossedCells1533Fees
import Collatz.Community.Ledger.TwoHelperBook
import Collatz.Community.Ledger.Row314BuyerFootprints

namespace CollatzConjecture.Row314D22Rank

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TariffBottom (parent Goal Purchases Protected)
open Row314TwoFamilyIndependentFootprints (CheapSix Checked Donors Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314D22Shield (Added Splus b d e)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

private abbrev low := Row314FootRank.low
private abbrev high := Row314FootRank.high
private noncomputable abbrev baseFee (X : ℕ → Prop) :=
  Row314TwoFamilyPrice.price CheapSix Shield LowDonors X grade
private noncomputable abbrev plainFee (X : ℕ → Prop) :=
  Row314TwoFamilyPrice.price CheapSix Splus LowDonors X grade

noncomputable def fee (old : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if Added n then min low (old n) else old n

noncomputable abbrev weight (old : ℕ → ℕ) (L : ℕ) :=
  Row314TariffBottom.weight high (fee old) L

private theorem added_phase {n : ℕ} (hit : Added n) : n%576=82 := by
  obtain ⟨u,rfl⟩ := hit
  exact Row314D22Shield.d_phase u

private theorem factor_ge (g : ℕ) : low ≤ Row314FootRank.factor g := by
  change (2 : ℕ)^30 ≤ 2^(96+32*min 15 g)
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem base_low (X : ℕ → Prop) {n : ℕ} (one : n%576=82) :
    low ≤ baseFee X n := by
  classical
  unfold baseFee
  rw [Row314TwoFamilyPrice.off_six grade (show n%4608≠946 by omega)]
  by_cases hit : Shield n
  · rw [Row314FlexiblePrice.at_low grade one hit] <;> exact le_rfl
  · rw [Row314FlexiblePrice.at_grade grade one hit]
    exact factor_ge _

theorem fee_le (old : ℕ → ℕ) (n : ℕ) : fee old n ≤ old n := by
  by_cases on : Added n
  · simp [fee,on]
  · simp [fee,on]

theorem fee_eq_of_out (old : ℕ → ℕ) {n : ℕ} (out : ¬Added n) : fee old n = old n := by
  simp [fee,out]

theorem plain_eq (X : ℕ → Prop) (n : ℕ) : fee (baseFee X) n = plainFee X n := by
  classical
  unfold baseFee plainFee
  by_cases hit : Added n
  · have one := added_phase hit
    rw [fee,if_pos hit,min_eq_left (base_low X one)]
    rw [Row314TwoFamilyPrice.off_six grade (show n%4608≠946 by omega)]
    exact (Row314FlexiblePrice.at_low grade one (Or.inr hit : Splus n)).symm
  rw [fee_eq_of_out _ hit]
  by_cases six : n%4608=946
  · by_cases cheap : CheapSix n
    · rw [Row314TwoFamilyPrice.low_six grade six cheap, Row314TwoFamilyPrice.low_six grade six cheap]
    · rw [Row314TwoFamilyPrice.high_six grade six cheap, Row314TwoFamilyPrice.high_six grade six cheap]
  rw [Row314TwoFamilyPrice.off_six grade six, Row314TwoFamilyPrice.off_six grade six]
  by_cases one : n%576=82
  · by_cases held : Shield n
    · rw [Row314FlexiblePrice.at_low grade one held,
        Row314FlexiblePrice.at_low grade one (Or.inl held : Splus n)]
    · have out : ¬ Splus n := fun h => h.elim held hit
      rw [Row314FlexiblePrice.at_grade grade one held, Row314FlexiblePrice.at_grade grade one out]
  rw [Row314FlexiblePrice.at_not_one grade one, Row314FlexiblePrice.at_not_one grade one]

private noncomputable abbrev oldWeight (old : ℕ → ℕ) (L : ℕ) :=
  Row314TariffBottom.weight high old L

private theorem weight_agrees {p q : ℕ → ℕ} {n : ℕ} (L : ℕ) (eq : p n = q n) :
    oldWeight p L n = oldWeight q L n := by
  by_cases act : Live n ∧ n%288=82
  · change ThreeRow314Price.weight L p _ n = ThreeRow314Price.weight L q _ n
    rw [ThreeRow314Price.at_open314 act.1 act.2,ThreeRow314Price.at_open314 act.1 act.2,eq]
  · change ThreeRow314Price.weight L p _ n = ThreeRow314Price.weight L q _ n
    rw [ThreeRow314Price.at_protected act,ThreeRow314Price.at_protected act]

theorem weight_le (old : ℕ → ℕ) (L n : ℕ) : weight old L n ≤ oldWeight old L n := by
  change ThreeRow314Price.weight L (fee old) _ n ≤ ThreeRow314Price.weight L old _ n
  by_cases act : Live n ∧ n%288=82
  · rw [ThreeRow314Price.at_open314 act.1 act.2,ThreeRow314Price.at_open314 act.1 act.2]
    exact Nat.mul_le_mul_right n (fee_le old n)
  · rw [ThreeRow314Price.at_protected act,ThreeRow314Price.at_protected act]

theorem weight_eq_of_out (old : ℕ → ℕ) (L : ℕ) {n : ℕ} (out : ¬Added n) :
    weight old L n = oldWeight old L n :=
  weight_agrees L (fee_eq_of_out old out)

theorem carry_order (X : ℕ → Prop) (L : ℕ) :
    Row314CarrySix.Order (Row314GradedCriterion.weight X L)
      (Row314TwoFamilyPrice.weight CheapSix Splus LowDonors X grade L) := by
  intro caller helper edge live old
  have went :=
    Row314CarrySixShield.order (R:=CheapSix) (X:=X) (L:=L)
      (fun x y ed ph => Or.inr (Or.inl ⟨ph,x,ed⟩)) caller helper edge live old
  have same (n : ℕ) : weight (baseFee X) L n =
      Row314TwoFamilyPrice.weight CheapSix Splus LowDonors X grade L n :=
    weight_agrees L (plain_eq X n)
  have out : ¬Added caller := fun h => by
    have a := added_phase h
    have s := Row314CarrySixShield.edge_six edge
    omega
  rw [←same helper,←same caller,weight_eq_of_out _ L out]
  exact (weight_le (baseFee X) L helper).trans_lt went

theorem protected_tariff {old : ℕ → ℕ} (prior : Protected high old) : Protected high (fee old) := by
  refine ⟨prior.positive, fun n => (fee_le old n).trans (prior.dominated n), ?_⟩
  intro n raised
  have out : ¬Added n := fun h => by
    have one := added_phase h
    unfold Row314OwnThreeFourFive.Raised at raised
    omega
  rw [fee_eq_of_out _ out]
  exact prior.fixed n raised

private theorem middle_own_eq (E : ℕ → Prop) {n : ℕ} (one : n%576=82) :
    fee (Row314MiddleRaise.price E) n = plainFee Donors n := by
  rw [←plain_eq]
  have same : Row314MiddleRaise.price E n = baseFee Donors n :=
    Row314MiddleRaise.non_five (by omega)
  simp [fee,same]

theorem interior_menu (E : ℕ → Prop) (L : ℕ) :
    Row314ConditionalInterior.Menu Splus (weight (Row314MiddleRaise.price E) L) := by
  have raw := Row314TwoFamilyMenus.interior (R:=CheapSix) (S:=Splus) (X:=Donors) grade L
    (fun _ _ h step => Row314D22Shield.closed h step)
    (fun _ hd => Or.inr (Or.inl hd) : ∀ n, Row314JointInterior.Donors n → LowDonors n)
  have own {n : ℕ} (one : n%576=82) :
      weight (Row314MiddleRaise.price E) L n = oldWeight (plainFee Donors) L n :=
    weight_agrees L (middle_own_eq E one)
  constructor
  · intro x y on edge cell lx ly donor foot phase smaller
    have xone : x%576=82 := by rcases cell with hx|hx <;> omega
    rw [own xone,own edge.1]
    exact raw.smaller_one x y on edge cell lx ly donor foot phase smaller
  · intro x y on cell lx ly donor row nr six notOne smaller
    have xone : x%576=82 := by rcases cell with hx|hx <;> omega
    have same : fee (Row314MiddleRaise.price E) y = plainFee Donors y := by
      have off : ¬Added y := fun h => notOne (added_phase h)
      rw [←plain_eq, fee_eq_of_out _ off, fee_eq_of_out _ off]
      exact Row314MiddleRaise.at_floor (Or.inl (Or.inr (Or.inl donor)))
    have helper : weight (Row314MiddleRaise.price E) L y = oldWeight (plainFee Donors) L y :=
      weight_agrees L same
    rw [own xone,helper]
    exact raw.bounded_other x y on cell lx ly donor row nr six notOne smaller

private theorem added_payment {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {old : ℕ→ℕ} {L : ℕ}
    (menu : Row314ConditionalInterior.Menu Splus (weight old L))
    {h : ℕ} (hit : Added (parent h)) (live : Live (parent h)) : Goal (weight old L) P h :=
  Row314ConditionalInterior.paid menu inv (Row314D22Shield.interior_of_added hit)
    (Or.inr hit) live

/-- All pre-existing purchases lift at an unchanged caller. At each discounted
caller the Interior book pays directly at the new weight. -/
theorem lift_purchases {old : ℕ→ℕ} {L : ℕ} {K P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (menu : Row314ConditionalInterior.Menu Splus (weight old L))
    (prior : Purchases (oldWeight old L) Shield K Checked P) :
    Purchases (weight old L) Splus K Checked P := by
  let replay (h : ℕ) (live : Live (parent h))
      (pay : ¬Added (parent h) → Goal (oldWeight old L) P h) : Goal (weight old L) P h := by
    intro below
    by_cases add : Added (parent h)
    · exact added_payment inv menu add live below
    · apply pay add
      intro c cp cr cheap
      apply below c cp cr
      rw [weight_eq_of_out old L add]
      exact (weight_le old L c).trans_lt cheap
  constructor
  · intro h six live
    exact replay h live (fun _ => prior.six h six live)
  · intro h one out live
    exact replay h live (fun _ => prior.one h one (fun hs => out (Or.inl hs)) live)
  · intro h five special keep live
    exact replay h live (fun _ => prior.five h five special keep live)
  · intro h tight six live
    apply replay h live
    intro off
    apply prior.legacy h _ six live
    rcases tight with ⟨one, old|new⟩ | five
    · exact Or.inl ⟨one,old⟩
    · exact (off new).elim
    · exact Or.inr five
  · intro h extra live
    exact replay h live (fun _ => prior.extra h extra live)

abbrev Sparse (old : ℕ→ℕ) (L : ℕ) (K P : ℕ→Prop) :=
  Row314TariffBottom.Sparse (weight old L) Splus K Checked P

abbrev IndependentRemaining (L : ℕ) (P : ℕ→Prop) :=
  Sparse (baseFee Donors) L (Row314StratifiedPrice.Keep LowDonors Donors) P

abbrev MiddleRemaining (L : ℕ) (P : ℕ→Prop) :=
  Sparse (Row314MiddleRaise.price Row314MiddleFootprints.Allowed) L Row314MiddleFootprints.Kept P

section Independent
open private purchases from Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

theorem independent_steps {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ IndependentRemaining L ReachesOne := by
  have menu : Row314ConditionalInterior.Menu Splus (weight (baseFee Donors) L) := by
    have ef : fee (baseFee Donors) = plainFee Donors := funext (plain_eq _)
    change Row314ConditionalInterior.Menu Splus (oldWeight (fee (baseFee Donors)) L)
    rw [ef]
    exact Row314TwoFamilyMenus.interior grade L
      (fun _ _ h step => Row314D22Shield.closed h step)
      (fun _ hd => Or.inr (Or.inl hd))
  exact Row314TariffBottom.open_steps_iff_sparse big
    (protected_tariff (Row314TwoFamilyPrice.protected_tariff CheapSix Shield LowDonors Donors grade))
    (lift_purchases invariant menu (purchases invariant))
end Independent

section Middle
open private purchases from Collatz.Community.Ledger.Row314MiddleFootprints

theorem middle_purchases {L : ℕ} {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (weight (Row314MiddleRaise.price Row314MiddleFootprints.Allowed) L)
      Splus Row314MiddleFootprints.Kept Checked P :=
  lift_purchases inv (interior_menu _ L) (purchases inv)

theorem middle_steps {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ MiddleRemaining L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (protected_tariff (Row314MiddleRaise.protected_tariff _)) (middle_purchases invariant)
end Middle

private theorem height_two (u : ℕ) : b u%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (b u) := by
  have five : b u%2304=2098 :=
    mod_val ⟨528926807602,1855425871872⟩ u _ _ (by decide) (by decide)
  have phase : b u%9437184=955954 :=
    mod_val ⟨528926807602,1855425871872⟩ u _ _ (by decide) (by decide)
  exact ⟨five, by unfold Row314OwnThreeFourFive.Raised; omega⟩

private theorem one_weight (F : ℕ→Prop) (L : ℕ) {n : ℕ} (one : n%576=82) (hit : Splus n) :
    weight (Row314MiddleRaise.price F) L n = low*n := by
  have live : Live n := by
    have eq : n=82+576*(n/576) := by omega
    rw [eq]
    exact Original54HeightOneRank.live _
  change ThreeRow314Price.weight L (fee (Row314MiddleRaise.price F)) _ n = _
  rw [ThreeRow314Price.at_open314 live (by omega), middle_own_eq F one]
  unfold plainFee
  rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade one hit]

theorem row22_pay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (F : ℕ→Prop) (L u : ℕ)
    (below : TriplingAgreementBelowWith (weight (Row314MiddleRaise.price F) L) P (b u)) :
    Q P (b u) := by
  have ⟨five, nr⟩ := height_two u
  have noFloor : ¬Row314StratifiedPrice.Floor LowDonors (b u) := Row314D22NoFloor.no_floor u
  have off : ¬Added (b u) := fun h => by have own := added_phase h; omega
  have bLive : Live (b u) := by
    have eq : b u=2098+2304*(b u/2304) := by omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  have bmin : 2^65*b u ≤ weight (Row314MiddleRaise.price F) L (b u) := by
    rw [weight_eq_of_out _ L off]
    change 2^65*b u ≤ ThreeRow314Price.weight L (Row314MiddleRaise.price F) _ (b u)
    rw [ThreeRow314Price.at_open314 bLive (by omega)]
    apply Nat.mul_le_mul_right
    calc
      2^65 ≤ Row314StratifiedPrice.price LowDonors Donors grade (b u) :=
        Row314RebookedCrossedCells1533Fees.stratified_ge grade five nr noFloor
      _ = Row314FlexiblePrice.price Shield LowDonors Donors grade (b u) :=
        (Row314FlexiblePrice.at_not_one grade (by omega)).symm
      _ = Row314MiddleRaise.old (b u) := (Row314TwoFamilyPrice.off_six grade (by omega)).symm
      _ ≤ _ := Row314MiddleRaise.old_le F _
  have dOne := Row314D22Shield.d_phase u
  have eOne := Row314D22Shield.e_phase u
  have dCost := one_weight F L dOne (Or.inr ⟨u,rfl⟩)
  have eCost := one_weight F L eOne (Or.inl (Row314D22Shield.e_shield u))
  have db : low*d u < 2^65*b u := by
    change (2:ℕ)^30*(7446431890+26121388032*u) < 2^65*(528926807602+1855425871872*u)
    norm_num
    omega
  have eb : low*e u < 2^65*b u := by
    change (2:ℕ)^30*(282412824274+990677827584*u) < 2^65*(528926807602+1855425871872*u)
    norm_num
    omega
  have contacts := TwoHelperBook.contacts 22 (218+768*u)
  have bAlign : TwoHelperBook.B 22 (218+768*u) = b u := by
    change 2256442930+2415919104*(218+768*u) = 528926807602+1855425871872*u
    omega
  have dAlign : TwoHelperBook.D 22 (218+768*u) = d u := by
    change 31767058+34012224*(218+768*u) = 7446431890+26121388032*u
    omega
  have eAlign : TwoHelperBook.E 22 (218+768*u) = e u := by
    change 1204795090+1289945088*(218+768*u) = 282412824274+990677827584*u
    omega
  rw [bAlign,dAlign,eAlign] at contacts
  apply TwoHelperPath.buy inv contacts (by unfold d; omega) (by omega)
    (by unfold e; omega) (by omega) _ below
  rw [dCost,eCost]
  exact max_lt_iff.mpr ⟨db.trans_le bmin, eb.trans_le bmin⟩

/-- The whole raw row 22 piece that is paid by the two discounted helpers. -/
def Cut (h : ℕ) : Prop := ∃ u, parent h = b u

theorem add_row22 {F K P : ℕ→Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Purchases (weight (Row314MiddleRaise.price F) L) Splus K Checked P) :
    Purchases (weight (Row314MiddleRaise.price F) L) Splus K
      (fun h => Checked h ∨ Cut h) P := by
  refine ⟨prior.six, prior.one, prior.five, prior.legacy, ?_⟩
  intro h hit live below
  rcases hit with old | ⟨u,eq⟩
  · exact prior.extra h old live below
  · change Q P (parent h)
    rw [eq] at below ⊢
    exact row22_pay inv F L u below

abbrev MiddleReduced (L : ℕ) (P : ℕ→Prop) :=
  Row314TariffBottom.Sparse
    (weight (Row314MiddleRaise.price Row314MiddleFootprints.Allowed) L)
    Splus Row314MiddleFootprints.Kept (fun h => Checked h ∨ Cut h) P

theorem middle_reduced_steps {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ MiddleReduced L ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (protected_tariff (Row314MiddleRaise.protected_tariff _))
    (add_row22 invariant (middle_purchases invariant))

#print axioms middle_reduced_steps

#print axioms carry_order
#print axioms independent_steps
#print axioms middle_steps
#print axioms row22_pay
end CollatzConjecture.Row314D22Rank


namespace CollatzConjecture.Row314D22Buyer

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

open Row314TwoFamilyIndependentFootprints (Checked)
open Row314D22Shield (Splus)
open Row314D22Rank (weight Cut)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
open private purchases from Collatz.Community.Ledger.Row314BuyerFootprints

/-- The existing Buyer promotion predicate gives the same Kept filter on the
new weight. Every previously justified purchase is reused at its original caller. -/
abbrev Remaining (L : ℕ) (P : ℕ→Prop) :=
  Row314TariffBottom.Sparse
    (weight (Row314MiddleRaise.price (Row314BuyerFootprints.Allowed L)) L)
    Splus (Row314BuyerFootprints.Kept L) (fun h => Checked h ∨ Cut h) P

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  have prior := purchases (L := L) invariant
  have moved := Row314D22Rank.lift_purchases invariant
    (Row314D22Rank.interior_menu (Row314BuyerFootprints.Allowed L) L) prior
  exact Row314TariffBottom.open_steps_iff_sparse big
    (Row314D22Rank.protected_tariff (Row314MiddleRaise.protected_tariff _))
    (Row314D22Rank.add_row22 invariant moved)

#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314D22Buyer
