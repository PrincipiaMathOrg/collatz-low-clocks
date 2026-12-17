import Collatz.Community.Ledger.Original54CrossedRank
import Collatz.Community.Ledger.Row314GradedTransport
import Collatz.Community.Ledger.Row314ShieldFloor
import Collatz.Community.Ledger.Row314D22Rank

/-!
An Interior discount on the Shield-conditioned Floor rank. The minimum tariff
and purchase transport generalize @ryansandford's `Row314D22Rank` and
`Row314D22Shield`, following @mali's D22 note (n-d1510d67bd). The base rank
and replayed purchases are those of `Row314ShieldFloor` (@mali,
n-cc230d0d92), using @kelvinleung's Floor audit (n-f8320e0222).
-/

namespace CollatzConjecture.Row314InteriorDiscount

open ThreeRow224Price (Live)
open Row314TariffBottom (parent Goal Protected Purchases)
open Row314TwoFamilyIndependentFootprints (CheapSix Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)

set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

abbrev enlarge (S A : ℕ → Prop) (n : ℕ) : Prop := S n ∨ A n

noncomputable def fee (A : ℕ → Prop) (old : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if A n then min Row314FootRank.low (old n) else old n

private abbrev low := Row314FootRank.low
private abbrev high := Row314FootRank.high
private noncomputable abbrev oldWeight := Row314TariffBottom.weight high

noncomputable abbrev weight (A : ℕ → Prop) (old : ℕ → ℕ) (L : ℕ) :=
  Row314TariffBottom.weight high (fee A old) L

theorem fee_le (A : ℕ → Prop) (old : ℕ → ℕ) (n : ℕ) : fee A old n ≤ old n := by
  by_cases hit : A n
  · simpa only [fee, ite_eq_left hit] using Nat.min_le_right low (old n)
  · rw [fee, ite_eq_right hit] <;> exact Nat.le_refl _

theorem fee_eq_of_out {A : ℕ → Prop} (old : ℕ → ℕ) {n : ℕ} (out : ¬A n) :
    fee A old n = old n := by
  simp [fee, out]

private theorem weight_agrees {p q : ℕ → ℕ} {n : ℕ} (L : ℕ) (same : p n = q n) :
    oldWeight p L n = oldWeight q L n := by
  by_cases active : Live n ∧ n % 288 = 82
  · change ThreeRow314Price.weight L p _ n = ThreeRow314Price.weight L q _ n
    rw [ThreeRow314Price.at_open314 active.1 active.2,
      ThreeRow314Price.at_open314 active.1 active.2, same]
  · change ThreeRow314Price.weight L p _ n = ThreeRow314Price.weight L q _ n
    rw [ThreeRow314Price.at_protected active, ThreeRow314Price.at_protected active]

theorem weight_le (A : ℕ → Prop) (old : ℕ → ℕ) (L n : ℕ) :
    weight A old L n ≤ oldWeight old L n := by
  change ThreeRow314Price.weight L (fee A old) _ n ≤ ThreeRow314Price.weight L old _ n
  by_cases active : Live n ∧ n % 288 = 82
  · rw [ThreeRow314Price.at_open314 active.1 active.2, ThreeRow314Price.at_open314 active.1 active.2]
    exact Nat.mul_le_mul_right n (fee_le A old n)
  · rw [ThreeRow314Price.at_protected active, ThreeRow314Price.at_protected active] <;> exact Nat.le_refl _

theorem weight_eq_of_out {A : ℕ → Prop} (old : ℕ → ℕ) (L : ℕ) {n : ℕ} (out : ¬A n) :
    weight A old L n = oldWeight old L n :=
  weight_agrees L (fee_eq_of_out old out)

theorem protected_tariff {A : ℕ → Prop} {old : ℕ → ℕ}
    (phase : ∀ ⦃n⦄, A n → n % 576 = 82) (prior : Protected high old) :
    Protected high (fee A old) := by
  refine ⟨prior.positive, fun n => Nat.le_trans (fee_le A old n) (prior.dominated n), ?_⟩
  intro n raised
  have out : ¬A n := fun hit => by
    have own := phase hit
    unfold Row314OwnThreeFourFive.Raised at raised
    omega
  rw [fee_eq_of_out old out]
  exact prior.fixed n raised

private noncomputable abbrev plainFee (S : ℕ → Prop) :=
  Row314TwoFamilyPrice.price CheapSix S LowDonors Donors grade

private theorem factor_ge (g : ℕ) : low ≤ Row314FootRank.factor g := by
  change (2 : ℕ)^30 ≤ 2^(96 + 32 * min 15 g)
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem at_one {S A : ℕ → Prop} {old : ℕ → ℕ} {n : ℕ}
    (one : n % 576 = 82) (same : old n = plainFee S n) :
    fee A old n = plainFee (enlarge S A) n := by
  classical
  unfold plainFee at same ⊢
  have offSix : n % 4608 ≠ 946 := by omega
  rw [Row314TwoFamilyPrice.off_six grade offSix] at same ⊢
  by_cases added : A n
  · have enough : low ≤ old n := by
      rw [same]
      by_cases held : S n
      · rw [Row314FlexiblePrice.at_low grade one held] <;> exact Nat.le_refl _
      · rw [Row314FlexiblePrice.at_grade grade one held]
        exact factor_ge _
    rw [fee, ite_eq_left added, Nat.min_eq_left enough,
      Row314FlexiblePrice.at_low grade one (Or.inr added : enlarge S A n)]
  · rw [fee_eq_of_out old added, same]
    by_cases held : S n
    · rw [Row314FlexiblePrice.at_low grade one held,
        Row314FlexiblePrice.at_low grade one (Or.inl held : enlarge S A n)]
    · have out : ¬enlarge S A n := fun hit => hit.elim held added
      rw [Row314FlexiblePrice.at_grade grade one held,
        Row314FlexiblePrice.at_grade grade one out]

theorem one_weight {S A : ℕ → Prop} {old : ℕ → ℕ} {n : ℕ} (L : ℕ)
    (one : n % 576 = 82) (same : old n = plainFee S n) (on : enlarge S A n) :
    weight A old L n = low * n := by
  have live : Live n := by
    have eq : n = 82 + 576 * (n / 576) := by omega
    rw [eq]
    exact Original54HeightOneRank.live _
  change ThreeRow314Price.weight L (fee A old) _ n = _
  rw [ThreeRow314Price.at_open314 live (by omega), at_one one same]
  unfold plainFee
  rw [Row314TwoFamilyPrice.off_six grade (by omega), Row314FlexiblePrice.at_low grade one on]

theorem interior_menu {S A : ℕ → Prop} {old : ℕ → ℕ} (L : ℕ)
    (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (closed : ∀ x y, enlarge S A x → Row314ConditionalInterior.Transition x y → enlarge S A y)
    (old_one : ∀ ⦃n⦄, n % 576 = 82 → old n = plainFee S n)
    (old_donor : ∀ ⦃n⦄, Row314JointInterior.Donors n → old n = plainFee S n) :
    Row314ConditionalInterior.Menu (enlarge S A) (weight A old L) := by
  have raw := Row314TwoFamilyMenus.interior (R := CheapSix) (S := enlarge S A)
    (X := Donors) grade L closed
    (fun _ donor => Or.inr (Or.inl donor) : ∀ n, Row314JointInterior.Donors n → LowDonors n)
  have own {n : ℕ} (one : n % 576 = 82) :
      weight A old L n = oldWeight (plainFee (enlarge S A)) L n :=
    weight_agrees L (at_one one (old_one one))
  constructor
  · intro x y on edge cell lx ly donor foot congr smaller
    have xone : x % 576 = 82 := by rcases cell with hx | hx <;> omega
    rw [own xone, own edge.1]
    exact raw.smaller_one x y on edge cell lx ly donor foot congr smaller
  · intro x y on cell lx ly donor row nr six notOne smaller
    have xone : x % 576 = 82 := by rcases cell with hx | hx <;> omega
    have same : fee A old y = plainFee (enlarge S A) y := by
      rw [fee_eq_of_out old (fun hit => notOne (phase hit)), old_donor donor]
      unfold plainFee
      rw [Row314TwoFamilyPrice.off_six grade six, Row314TwoFamilyPrice.off_six grade six,
        Row314FlexiblePrice.at_not_one grade notOne, Row314FlexiblePrice.at_not_one grade notOne]
    have helper : weight A old L y = oldWeight (plainFee (enlarge S A)) L y :=
      weight_agrees L same
    rw [own xone, helper]
    exact raw.bounded_other x y on cell lx ly donor row nr six notOne smaller

/-- Replay at the same caller when its tariff is unchanged. At a newly
discounted caller the Interior book pays directly at the new weight. -/
theorem lift_purchases {S A : ℕ → Prop} {old : ℕ → ℕ} {L : ℕ} {K Extra P : ℕ → Prop}
    (inside : ∀ ⦃h⦄, A (parent h) → Row314JointInterior.Interior h)
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (menu : Row314ConditionalInterior.Menu (enlarge S A) (weight A old L))
    (prior : Purchases (oldWeight old L) S K Extra P) :
    Purchases (weight A old L) (enlarge S A) K Extra P := by
  let replay (h : ℕ) (live : Live (parent h))
      (pay : ¬A (parent h) → Goal (oldWeight old L) P h) : Goal (weight A old L) P h := by
    intro below
    by_cases added : A (parent h)
    · exact Row314ConditionalInterior.paid menu inv (inside added) (Or.inr added) live below
    · apply pay added
      intro c cp cr cheap
      apply below c cp cr
      rw [weight_eq_of_out old L added]
      exact Nat.lt_of_le_of_lt (weight_le A old L c) cheap
  constructor
  · intro h six live
    exact replay h live (fun _ => prior.six h six live)
  · intro h one out live
    exact replay h live (fun _ => prior.one h one (fun hs => out (Or.inl hs)) live)
  · intro h five special keep live
    exact replay h live (fun _ => prior.five h five special keep live)
  · intro h tight six live
    apply replay h live
    intro out
    apply prior.legacy h _ six live
    rcases tight with ⟨one, held | added⟩ | five
    · exact Or.inl ⟨one, held⟩
    · exact (out added).elim
    · exact Or.inr five
  · intro h extra live
    exact replay h live (fun _ => prior.extra h extra live)

/-- The generic minimum discount uses the exact fee in the checked D22 rank. -/
theorem d22_fee (old : ℕ → ℕ) :
    fee Row314D22Shield.Added old = Row314D22Rank.fee old := rfl

end CollatzConjecture.Row314InteriorDiscount

namespace CollatzConjecture.Row314ShieldFloorDiscount

open Row314TariffBottom (parent Protected Purchases Sparse)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors Checked)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314MiddleFootprints (Allowed)
open Row314ShieldFloor (price' weight' Kept')
open private purchases from Collatz.Community.Ledger.Row314ShieldFloor
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

abbrev ShieldPlus (A : ℕ → Prop) := Row314InteriorDiscount.enlarge Shield A

noncomputable abbrev fee (A : ℕ → Prop) :=
  Row314InteriorDiscount.fee A (price' Allowed)

noncomputable abbrev weight (A : ℕ → Prop) (L : ℕ) :=
  Row314InteriorDiscount.weight A (price' Allowed) L

theorem weight_eq_of_out {A : ℕ → Prop} (L : ℕ) {n : ℕ} (out : ¬A n) :
    weight A L n = weight' Allowed L n :=
  Row314InteriorDiscount.weight_eq_of_out (price' Allowed) L out

theorem protected_tariff {A : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82) :
    Protected Row314FootRank.high (fee A) :=
  Row314InteriorDiscount.protected_tariff phase (Row314ShieldFloor.protected_tariff Allowed)

private theorem old_one {n : ℕ} (one : n % 576 = 82) :
    price' Allowed n = Row314MiddleRaise.old n :=
  Row314ShieldFloor.non_five (by omega)

theorem one_weight {A : ℕ → Prop} (L : ℕ) {n : ℕ} (one : n % 576 = 82)
    (on : ShieldPlus A n) : weight A L n = Row314FootRank.low * n :=
  Row314InteriorDiscount.one_weight L one (old_one one) on

theorem interior_menu {A : ℕ → Prop} (L : ℕ)
    (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (closed : ∀ x y, ShieldPlus A x → Row314ConditionalInterior.Transition x y → ShieldPlus A y) :
    Row314ConditionalInterior.Menu (ShieldPlus A) (weight A L) :=
  Row314InteriorDiscount.interior_menu L phase closed (fun _ one => old_one one)
    (fun _ donor => Row314ShieldFloor.at_floor (Or.inl (Or.inr (Or.inl donor))))

theorem extend_purchases {A P : ℕ → Prop} {L : ℕ}
    (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inside : ∀ ⦃h⦄, A (parent h) → Row314JointInterior.Interior h)
    (closed : ∀ x y, ShieldPlus A x → Row314ConditionalInterior.Transition x y → ShieldPlus A y)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (weight A L) (ShieldPlus A) Kept' Checked P :=
  Row314InteriorDiscount.lift_purchases inside inv (interior_menu L phase closed) (purchases inv)

theorem d22_phase {n : ℕ} (hit : Row314D22Shield.Added n) : n % 576 = 82 := by
  obtain ⟨u, rfl⟩ := hit
  exact Row314D22Shield.d_phase u

theorem d22_purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (weight Row314D22Shield.Added L) Row314D22Shield.Splus Kept' Checked P :=
  extend_purchases (fun _ hit => d22_phase hit) (fun _ hit => Row314D22Shield.interior_of_added hit)
    (fun _ _ held step => Row314D22Shield.closed held step) inv

theorem d22_weight (L : ℕ) :
    weight Row314D22Shield.Added L = Row314D22Rank.weight (price' Allowed) L :=
  rfl

theorem open_steps_iff_remaining {A : ℕ → Prop} {L : ℕ} (big : 2^77 < L)
    (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (inside : ∀ ⦃h⦄, A (parent h) → Row314JointInterior.Interior h)
    (closed : ∀ x y, ShieldPlus A x → Row314ConditionalInterior.Transition x y → ShieldPlus A y) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Sparse (weight A L) (ShieldPlus A) Kept' Checked ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big (protected_tariff phase)
    (extend_purchases phase inside closed invariant)

#print axioms extend_purchases
#print axioms d22_purchases
#print axioms open_steps_iff_remaining


open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314D22Shield (b d e)
open Row314FootRank (low)
open Row314D22Rank (Cut)
open private height_two from Collatz.Community.Ledger.Row314D22Rank

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

/-- Adapt @ryansandford’s D22 two-helper receipt to the raised Floor and any
larger phase-one discount. The previous lower bound still holds at b, even
if that buyer was itself promoted by the new Floor rule. -/
theorem row22_pay {A P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (phase : ∀ ⦃n⦄, A n → n%576=82) (d22 : ∀ u, A (d u)) (L u : ℕ)
    (below : TriplingAgreementBelowWith (weight A L) P (b u)) :
    Q P (b u) := by
  have ⟨five, nr⟩ := height_two u
  have noFloor : ¬Row314StratifiedPrice.Floor LowDonors (b u) := Row314D22NoFloor.no_floor u
  have off : ¬A (b u) := fun h => by have own := phase h; omega
  have bLive : Live (b u) := by
    have eq : b u=2098+2304*(b u/2304) := by omega
    rw [eq]
    exact Original54CrossedRank.h2live _
  have bmin : 2^65*b u ≤ weight A L (b u) := by
    rw [weight_eq_of_out L off]
    change 2^65*b u ≤ ThreeRow314Price.weight L (price' Allowed) _ (b u)
    rw [ThreeRow314Price.at_open314 bLive (by omega)]
    apply Nat.mul_le_mul_right
    calc
      2^65 ≤ Row314StratifiedPrice.price LowDonors Donors grade (b u) :=
        Row314RebookedCrossedCells1533Fees.stratified_ge grade five nr noFloor
      _ = Row314FlexiblePrice.price Shield LowDonors Donors grade (b u) :=
        (Row314FlexiblePrice.at_not_one grade (by omega)).symm
      _ = Row314MiddleRaise.old (b u) := (Row314TwoFamilyPrice.off_six grade (by omega)).symm
      _ ≤ _ := Row314ShieldFloor.old_le Allowed _
  have dOne := Row314D22Shield.d_phase u
  have eOne := Row314D22Shield.e_phase u
  have dCost := one_weight (A:=A) L dOne (Or.inr (d22 u))
  have eCost := one_weight (A:=A) L eOne (Or.inl (Row314D22Shield.e_shield u))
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


/-- Add row 22 without changing the other cuts or the current rank. -/
theorem add_row22 {A K Extra P : ℕ→Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (phase : ∀ ⦃n⦄, A n → n%576=82) (d22 : ∀ u, A (d u))
    (prior : Purchases (weight A L) (ShieldPlus A) K Extra P) :
    Purchases (weight A L) (ShieldPlus A) K (fun h => Extra h ∨ Cut h) P := by
  refine ⟨prior.six, prior.one, prior.five, prior.legacy, ?_⟩
  intro h hit live below
  rcases hit with old | ⟨u,eq⟩
  · exact prior.extra h old live below
  · change Q P (parent h)
    rw [eq] at below ⊢
    exact row22_pay inv phase d22 L u below

/-- Carry *any* suite of receipts on the new Floor into the D22 extension. -/
theorem d22_extend {K Extra P : ℕ→Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Purchases (weight' Allowed L) Shield K Extra P) :
    Purchases (weight Row314D22Shield.Added L) Row314D22Shield.Splus K
      (fun h => Extra h ∨ Cut h) P := by
  have phase : ∀ ⦃n⦄, Row314D22Shield.Added n → n%576=82 := fun _ hit => d22_phase hit
  have menu := interior_menu L phase (fun _ _ held step => Row314D22Shield.closed held step)
  exact add_row22 inv phase (fun u => ⟨u,rfl⟩)
    (Row314InteriorDiscount.lift_purchases
      (fun _ hit => Row314D22Shield.interior_of_added hit) inv menu prior)

theorem d22_steps {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Row314TariffBottom.Sparse (weight Row314D22Shield.Added L) Row314D22Shield.Splus
      Kept' (fun h => Checked h ∨ Cut h) ReachesOne :=
  Row314TariffBottom.open_steps_iff_sparse big
    (protected_tariff (A:=Row314D22Shield.Added) (fun _ hit => d22_phase hit))
    (d22_extend invariant (purchases invariant))

#print axioms row22_pay
#print axioms d22_extend
#print axioms d22_steps

open Row314CommonRank (Paid)
open Row314TariffBottom (Tight)
open Original54CrossedRank (Swapped)

/-- Any surviving buyer keeps its old budget. All helpers weakly decrease,
including helpers that came from a different table. -/
theorem carry_order {A : ℕ → Prop} {h : ℕ} (L : ℕ)
    (inside : ∀ ⦃j⦄, A (parent j) → Row314JointInterior.Interior j)
    (unlisted : ¬Checked h) :
    ∀ c, weight' Allowed L c < weight' Allowed L (parent h) →
      weight A L c < weight A L (parent h) := by
  have outside : ¬ A (parent h) := fun hit => unlisted (Or.inr (Or.inr (Or.inl (inside hit))))
  intro c less
  rw [weight_eq_of_out L outside]
  exact Nat.lt_of_le_of_lt (Row314InteriorDiscount.weight_le A (price' Allowed) L c) less

theorem carry_paid {A : ℕ → Prop} {L h : ℕ}
    (inside : ∀ ⦃j⦄, A (parent j) → Row314JointInterior.Interior j)
    (unlisted : ¬Checked h) (old : Paid (weight' Allowed L) h) :
    Paid (weight A L) h :=
  Row314GradedTransport.paid_of_order (carry_order L inside unlisted) old

theorem carry_crossed {A : ℕ → Prop} {L h : ℕ}
    (inside : ∀ ⦃j⦄, A (parent j) → Row314JointInterior.Interior j)
    (unlisted : ¬Checked h) (old : Swapped (weight' Allowed L) (parent h)) :
    Swapped (weight A L) (parent h) := by
  obtain ⟨d,i,j,k,l,pos,row,lt,left,right⟩ := old
  exact ⟨d,i,j,k,l,pos,row,carry_order L inside unlisted d lt,left,right⟩

/-- The enlarged Shield introduces no unlisted caller. Both the original
Paid test and any actual crossed purchase persist at every such buyer. -/
theorem residual_subset {A : ℕ → Prop} {L h : ℕ}
    (inside : ∀ ⦃j⦄, A (parent j) → Row314JointInterior.Interior j)
    (tight : Tight (ShieldPlus A) Kept' h)
    (special : h%32768≠20871) (six : ¬Row314CompSixCuts.Six h) (unlisted : ¬Checked h)
    (unpaid : ¬Paid (weight A L) h) (uncrossed : ¬Swapped (weight A L) (parent h)) :
    Row314ShieldFloor.Explicit' h ∧ ¬Paid (weight' Allowed L) h ∧
      ¬Swapped (weight' Allowed L) (parent h) := by
  refine ⟨⟨?_,special,six,unlisted⟩,fun old => unpaid (carry_paid inside unlisted old),
    fun old => uncrossed (carry_crossed inside unlisted old)⟩
  rcases tight with ⟨even,orig|added⟩|five
  · exact Or.inl ⟨even,orig⟩
  · exact (unlisted (Or.inr (Or.inr (Or.inl (inside added))))).elim
  · exact Or.inr five

#print axioms residual_subset

end CollatzConjecture.Row314ShieldFloorDiscount
