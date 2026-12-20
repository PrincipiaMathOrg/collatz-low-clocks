import Collatz.Community.Ledger.Row314D7Shield
import Collatz.Community.Ledger.Row314D22Rank
import Collatz.Community.Ledger.Row314D22AtCaller
import Collatz.Community.Ledger.TwoHelperBook

namespace CollatzConjecture.Row314D7Rank

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314TariffBottom (parent Goal Purchases Protected)
open Row314TwoFamilyIndependentFootprints (CheapSix Checked Donors Shield)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314D7Shield (Added Splus d e)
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

private theorem added_phase {n : ℕ} (hit : Added n) : n%576=82 :=
  Row314D7Shield.added_phase hit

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
    (fun _ _ h step => Row314D7Shield.closed h step)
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
  Row314ConditionalInterior.paid menu inv (Row314D7Shield.interior_of_added hit)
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

def b (u : ℕ) := 7788522898+4831838208*u

theorem row7_pay {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ→Prop) (L u : ℕ)
    (callerShield : Shield (b u))
    (below : TriplingAgreementBelowWith (weight (Row314MiddleRaise.price E) L) P (b u)) :
    Q P (b u) := by
  have bOne : b u%576=82 :=
    mod_val ⟨7788522898,4831838208⟩ u _ _ (by decide) (by decide)
  have dOne := Row314D7Shield.d_phase u
  have eOne := Row314D7Shield.e_phase u
  have bCost := one_weight E L bOne (Or.inl callerShield)
  have dCost := one_weight E L dOne (Or.inr (Or.inr ⟨u,Or.inl rfl⟩))
  have eCost := one_weight E L eOne (Or.inr (Or.inr ⟨u,Or.inr rfl⟩))
  have path := TwoHelperBook.contacts 7 (412+256*u)
  have hb : TwoHelperBook.B 7 (412+256*u) = b u := by
    change 12283282+18874368*(412+256*u)=7788522898+4831838208*u
    omega
  have hd : TwoHelperBook.D 7 (412+256*u) = d u := by
    change 161938+248832*(412+256*u)=102680722+63700992*u
    omega
  have he : TwoHelperBook.E 7 (412+256*u) = e u := by
    change 91090+139968*(412+256*u)=57757906+35831808*u
    omega
  rw [hb,hd,he] at path
  apply TwoHelperPath.buy inv path (by unfold d; omega) (by omega)
    (by unfold e; omega) (by omega) _ below
  rw [dCost,eCost,bCost]
  exact max_lt_iff.mpr ⟨Nat.mul_lt_mul_of_pos_left (by unfold d b; omega) (by decide),
    Nat.mul_lt_mul_of_pos_left (by unfold e b; omega) (by decide)⟩

section Middle
open private purchases from Collatz.Community.Ledger.Row314MiddleFootprints

private noncomputable abbrev middleFee := Row314MiddleRaise.price Row314MiddleFootprints.Allowed

theorem middle_purchases {L : ℕ} {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Purchases (weight middleFee L) Splus Row314MiddleFootprints.Kept Checked P :=
  lift_purchases inv (interior_menu Row314MiddleFootprints.Allowed L) (purchases inv)

theorem row22_retained {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L u : ℕ) :
    Goal (weight middleFee L) P (Row314D22AtCaller.index u) := by
  intro below
  apply Row314D22AtCaller.middle_paid inv L u
  intro c pos row lower
  apply below c pos row
  have off : ¬ Added (parent (Row314D22AtCaller.index u)) := fun h => by
    have ph := added_phase h
    rw [Row314D22AtCaller.caller_eq] at ph
    unfold Row314D22Shield.b at ph
    omega
  rw [weight_eq_of_out middleFee L off]
  exact (weight_le middleFee L c).trans_lt lower

def Cut (h : ℕ) : Prop :=
  Row314D22AtCaller.Cut h ∨ ∃ u, parent h=b u ∧ Shield (parent h)

abbrev Remaining (L : ℕ) (P : ℕ→Prop) :=
  Row314TariffBottom.Sparse (weight middleFee L) Splus Row314MiddleFootprints.Kept
    (fun h => Checked h ∨ Cut h) P

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  apply Row314TariffBottom.open_steps_iff_sparse big
    (protected_tariff (Row314MiddleRaise.protected_tariff _))
  have p := middle_purchases (L := L) invariant
  refine ⟨p.six,p.one,p.five,p.legacy,?_⟩
  intro h covered live below
  rcases covered with old | ⟨u,rfl⟩ | ⟨u,eq,held⟩
  · exact p.extra h old live below
  · exact row22_retained invariant L u below
  · change Q ReachesOne (parent h)
    rw [eq] at held below ⊢
    exact row7_pay invariant Row314MiddleFootprints.Allowed L u held below
end Middle

#print axioms row7_pay
#print axioms row22_retained
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314D7Rank
