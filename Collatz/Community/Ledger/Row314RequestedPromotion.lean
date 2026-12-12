import Collatz.Community.Ledger.Row314SelectivePromotion

namespace CollatzConjecture.Row314RequestedPromotion
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeRow224Closed (scale)
open Row314FootRank (low high factor idx)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Donors Checked protected_five_iff)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314TariffBottom (parent)
open Row314CarrySix (Edge)
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)
open private source from Collatz.Community.Ledger.Row314FootInterior
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 4096

/-- Close only the height-one ticket requests under further companion-six
requests. A direct-image declaration by itself gives no discount. -/
inductive CheapSix : ℕ → Prop where
  | own {b} : Row314TwoFamilyIndependentOne.SixDonor b → CheapSix b
  | next {a b} : CheapSix a → Edge a b → b%4608=946 → CheapSix b

theorem subset {b} (hit : CheapSix b) : Row314TwoFamilyIndependentFootprints.CheapSix b := by
  cases hit with
  | own h => exact .inl h
  | next _ edge row => exact .inr (.inl ⟨row,_,edge⟩)

/-- Charge the two source families more only where they are not
requested by another companion-six book. -/
def Lender (b : ℕ) : Prop :=
  CheapSix b ∧ b%4608=946 ∧ (∀ a, ¬Edge a b) ∧
    ((∃ t, b=610846642+362797056*t) ∨ Row314Ray40Price.Lender b)

def R (b : ℕ) : Prop := CheapSix b ∧ ¬Lender b

/-- This is a certificate at an absolute threshold. Only unchanged
companion-six comparisons can occur on its right hand side. -/
def Ready (b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) →
    (∀ c, Live c → c%4608=946 → R c → 2^94*c<2^128*b → Q P c) → Q P b

structure Buyer (b : ℕ) : Prop where
  one : b%576=82
  direct : ¬Called Need b
  interior : ∀ a, ¬Row314ConditionalInterior.Transition a b
  funding : ∀ a, CheapSix a → Edge a b → Lender a
  path : Ready b

theorem buyer_one {b} (hit : Buyer b) : b%576=82 := hit.one
theorem lender_six {b} (hit : Lender b) : b%4608=946 := hit.2.1
theorem lender_cheap {b} (hit : Lender b) : CheapSix b := hit.1

inductive Demand : ℕ → Prop where
  | direct {b} : Called Need b → Demand b
  | carry {a b} : CheapSix a → Edge a b → Demand b
  | inner {a b} : Demand a → ¬Buyer a → Row314ConditionalInterior.Transition a b → Demand b

def Shield (b : ℕ) : Prop :=
  (Row314TwoFamilyIndependentFootprints.Shield b ∧ Demand b) ∧ ¬Buyer b

def higher (q : ℕ) : ℕ := grade q + 2

noncomputable abbrev reference := Row314TwoFamilyPrice.price R Shield LowDonors Donors higher
noncomputable abbrev refWeight (L : ℕ) := Row314TwoFamilyPrice.weight R Shield LowDonors Donors higher L

noncomputable def fee (b : ℕ) : ℕ := by
  classical
  exact if Lender b then 2^158 else if Buyer b then 2^128 else reference b

noncomputable abbrev stock (L : ℕ) := Row314TariffBottom.weight high fee L

theorem at_buyer {b} (hit : Buyer b) : fee b = 2^128 := by
  have one := buyer_one hit
  have no : ¬Lender b := fun h => by have := lender_six h; omega
  simp [fee,no,hit]

theorem at_lender {b} (hit : Lender b) : fee b = 2^158 := by
  simp [fee,hit]

theorem ordinary {b} (nl : ¬Lender b) (nb : ¬Buyer b) : fee b = reference b := by
  simp [fee,nl,nb]

theorem positive (b : ℕ) : 0 < fee b := by
  unfold fee
  split
  · decide
  split
  · decide
  exact Row314TwoFamilyPrice.positive R Shield LowDonors Donors higher b

theorem fee_bound (b : ℕ) : fee b ≤ reference b := by
  by_cases dl : Lender b
  · rw [at_lender dl,reference,Row314TwoFamilyPrice.high_six higher (lender_six dl) (fun r => r.2 dl)]
    decide
  by_cases bb : Buyer b
  · have one := buyer_one bb
    rw [at_buyer bb,reference,Row314TwoFamilyPrice.off_six higher (by omega),
      Row314FlexiblePrice.at_grade higher one (fun s => s.2 bb)]
    exact (by decide : 2^128 ≤ factor 1).trans (Row314FootRank.factor_mono (Nat.succ_pos _))
  exact (ordinary dl bb).le

theorem tariff : Row314TariffBottom.Protected high fee := by
  have old := Row314TwoFamilyPrice.protected_tariff R Shield LowDonors Donors higher
  refine ⟨old.positive,fun b => (fee_bound b).trans (old.dominated b),?_⟩
  intro b raised
  apply Eq.trans _ (old.fixed b raised)
  unfold Row314OwnThreeFourFive.Raised at raised
  exact ordinary (fun z => by have := lender_six z; omega)
    (fun z => by have := buyer_one z; omega)

theorem ref_le (L c : ℕ) : stock L c ≤ refWeight L c := by
  by_cases ac : Live c ∧ c%288=82
  · rw [stock,refWeight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,Row314TariffBottom.weight,
      ThreeRow314Price.at_open314 ac.1 ac.2,ThreeRow314Price.at_open314 ac.1 ac.2]
    exact Nat.mul_le_mul_right _ (fee_bound c)
  apply le_of_eq
  simp only [stock,refWeight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected ac]

theorem ref_below {P : ℕ → Prop} {L b : ℕ} (nl : ¬Lender b) (nb : ¬Buyer b)
    (below : TriplingAgreementBelowWith (stock L) P b) :
    TriplingAgreementBelowWith (refWeight L) P b := by
  have eq : stock L b = refWeight L b := by
    by_cases ac : Live b ∧ b%288=82
    · simp only [stock,refWeight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,
        ThreeRow314Price.at_open314 ac.1 ac.2,ordinary nl nb,reference]
    simp only [stock,refWeight,Row314TwoFamilyPrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_protected ac]
  exact fun c pos row lt => below c pos row ((ref_le L c).trans_lt (lt.trans_eq eq.symm))

theorem same_price {b} (off : b%576≠82) :
    Row314StratifiedPrice.price LowDonors Donors higher b =
    Row314StratifiedPrice.price LowDonors Donors grade b := by
  simp only [Row314StratifiedPrice.price,Row314FootRank.price,ite_eq_right off]

theorem same {b} (off : b%576≠82) (six : b%4608≠946) :
    fee b = Row314StratifiedPrice.price LowDonors Donors grade b := by
  rw [ordinary (fun h => six (lender_six h)) (fun h => off (buyer_one h)),reference,
    Row314TwoFamilyPrice.off_six higher six,Row314FlexiblePrice.at_not_one higher off,same_price off]

theorem low_six {b} (six : b%4608=946) (r : R b) : fee b=2^94 := by
  rw [ordinary r.2 (fun h => by have := buyer_one h; omega),reference,
    Row314TwoFamilyPrice.low_six higher six r]
  rfl

theorem high_six {b} (six : b%4608=946) (outside : ¬CheapSix b) : fee b=2^600 := by
  rw [ordinary (fun h => outside (lender_cheap h)) (fun h => by have := buyer_one h; omega),
    reference,Row314TwoFamilyPrice.high_six higher six (fun h => outside h.1)]
  rfl

theorem shield_fee {b} (one : b%576=82) (held : Shield b) : fee b = low := by
  rw [ordinary (fun h => by have := lender_six h; omega) held.2,reference,
    Row314TwoFamilyPrice.off_six higher (by omega),Row314FlexiblePrice.at_low higher one held]

theorem shifted (q : ℕ) : factor (higher q) = 2^64*factor (grade q) := by
  have ge := Row314TwoFamilyPrice.grade_bound q
  unfold higher factor
  rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),←pow_add]
  congr 1
  omega

theorem outside_fee {b} (one : b%576=82) (outside : ¬Shield b) (nb : ¬Buyer b) :
    fee b = 2^64*factor (grade (idx b)) := by
  rw [ordinary (fun h => by have := lender_six h; omega) nb,reference,
    Row314TwoFamilyPrice.off_six higher (by omega),Row314FlexiblePrice.at_grade higher one outside,shifted]


theorem pay {P : ℕ → Prop} {L b : ℕ} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (mark : Buyer b) (live : Live b) (below : TriplingAgreementBelowWith (stock L) P b) : Q P b := by
  apply mark.path P inv
  intro c lc six called price
  have addr := mark.one
  apply below c (by omega) (by omega)
  rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (by omega),
    ThreeRow314Price.at_open314 lc (by omega),low_six six called,at_buyer mark]
  exact price

noncomputable abbrev base := Row314FlexiblePrice.price Row314RebookedFootprints.Shield LowDonors Donors grade
noncomputable abbrev original := Row314GradedCriterion.weight Donors
noncomputable abbrev ordinaryFee := Row314TwoFamilyPrice.price CheapSix (fun _ => False) LowDonors Donors grade
noncomputable abbrev ordinaryWeight := Row314TwoFamilyPrice.weight CheapSix (fun _ => False) LowDonors Donors grade

theorem active {b L} (live : Live b) (row : b%288=82) : stock L b = fee b*b :=
  ThreeRow314Price.at_open314 live row

theorem former {b L} (live : Live b) (row : b%288=82) : original L b = base b*b :=
  ThreeRow314Price.at_open314 live row

private theorem compare {g : ℕ → ℕ} {K : ℕ} (pos : 0 < K) (lim : ∀ c, fee c ≤ K*g c) (L c : ℕ) :
    stock L c ≤ K*Row314TariffBottom.weight high g L c := by
  by_cases ac : Live c ∧ c%288=82
  · simp only [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 ac.1 ac.2,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (lim c)
  simp only [stock,Row314TariffBottom.weight,ThreeRow314Price.at_protected ac]
  exact Nat.le_mul_of_pos_left _ pos

theorem one_cap {c} (one : c%576=82) : fee c ≤ 2^64*factor (grade (idx c)) := by
  apply (fee_bound c).trans
  rw [reference,Row314TwoFamilyPrice.off_six higher (by omega),←shifted]
  exact Row314FlexiblePrice.own_cap higher one

theorem factor_floor (q : ℕ) : 2^128 ≤ factor (grade q) :=
  (by decide : 2^128 ≤ factor 1).trans (Row314FootRank.factor_mono (Row314OwnOneFullGradeTable.positive q))

/-- Inside an unshielded height-one proof, even a call to the newly
priced lender costs at most 2^64 times its original price. -/
theorem ordinary_cap (c : ℕ) : fee c ≤ 2^64*ordinaryFee c := by
  by_cases one : c%576=82
  · rw [ordinaryFee,Row314TwoFamilyPrice.off_six grade (by omega),
      Row314FlexiblePrice.at_grade grade one (fun h => h)]
    exact one_cap one
  by_cases six : c%4608=946
  · by_cases called : CheapSix c
    · rw [ordinaryFee,Row314TwoFamilyPrice.low_six grade six called]
      by_cases raised : Lender c
      · rw [at_lender raised]; decide
      rw [low_six six ⟨called,raised⟩]; decide
    rw [high_six six called,ordinaryFee,Row314TwoFamilyPrice.high_six grade six called]
    decide
  rw [same one six,ordinaryFee,Row314TwoFamilyPrice.off_six grade six,Row314FlexiblePrice.at_not_one grade one]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem own {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h : ℕ)
    (family : h%2=0) (outside : ¬Shield (parent h)) (live : Live (parent h))
    (below : TriplingAgreementBelowWith (stock L) P (parent h)) : Q P (parent h) := by
  by_cases special : Buyer (parent h)
  · exact pay inv special live below
  have one : parent h%576=82 := by unfold parent; omega
  have eq : stock L (parent h) = 2^64*ordinaryWeight L (parent h) := by
    rw [active live (by omega),outside_fee one outside special,ordinaryWeight,Row314TwoFamilyPrice.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (by omega),
      Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_grade grade one (fun x => x),
      Nat.mul_assoc]
  have small : TriplingAgreementBelowWith (ordinaryWeight L) P (parent h) := by
    intro c pos row lt
    exact below c pos row ((compare (g:=ordinaryFee) (K:=2^64) (by decide) ordinary_cap L c).trans_lt
      ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<2^64)).trans_eq eq.symm))
  exact Row314TwoFamilyIndependentOne.paid (S:=fun _ => False)
    (fun _ z => CheapSix.own z) (fun _ z => z.2.elim) (fun _ z => Or.inr (Or.inl z))
    inv family (fun z => z) live small

theorem ceiling_cap (c : ℕ) : fee c ≤ Row314TwoFamilyPrice.gain*base c := by
  by_cases six : c%4608=946
  · rw [base,Row314TwoFamilyPrice.old_six grade six]
    apply (fee_bound c).trans
    by_cases on : R c
    · rw [reference,Row314TwoFamilyPrice.low_six higher six on]; decide
    rw [reference,Row314TwoFamilyPrice.high_six higher six on]; decide
  by_cases one : c%576=82
  · apply (one_cap one).trans
    have minFee : low ≤ base c := by
      by_cases on : Row314RebookedFootprints.Shield c
      · exact (Row314FlexiblePrice.at_low grade one on).ge
      rw [base,Row314FlexiblePrice.at_grade grade one on]
      exact (by decide : low ≤ 2^128).trans (factor_floor _)
    exact (Nat.mul_le_mul_left (2^64) (Row314FootRank.factor_mono (Row314TwoFamilyPrice.grade_bound (idx c)))).trans
      ((by decide : 2^64*factor 8 ≤ Row314TwoFamilyPrice.gain*low).trans
        (Nat.mul_le_mul_left _ minFee))
  rw [same one six,base,Row314FlexiblePrice.at_not_one grade one]
  exact Nat.le_mul_of_pos_left _ (by decide)

/-- All entries of the companion-six menu enjoy this upper bound. -/
theorem size_upper {b c} (edge : Edge b c) : c ≤ 2^29*b := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  have ok : ∀ g ∈ gs, g.form.constant ≤ 2^29*f.constant ∧ g.form.slope ≤ 2^29*f.slope := by
    cases reg <;> decide +kernel
  obtain ⟨p,q⟩ := ok g mem
  unfold ThreeHeightSixGateCertificates.value
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add p (Nat.mul_le_mul_right _ q)

private theorem six_eq {b L} (live : Live b) (six : b%4608=946) : original L b = 2^94*b := by
  rw [former live (by omega),base,Row314TwoFamilyPrice.old_six grade six]
  rfl

private theorem on_edge {L b c} (edge : Edge b c) (live : Live b)
    (lowB : CheapSix b) (lt : original L c < original L b) (nb : ¬Buyer c) :
    stock L c = original L c := by
  by_cases ac : Live c ∧ c%288=82
  · rw [active ac.1 ac.2,former ac.1 ac.2]
    have eq : fee c = base c := by
      by_cases six : c%4608=946
      · have cheapC : CheapSix c := .next lowB edge six
        have nd : ¬Lender c := fun z => z.2.2.1 b edge
        rw [low_six six ⟨cheapC,nd⟩,base,Row314TwoFamilyPrice.old_six grade six]
        rfl
      by_cases one : c%576=82
      · by_cases needed : Row314RebookedFootprints.Shield c
        · have held : Shield c := ⟨⟨.seed needed (.inr ⟨b,subset lowB,edge⟩),.carry lowB edge⟩,nb⟩
          rw [shield_fee one held,base,Row314FlexiblePrice.at_low grade one needed]
        have ratio := Row314Ray40Bridge.size edge
        rw [former ac.1 ac.2,six_eq live (Row314CarrySixShield.edge_six edge),base,
          Row314FlexiblePrice.at_grade grade one needed] at lt
        have highC := Nat.mul_le_mul_right c (factor_floor (idx c))
        exact False.elim (by omega)
      rw [same one six,base,Row314FlexiblePrice.at_not_one grade one]
    rw [eq]
  simp only [stock,original,Row314GradedCriterion.weight,Row314FlexiblePrice.weight,
    Row314TariffBottom.weight,ThreeRow314Price.at_protected ac]

/-- Each repriced height-one request is paid by an actual higher
caller. All other entries of the original menus are retained. -/
theorem order (L : ℕ) : Row314CarrySix.Order (original L) (stock L) := by
  intro b c edge live lt
  have six := Row314CarrySixShield.edge_six edge
  by_cases on : CheapSix b
  · by_cases marked : Buyer c
    · have highB := marked.funding b on edge
      have one := marked.one
      have lc : Live c := by
        obtain ⟨h,eq,ev⟩ : ∃ h, c=parent h ∧ h%2=0 := ⟨c/288,by unfold parent; omega,by omega⟩
        rw [eq]
        exact Row314OwnOneTwinVariableClock.own1_live ev
      rw [active lc (by omega),active live (by omega),at_lender highB,at_buyer marked]
      have size := size_upper edge
      omega
    rw [on_edge edge live on lt marked]
    apply lt.trans_le
    rw [six_eq live six,active live (by omega)]
    apply Nat.mul_le_mul_right b
    by_cases dl : Lender b
    · rw [at_lender dl]; decide
    exact (low_six six ⟨on,dl⟩).ge
  have eq : stock L b=Row314TwoFamilyPrice.gain * original L b := by
    rw [active live (by omega),high_six six on,six_eq live six,←Nat.mul_assoc]
    rfl
  exact (compare (g:=base) (K:=Row314TwoFamilyPrice.gain) (by decide) ceiling_cap L c).trans_lt
    ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<Row314TwoFamilyPrice.gain)).trans_eq eq.symm)

theorem held_foot {b : ℕ} (held : Shield b) : Row314FootRank.Foot b :=
  Row314RebookedFootprints.shield_foot (Row314TwoFamilyIndependentFootprints.previous_shield held.1.1)

theorem closed {b c : ℕ} (h : Shield b) (e : Row314ConditionalInterior.Transition b c) : Shield c := by
  refine ⟨⟨.next h.1.1 e,.inner h.1.2 h.2 e⟩,?_⟩
  exact fun hit => hit.interior b e

theorem direct_held {b : ℕ} (hit : Called Need b) : Shield b := by
  refine ⟨⟨Row314CarrySixShield.direct (Row314DirectDemand.previous hit),.direct hit⟩,?_⟩
  exact fun target => target.direct hit

theorem direct_menu (L : ℕ) : Row314DirectDemand.Menu Need LowDonors Donors grade L (stock L) := by
  constructor
  · intro b live one six
    by_cases row : b%288=82
    · rw [active live row,Row314StratifiedPrice.weight,ThreeRow314Price.at_open314 live row,same one six]
    have no : ¬(Live b ∧ b%288=82) := fun h => row h.2
    rw [stock,Row314TariffBottom.weight,Row314StratifiedPrice.weight,
      ThreeRow314Price.at_protected no,ThreeRow314Price.at_protected no]
    rfl
  intro b live hit
  have one := Row314FlexibleLowerMenus.direct_one (Row314DirectDemand.previous hit)
  rw [active live (by omega),shield_fee one (direct_held hit),Row314StratifiedPrice.weight,
    ThreeRow314Price.at_open314 live (by omega),Row314StratifiedPrice.at_noncomp5 grade (by omega)]
  exact Nat.mul_le_mul_right _ (source one)

theorem top_one {P : ℕ → Prop} {L b} (one : b%576=82) (held : Shield b)
    (below : TriplingAgreementBelowWith (stock L) P b) :
    TriplingAgreementBelowWith (refWeight L) P b :=
  ref_below (fun z => by have := lender_six z; omega) held.2 below

theorem top_five {P : ℕ → Prop} {L h} (five : h%8=7)
    (below : TriplingAgreementBelowWith (stock L) P (parent h)) :
    TriplingAgreementBelowWith (refWeight L) P (parent h) :=
  ref_below (fun z => by have eq := lender_six z; unfold parent at eq; omega)
    (fun z => by have eq := buyer_one z; unfold parent at eq; omega) below

theorem direct_paid {P : ℕ → Prop} {L v : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Row314StratDirectPlus.Cells LowDonors Donors grade v)
    (live : Live (parent (7+8*v)))
    (below : TriplingAgreementBelowWith (stock L) P (parent (7+8*v))) :
    Q P (parent (7+8*v)) := by
  by_cases sp : (7+8*v)%32768=20871
  · exact Row314CompSixRank.special_paid (h:=7+8*v) inv sp
      (tariff.retain (by unfold Row314OwnThreeFourFive.Raised; omega) below)
  by_cases kept : Keep (parent (7+8*v))
  · have good : ¬Row314OwnThreeFourFive.Raised (parent (7+8*v)) := by
      unfold Row314OwnThreeFourFive.Raised parent
      omega
    have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below good kept ⊢
    have five : (2098+2304*v)%2304=2098 := by omega
    have notFloor : ¬Row314StratifiedPrice.Floor LowDonors (2098+2304*v) := by
      intro h
      exact (Nat.ne_of_gt (Row314DirectDemand.above_floor hit))
        (Row314StratifiedPrice.at_floor grade five good kept h)
    have middle := ((protected_five_iff _).mp kept).resolve_left notFloor
    have req : Need (2098+2304*v) := ⟨live,good,middle,notFloor⟩
    exact Row314DirectDemand.covered inv (direct_menu L)
      (fun _ h => Or.inr (Or.inr (Or.inl h))) hit req
      (Row314StratifiedPrice.at_middle grade five good kept middle) live below
  exact Row314TwoFamilyPrice.compFive_off_keep (h:=7+8*v) inv (by omega) kept live (top_five (by omega) below)

theorem purchases {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314TariffBottom.Purchases (stock L) Shield Keep Checked P := by
  constructor
  · intro h group live below
    exact Row314CarrySix.paid (X:=Donors) (L:=L) (order L) inv group live below
  · exact own inv
  · intro h family _ off live below
    exact Row314TwoFamilyPrice.compFive_off_keep inv family off live (top_five family below)
  · intro h tight named _ below
    have low : TriplingAgreementBelowWith (refWeight L) P (parent h) := by
      rcases tight with ⟨even,held⟩|⟨five,_⟩
      · exact top_one (by unfold parent; omega) held below
      exact top_five five below
    exact Row314TwoFamilyLegacy.paid inv (fun _ _ h => held_foot h) tight named low
  intro h paid live below
  rcases paid with cheap|splice|interior|⟨v,rfl,direct|virtual⟩
  · have even := cheap_even cheap
    by_cases held : Shield (parent h)
    · exact Row314CheapFlex.cheap_paid inv (Row314TwoFamilyMenus.cheap higher L (fun _ hit => Or.inl hit))
        cheap (held_foot held) live (top_one (by omega) held below)
    exact own inv h even held live below
  · have even := splice_even splice
    by_cases held : Shield (parent h)
    · exact Row314CheapFlex.splice_paid inv (Row314TwoFamilyMenus.cheap higher L (fun _ hit => Or.inl hit))
        splice (held_foot held) live (top_one (by omega) held below)
    exact own inv h even held live below
  · have even := interior_even interior
    by_cases held : Shield (parent h)
    · exact Row314ConditionalInterior.paid (Row314TwoFamilyMenus.interior higher L (fun _ _ h e => closed h e)
        (fun _ hit => Or.inr (Or.inl hit))) inv interior held live
        (top_one (by omega) held below)
    exact own inv h even held live below
  · exact direct_paid inv direct live below
  · have e : parent (7+8*v)=2098+2304*v := by unfold parent; omega
    rw [e] at live below ⊢
    apply Row314VirtualTariff.covered inv _ _ live below
    · intro b donor five good
      rw [same (by omega) (by omega)]
      exact (Row314StratifiedPrice.of_A grade five good (Or.inr (Or.inr (Or.inr donor)) : LowDonors b)).le
    exact Row314VirtualTariff.of_local (fun b five => (same (by omega) (by omega)).ge) virtual

theorem prices : Row314BatchReplay.Prices fee := by
  refine ⟨tariff,positive,?_,?_⟩
  · intro c one
    by_cases held : Shield c
    · rw [shield_fee one held]; exact le_rfl
    by_cases bb : Buyer c
    · rw [at_buyer bb]; decide
    rw [outside_fee one held bb]
    exact (by decide : 2^30 ≤ 2^64*2^128).trans
      (Nat.mul_le_mul_left _ (factor_floor _))
  intro c five good donor
  rw [same (by omega) (by omega)]
  exact Row314StratifiedPrice.of_A grade five good donor

abbrev Residual := Row314BatchReplay.Residual Shield fee
noncomputable abbrev Discounted := Row314BatchReplay.Discounted Shield fee
abbrev Callback := Row314BatchReplay.Callback Shield fee
noncomputable abbrev weight := Row314BatchReplay.weight Shield fee


theorem ordinary_or_discounted {h : ℕ} (cb : Callback h) :
    Shield (parent h) ∨ Discounted (parent h) := by
  rcases cb with ⟨rem,own⟩|disc
  · rcases rem.1 with ⟨_,held⟩|⟨five,_⟩
    · exact Or.inl held
    have one := own.1
    change (82+288*h)%576=82 at one
    omega
  exact Or.inr disc

theorem not_terminal {b} (free : ∀ h, ¬Row314CostedPointed.terminal h b) : ¬Discounted b := by
  rintro ⟨_,h,_,_,_,term,_⟩
  exact free h term

theorem outside {h : ℕ} (cb : Callback h) (free : ∀ a, ¬Row314CostedPointed.terminal a (parent h)) :
    ¬Buyer (parent h) :=
  ((ordinary_or_discounted cb).resolve_right (not_terminal free)).2

theorem only_one {h : ℕ} (cb : Callback h) : Row314OwnTwoLift.OwnOne (parent h) :=
  Row314CostedPointed.only_height_one cb

theorem requested_or_terminal {h} (cb : Callback h) :
    Demand (parent h) ∨ ∃ a, Row314CostedPointed.terminal a (parent h) := by
  rcases ordinary_or_discounted cb with held|⟨_,a,_,_,_,term,_⟩
  · exact Or.inl held.1.2
  exact Or.inr ⟨a,term⟩

/-- A terminal-free height-one comparison is no longer a callback if
all actual direct, six and interior requests can be ruled out. -/
theorem discharge {h} (free : ∀ a, ¬Row314CostedPointed.terminal a (parent h))
    (direct : ¬Called Need (parent h))
    (carry : ∀ a, CheapSix a → ¬Edge a (parent h))
    (inside : ∀ a, Demand a → ¬Buyer a → ¬Row314ConditionalInterior.Transition a (parent h)) :
    ¬Callback h := by
  intro cb
  rcases requested_or_terminal cb with request|⟨a,hit⟩
  · cases request with
    | direct hit => exact direct hit
    | carry low e => exact carry _ low e
    | inner ask unmarked edge => exact inside _ ask unmarked edge
  exact free a hit

abbrev Remaining (P : ℕ → Prop) := Row314BatchReplay.Remaining Shield fee P

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne :=
  Row314BatchReplay.open_steps_iff prices (purchases invariant)

#print axioms tariff
#print axioms pay
#print axioms order
#print axioms own
#print axioms purchases
#print axioms prices
#print axioms requested_or_terminal
#print axioms discharge
#print axioms outside
#print axioms open_steps_iff
end CollatzConjecture.Row314RequestedPromotion
