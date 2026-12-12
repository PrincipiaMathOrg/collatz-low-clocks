import Collatz.Community.Ledger.Row314Ray40Price
import Collatz.Community.Ledger.Row314Ray40Requests
import Collatz.Community.Ledger.Row314RequestedShield

namespace CollatzConjecture.Row314Ray40Bridge
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (low high factor idx)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Donors Checked protected_five_iff)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314TariffBottom (parent)
open Row314CarrySix (Edge)
open Row314Ray40Price
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)
open ThreeHeightSixGateCertificates (Form value safe_at)
open private source from Collatz.Community.Ledger.Row314FootInterior
open private cheap_even splice_even from Collatz.Community.Ledger.Row314LocalizedFootprints
open private interior_even from Collatz.Community.Ledger.Row314FlexibleCriterion
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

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

theorem one_cap {c} (one : c%576=82) : fee c ≤ 2^32*factor (grade (idx c)) := by
  apply (fee_bound c).trans
  rw [reference,Row314TwoFamilyPrice.off_six higher (by omega),←shifted]
  exact Row314FlexiblePrice.own_cap higher one

theorem factor_floor (q : ℕ) : 2^128 ≤ factor (grade q) :=
  (by decide : 2^128 ≤ factor 1).trans (Row314FootRank.factor_mono (Row314OwnOneFullGradeTable.positive q))

/-- Inside an unshielded height-one proof, even a call to the newly
priced lender costs at most 2^32 times its original price. -/
theorem ordinary_cap (c : ℕ) : fee c ≤ 2^32*ordinaryFee c := by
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
  · obtain ⟨t,eq⟩ := special
    rw [eq] at live below ⊢
    exact Row314Ray40Price.pay inv t live below
  have one : parent h%576=82 := by unfold parent; omega
  have eq : stock L (parent h) = 2^32*ordinaryWeight L (parent h) := by
    rw [active live (by omega),outside_fee one outside special,ordinaryWeight,Row314TwoFamilyPrice.weight,
      Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (by omega),
      Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_grade grade one (fun x => x),
      Nat.mul_assoc]
  have small : TriplingAgreementBelowWith (ordinaryWeight L) P (parent h) := by
    intro c pos row lt
    exact below c pos row ((compare (g:=ordinaryFee) (K:=2^32) (by decide) ordinary_cap L c).trans_lt
      ((Nat.mul_lt_mul_of_pos_left lt (by decide : 0<2^32)).trans_eq eq.symm))
  exact Row314TwoFamilyIndependentOne.paid (S:=fun _ => False)
    (fun _ z => Or.inl z) (fun _ z => z.2.elim) (fun _ z => Or.inr (Or.inl z))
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
    exact (Nat.mul_le_mul_left (2^32) (Row314FootRank.factor_mono (Row314TwoFamilyPrice.grade_bound (idx c)))).trans
      ((by decide : 2^32*factor 8 ≤ Row314TwoFamilyPrice.gain*low).trans
        (Nat.mul_le_mul_left _ minFee))
  rw [same one six,base,Row314FlexiblePrice.at_not_one grade one]
  exact Nat.le_mul_of_pos_left _ (by decide)

/-- A coarse size bound on every edge of all 867 source books,
including those whose gate is not at height one. -/
theorem size {b c} (edge : Edge b c) : b ≤ 64*c := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  have ok : ∀ g ∈ gs, f.constant ≤ 64*g.form.constant ∧ f.slope ≤ 64*g.form.slope := by
    cases reg <;> decide +kernel
  obtain ⟨p,q⟩ := ok g mem
  unfold value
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
      · have cheapC : CheapSix c := .inr (.inl ⟨six,b,edge⟩)
        have nd : ¬Lender c := by
          rintro ⟨t,e⟩
          rw [e] at edge
          exact Row314Ray40Requests.no_six edge
        rw [low_six six ⟨cheapC,nd⟩,base,Row314TwoFamilyPrice.old_six grade six]
        rfl
      by_cases one : c%576=82
      · by_cases needed : Row314RebookedFootprints.Shield c
        · have held : Shield c := ⟨.seed needed (.inr ⟨b,lowB,edge⟩),nb⟩
          rw [shield_fee one held,base,Row314FlexiblePrice.at_low grade one needed]
        have ratio := size edge
        rw [former ac.1 ac.2,six_eq live (Row314CarrySixShield.edge_six edge),base,
          Row314FlexiblePrice.at_grade grade one needed] at lt
        have highC := Nat.mul_le_mul_right c (factor_floor (idx c))
        exact False.elim (by omega)
      rw [same one six,base,Row314FlexiblePrice.at_not_one grade one]
    rw [eq]
  simp only [stock,original,Row314GradedCriterion.weight,Row314FlexiblePrice.weight,
    Row314TariffBottom.weight,ThreeRow314Price.at_protected ac]

/-- The only incoming request whose target changes at a low-six buyer
is the gate D(t) → B(t). This comparison remains strictly descending. -/
theorem order (L : ℕ) : Row314CarrySix.Order (original L) (stock L) := by
  intro b c edge live lt
  have six := Row314CarrySixShield.edge_six edge
  by_cases on : CheapSix b
  · by_cases marked : Buyer c
    · obtain ⟨t,rfl⟩ := marked
      have hb : b = lender t := Row314Ray40Requests.only_caller edge
      have lc : Live (buyer t) :=
        ThreeRow224Price.live_of_cheap
          (safe_at (f:=⟨27023769890578,21134460321792⟩) (by decide +kernel) t).1
          (Or.inr (by change (27023769890578+21134460321792*t)%288=82; omega))
      rw [active lc (by unfold buyer; omega),active live (by omega),hb]
      exact lender_fits t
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
  Row314RebookedFootprints.shield_foot (Row314TwoFamilyIndependentFootprints.previous_shield held.1)

theorem closed {b c : ℕ} (h : Shield b) (e : Row314ConditionalInterior.Transition b c) : Shield c := by
  refine ⟨.next h.1 e,?_⟩
  rintro ⟨t,rfl⟩
  exact Row314Ray40Requests.no_interior e

theorem direct_held {b : ℕ} (hit : Called Need b) : Shield b := by
  refine ⟨Row314CarrySixShield.direct (Row314DirectDemand.previous hit),?_⟩
  rintro ⟨t,rfl⟩
  exact Row314DirectDemand.outside40 t hit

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

abbrev Residual := Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Checked
noncomputable abbrev Discounted := Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep Checked
abbrev Callback := Row314CostlyTerminalLift.Callback Residual Discounted
abbrev Raw := Row314CostedPointed.Remaining Row314FootRank.high fee Shield Keep Checked
noncomputable abbrev weight := Row314CostedPointed.weight Row314FootRank.high fee Shield Keep Checked

theorem only_one {h : ℕ} (cb : Callback h) : Row314OwnTwoLift.OwnOne (parent h) :=
  Row314CostedPointed.only_height_one cb

/-- The ordinary sources lie on the smaller shield. All other surviving
sources must be actually selected terminals of a guarded companion-five source. -/
theorem sources {h : ℕ} (cb : Callback h) : Shield (parent h) ∨ Discounted (parent h) := by
  rcases cb with ⟨rem,own⟩ | discounted
  · rcases rem.1 with ⟨_,on⟩|⟨five,_⟩
    · exact Or.inl on
    have eq := own.1
    change (82+288*h)%576=82 at eq
    omega
  exact Or.inr discounted

theorem criterion {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n, 0 < n → n % 9 = 1 → Q P n) ↔ Raw P :=
  Row314CostedPointed.criterion inv tariff positive (purchases inv)

theorem raw_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Raw ReachesOne :=
  Row314CostedPointed.open_steps_iff tariff positive (purchases invariant)

theorem unmarked (t : ℕ) : ¬Discounted (buyer t) := by
  rintro ⟨_,h,_,_,_,term,_⟩
  exact Row314Ray40Requests.no_terminal h t term

/-- On this rank the entire direct root 40 is absent, for both ways
a caller could have survived the companion-five elimination. -/
theorem outside {h : ℕ} (cb : Callback h) : ¬Buyer (parent h) := by
  rintro ⟨t,eq⟩
  rcases sources cb with held|disc
  · exact held.2 ⟨t,eq⟩
  rw [eq] at disc
  exact unmarked t disc

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ h, Row314CommonRank.Guard h → Callback h → ¬Buyer (parent h) →
    ¬Row314CommonRank.Paid weight h → Row314CommonRank.Below weight P (parent h) → Q P (parent h)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining ReachesOne := by
  refine raw_iff.trans ⟨?_,?_⟩
  · exact fun r h guard cb _ => r h guard cb
  exact fun r h guard cb => r h guard cb (outside cb)

#print axioms own
#print axioms order
#print axioms direct_menu
#print axioms purchases
#print axioms outside
#print axioms open_steps_iff
end CollatzConjecture.Row314Ray40Bridge
