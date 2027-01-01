import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314Ray40Price
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314FootRank (low high factor idx)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix Donors)
open Row314TariffBottom (parent)
open ThreeHeightSixGateCertificates (value Form Safe safe_at)
open private replay Legal from Collatz.Community.Ledger.Row314FootCore
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 2048

abbrev buyer (t : ℕ) := 27023769890578 + 21134460321792*t
abbrev lender (t : ℕ) := 7422300082 + 5804752896*t
abbrev left (t : ℕ) := 77740676369774002 + 60798594969501696*t
abbrev right (t : ℕ) := 27672340367951794 + 21641687369515008*t

def Buyer (b : ℕ) : Prop := ∃ t, b=buyer t
def Lender (b : ℕ) : Prop := ∃ t, b=lender t

theorem buyer_one {b} (hit : Buyer b) : b%576=82 := by
  obtain ⟨t,rfl⟩ := hit
  unfold buyer
  omega

theorem lender_six {b} (hit : Lender b) : b%4608=946 := by
  obtain ⟨t,rfl⟩ := hit
  unfold lender
  omega

theorem lender_cheap {b} (hit : Lender b) : CheapSix b := by
  obtain ⟨t,rfl⟩ := hit
  exact .inr (.inr (.ray11 t (lender_six ⟨t,rfl⟩)))

def Shield (b : ℕ) : Prop := Row314TwoFamilyIndependentFootprints.Shield b ∧ ¬Buyer b
def R (b : ℕ) : Prop := CheapSix b ∧ ¬Lender b
def higher (q : ℕ) : ℕ := grade q + 1

noncomputable abbrev reference := Row314TwoFamilyPrice.price R Shield LowDonors Donors higher
noncomputable abbrev refWeight (L : ℕ) := Row314TwoFamilyPrice.weight R Shield LowDonors Donors higher L

/-- Raise the ordinary grades by one step. Put the direct buyer and its
sole incoming companion-six source strictly between the two price bands. -/
noncomputable def fee (b : ℕ) : ℕ := by
  classical
  exact if Lender b then 2^118 else if Buyer b then 2^106 else reference b

noncomputable abbrev stock (L : ℕ) := Row314TariffBottom.weight high fee L

theorem at_buyer {b} (hit : Buyer b) : fee b = 2^106 := by
  have one := buyer_one hit
  have no : ¬Lender b := fun h => by have := lender_six h; omega
  simp [fee,no,hit]

theorem at_lender {b} (hit : Lender b) : fee b = 2^118 := by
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
    exact (by decide : 2^106 ≤ factor 1).trans (Row314FootRank.factor_mono (Nat.succ_pos _))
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

theorem shifted (q : ℕ) : factor (higher q) = 2^32*factor (grade q) := by
  have ge := Row314TwoFamilyPrice.grade_bound q
  unfold higher factor
  rw [Nat.min_eq_right (by omega),Nat.min_eq_right (by omega),←pow_add]
  congr 1
  omega

theorem outside_fee {b} (one : b%576=82) (outside : ¬Shield b) (nb : ¬Buyer b) :
    fee b = 2^32*factor (grade (idx b)) := by
  rw [ordinary (fun h => by have := lender_six h; omega) nb,reference,
    Row314TwoFamilyPrice.off_six higher (by omega),Row314FlexiblePrice.at_grade higher one outside,shifted]

theorem left_available (t : ℕ) : R (left t) := by
  constructor
  · left
    refine ⟨by unfold left; omega,_,.breplace729_320,Row314IndependentOwnOne.replace729_320[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),64357018+50331648*t,?_⟩
    change left t = 1738438066+1207959552*(64357018+50331648*t)
    unfold left
    omega
  rintro ⟨u,eq⟩
  unfold left lender at eq
  omega

theorem right_available (t : ℕ) : R (right t) := by
  constructor
  · left
    refine ⟨by unfold right; omega,_,.breplace729_320,Row314IndependentOwnOne.replace729_320[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),64357018+50331648*t,?_⟩
    change right t = 618809266+429981696*(64357018+50331648*t)
    unfold right
    omega
  rintro ⟨u,eq⟩
  unfold right lender at eq
  omega

theorem lender_fits (t : ℕ) : fee (buyer t)*buyer t < fee (lender t)*lender t := by
  rw [at_buyer ⟨t,rfl⟩,at_lender ⟨t,rfl⟩]
  unfold buyer lender
  omega

/-- The first and last entries of the original seven-gate path
meet directly. No intermediate gate is needed. -/
theorem bridge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (l : Q P (left t)) (r : Q P (right t)) : Q P (buyer t) := by
  apply replay inv (f:=⟨27023769890578,21134460321792⟩) (clock:=30)
    (gs:=[⟨⟨77740676369774002,60798594969501696⟩,51,false⟩,
          ⟨⟨27672340367951794,21641687369515008⟩,40,true⟩]) (by decide +kernel) t
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl
  · exact l
  exact r

theorem pay {P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (live : Live (buyer t)) (below : TriplingAgreementBelowWith (stock L) P (buyer t)) :
    Q P (buyer t) := by
  have amount : stock L (buyer t) = 2^106*buyer t := by
    rw [stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 live (by unfold buyer; omega),
      at_buyer ⟨t,rfl⟩]
  have buy {c : ℕ} (six : c%4608=946) (avail : R c) (lc : Live c)
      (fit : 2^94*c < 2^106*buyer t) : Q P c := by
    apply below c (by omega) (by omega)
    rw [amount,stock,Row314TariffBottom.weight,ThreeRow314Price.at_open314 lc (by omega),
      low_six six avail]
    exact fit
  have ll : Live (left t) := ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨77740676369774002,60798594969501696⟩) (by decide +kernel) t).1
      (Or.inr (by change (77740676369774002+60798594969501696*t)%288=82; omega))
  have lr : Live (right t) := ThreeRow224Price.live_of_cheap
      (safe_at (f:=⟨27672340367951794,21641687369515008⟩) (by decide +kernel) t).1
      (Or.inr (by change (27672340367951794+21641687369515008*t)%288=82; omega))
  exact bridge inv t
    (buy (c:=left t) (by unfold left; omega) (left_available t) ll (by unfold left buyer; omega))
    (buy (c:=right t) (by unfold right; omega) (right_available t) lr (by unfold right buyer; omega))

#print axioms tariff
#print axioms left_available
#print axioms right_available
#print axioms lender_fits
#print axioms bridge
#print axioms pay
end CollatzConjecture.Row314Ray40Price
