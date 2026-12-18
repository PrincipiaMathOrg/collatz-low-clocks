import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314H1TernaryDonor858
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below Paid parent)
open Row314CriticalOriginal (old L lp cap_shield)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open ThreeLowPairRank (Q)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private rate actual bounds from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private guard_one live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 50000
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 2048

private abbrev firstH : ℕ := 209860798025677280721023084278212673038817785364810640512729712162777928802019041348193902983046365483244774677774833739258398222497100658719870078522322887711965205081585334681179500371026772738271250261759659651439755936179191377007642759729000402320307821373275645687051669376765245133491609169627593651667935449675278951617303192346265441133173406454543119002209105

abbrev parameter (u : ℕ) : ℕ := firstH+3^773*u
abbrev buyer (u : ℕ) : ℕ := 82+576*parameter u
abbrev donor (u : ℕ) : ℕ := 86490111784679257688122402539374149240890704821558271038260268742151958690658569569706589437763157018723392714981157021923697314534989129991552854003471349000271535961976387086460353756855602209805963867827590711133799910333684894461241854217904251207398363224274+269007901566498888137882368083210154077205597898223849221563448813123587726512287666683676332772306614940264693054682673121731288878334050524730409006227006832752767462708083697831218400584679698330349607918846663057743077224042621171002746001702913568034040840192*u

private def source : Form := ⟨86490111784679257688122402539374149240890704821558271038260268742151958690658569569706589437763157018723392714981157021923697314534989129991552854003471349000271535961976387086460353756855602209805963867827590711133799910333684894461241854217904251207398363224274,269007901566498888137882368083210154077205597898223849221563448813123587726512287666683676332772306614940264693054682673121731288878334050524730409006227006832752767462708083697831218400584679698330349607918846663057743077224042621171002746001702913568034040840192⟩
private def target : Form := ⟨120879819662790113695309296544250499670359044370130928935332314205760086989962967816559688118234706518348990214398304233812837376158329979422645165228857983322091958126993152776359392213711421097244240150773563959229299419239214233156402229603904231736497305111006771915741761561016781196891166881705493943360730819012960676131566638791448894092707882117816836545272444562,375969298203452067464634629610468900556083609417006901147576054697214809529407369204861796588521572514434646691218372791359058734009130217940575411850052158515840239732347465666984260791613509631753409444340344602044059715310098593488387277361851526709010304572552424093868623750033500132556876951761768993171261645224648477903965187673351209790914524615901067080040915648⟩

private theorem target_value (u : ℕ) : value target u=buyer u := by
  unfold value target buyer parameter firstH
  norm_num [Nat.mul_add,Nat.mul_assoc] <;> ring

private theorem caller_parent (u : ℕ) : parent (2*parameter u)=buyer u := by
  unfold parent buyer
  omega

/-- This is the actual original price, including its discounted branch. -/
theorem height_one_floor (h : ℕ) : 82+576*h ≤ old (82+576*h) := by
  have address : 82+576*h=parent (2*h) := by unfold parent; omega
  rw [address]
  have exactPrice := actual (live_of_guard (guard_one h))
  change old (parent (2*h))=rate (parent (2*h))*parent (2*h) at exactPrice
  rw [exactPrice]
  exact Nat.le_mul_of_pos_left _ (bounds _).1

/-- Normalize the actual valuation condition, retaining its first natural buyer. -/
theorem parameter_of_dvd (h : ℕ)
    (depth : 3^775 ∣ 2^30*(82+576*h)-274625515) :
    ∃ u : ℕ, h=parameter u := by
  have normalized : 2^30*(82+576*h)-274625515=
      9*(9752467117+68719476736*h) := by norm_num <;> omega
  have power : (3:ℕ)^775=9*3^773 := by decide +kernel
  have cut : 3^773 ∣ 9752467117+68719476736*h := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<9)
    simpa only [power,normalized] using depth
  have seed : 3^773 ∣ 9752467117+68719476736*firstH := by decide +kernel
  have same := (Nat.modEq_zero_iff_dvd.mpr cut).trans
    (Nat.modEq_zero_iff_dvd.mpr seed).symm
  have residue : h ≡ firstH [MOD 3^773] :=
    (same.add_left_cancel' 9752467117).cancel_left_of_coprime (by decide +kernel)
  have range : firstH<3^773 := by decide +kernel
  have exactResidue : h%3^773=firstH := by
    change h%3^773=firstH%3^773 at residue
    simpa only [Nat.mod_eq_of_lt range] using residue
  refine ⟨h/3^773,?_⟩
  unfold parameter
  rw [← exactResidue,Nat.mod_add_div]

private theorem run (f z : Form) (j u : ℕ) (div : 2^j∣f.slope)
    (last : endpoint f j=z) : shortcutStep^[j] (value f u)=value z u := by
  rw [endpoint_value f j u div,last]

/-- Both whole-class ordinary words terminate at the actual buyer arms. -/
theorem meetings (u : ℕ) :
    shortcutStep^[858] (donor u)=buyer u ∧
    shortcutStep^[858] (9*donor u-1)=9*buyer u-1 := by
  have left := run source target 858 u (by decide +kernel) (by decide +kernel)
  have right := run (upper source) (upper target) 858 u
    (by decide +kernel) (by decide +kernel)
  rw [upper_value source u (by decide +kernel),
    upper_value target u (by decide +kernel)] at right
  change shortcutStep^[858] (donor u)=value target u at left
  change shortcutStep^[858] (9*donor u-1)=9*value target u-1 at right
  rw [target_value] at left right
  exact ⟨left,right⟩

theorem donor_ray (u : ℕ) : Row314RepriceLower.DirectImages (donor u) := by
  have address : donor u=169400530+143327232*(603445071657277646219543279391414949260240404430319780669874854920465907627788204056760054068184035108718158423523849410024867532047148792991082490196080455947628542508770329747666889686780542931338853092673907992123924575154600728361529051352252802924417+1876879207201175057492789423877314215327939898387375884169474847690657890654807926986852549645082845212138504796176365654795672666575560815440365226659976290009931730647725644334157087472286353079994941979475656538582584761171154279816153471809899416518656*u) := by
    unfold donor
    ring
  rw [address]
  exact .ray0 _

private theorem physical_budget (u : ℕ) : L*donor u<buyer u := by
  have fits : L*source.constant<target.constant ∧
      L*source.slope≤target.slope := by decide +kernel
  rw [← target_value]
  change L*value source u<value target u
  calc
    L*value source u=L*source.constant+(L*source.slope)*u := by unfold value; ring
    _ < target.constant+target.slope*u :=
      Nat.add_lt_add_of_lt_of_le fits.1 (Nat.mul_le_mul_right u fits.2)
    _ = value target u := rfl

/-- Even a discounted buyer funds the named donor at its original price. -/
theorem cheaper (u : ℕ) : old (donor u)<old (buyer u) := calc
  old (donor u) ≤ L*donor u :=
    cap_shield (by unfold donor; omega)
      (Row314CarrySixShield.direct (donor_ray u))
  _ < buyer u := physical_budget u
  _ ≤ old (buyer u) := height_one_floor (parameter u)

theorem paid (u : ℕ) : Paid old (2*parameter u) := by
  apply Or.inr; apply Or.inr; apply Or.inl
  refine ⟨donor u,by unfold donor; omega,by unfold donor; omega,?_,?_,?_⟩
  · rw [caller_parent]
    exact cheaper u
  · rw [caller_parent]
    exact ⟨0,858,(meetings u).1.symm⟩
  · rw [caller_parent]
    exact ⟨0,858,(meetings u).2.symm⟩

theorem pay {P : ℕ → Prop} (inv : Inv P) (u : ℕ)
    (below : Below old P (buyer u)) : Q P (buyer u) := by
  have low : Below old P (parent (2*parameter u)) := by
    simpa only [caller_parent] using below
  simpa only [caller_parent] using Row314CommonRank.pay inv (paid u) low

/-- A direct original-buyer consumer of the finite valuation test. -/
theorem pay_of_dvd {P : ℕ → Prop} (inv : Inv P) (h : ℕ)
    (depth : 3^775 ∣ 2^30*(82+576*h)-274625515)
    (below : Below old P (82+576*h)) : Q P (82+576*h) := by
  obtain ⟨u,rfl⟩ := parameter_of_dvd h depth
  exact pay inv u below

#print axioms height_one_floor
#print axioms parameter_of_dvd
#print axioms meetings
#print axioms donor_ray
#print axioms cheaper
#print axioms paid
#print axioms pay
#print axioms pay_of_dvd
end CollatzConjecture.Row314H1TernaryDonor858
