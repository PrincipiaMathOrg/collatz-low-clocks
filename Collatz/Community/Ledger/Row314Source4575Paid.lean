import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.Row314GraphModularAvoid

/-! A stock-paid witness at the sole selected companion-five source of the signed height-one tube. -/
namespace CollatzConjecture.Row314Source4575Paid
open ThreeHeightSixGateCertificates (Gate)
open ThreeRow224Price (Live)
open Row314CommonRank (Paid parent)
open Row314GraphModularAvoid (Ray In disjoint)
open Row314TwoFamilyIndependentPointed (Keep fee)
open Row314LocalizedFootprints (LowDonors)
open Row314FootRank (Foot b81_68)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private affineMeet donorLive from Collatz.Community.Ledger.Row314SmallerTransfers
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
open private positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option exponentiation.threshold 4096
set_option maxRecDepth 60000
set_option maxHeartbeats 36000000

noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high fee
abbrev source (z : ℕ) := 104845689586796338 + 519400496868360192*z
abbrev owner (z : ℕ) := 364047533287487 + 1803473947459584*z
abbrev W (z : ℕ) := 734580590445219282944 + 3639076867831001776128*z

private theorem address (z : ℕ) : parent (owner z) = source z := by
  unfold parent owner source
  omega

private theorem live (z : ℕ) : Live (source z) := by
  rw [← address]
  exact donorLive _ (by unfold owner; omega) (by unfold owner; omega)
    (by unfold owner; norm_num <;> omega)

private theorem physical (z : ℕ) : source z ≤ stock (source z) := by
  unfold stock Row314CostedPointed.oldWeight Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 (live z) (by unfold source; omega)]
  exact Nat.le_mul_of_pos_left _ (positive _)

private theorem natural_index {z p i a b : ℕ} (base : i < p)
    (comb : z+p*b=i+p*a) : ∃ t, z=i+p*t := by
  have le : b ≤ a := by
    by_contra! bad
    have excess := Nat.mul_le_mul_left p (show a+1 ≤ b by omega)
    rw [Nat.mul_add,Nat.mul_one] at excess
    omega
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le le
  refine ⟨t,?_⟩
  rw [et,Nat.mul_add] at comb
  omega

private def phase : Ray := (104845689586796338,519400496868360192)
private def clearGate (g : Gate) : Bool := disjoint g.form.constant g.form.slope phase

private theorem incompatible {b : ℕ} {g : Gate} (inside : In phase b)
    (ok : clearGate g = true) (eq : b%g.form.slope = g.form.constant%g.form.slope) : False := by
  have a : Nat.ModEq g.form.slope b g.form.constant := eq
  have v : Nat.ModEq phase.2 b phase.1 := inside
  exact (of_decide_eq_true ok)
    ((a.of_dvd (Nat.gcd_dvd_right phase.2 g.form.slope)).symm.trans
      (v.of_dvd (Nat.gcd_dvd_left phase.2 g.form.slope)))

private theorem cheapCheck {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem interiorCheck {rs : List Row314FootInterior.Receipt}
    (path : Row314JointInterior.PathData rs) : rs.all (fun r => clearGate r.gate) = true := by
  cases path <;> decide +kernel

private theorem notFloor (z : ℕ) : ¬ Row314StratifiedPrice.Floor LowDonors (source z) := by
  have inside : In phase (source z) := by
    change (104845689586796338+519400496868360192*z)%519400496868360192 =
      104845689586796338%519400496868360192
    omega
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · rcases Row314LocalizedFootprints.lowDonors_subset low with
      ⟨gs,book,g,mem,eq⟩ | ⟨rs,path,r,mem,eq⟩
    · exact incompatible inside (List.all_eq_true.mp (cheapCheck book) g mem) eq
    · exact incompatible (g := r.gate) inside
        (List.all_eq_true.mp (interiorCheck path) r mem) eq
  · change source z = 82+288*(127+288*t) at eq
    unfold source at eq
    omega
  · change source z = 82+288*(1007+1728*t) at eq
    unfold source at eq
    omega

/-- The actual source tariff, including the first and slope of its genuine Foot receipt. -/
theorem source_stock (z : ℕ) : stock (source z) = 2^65 * source z := by
  classical
  have five : source z % 2304 = 2098 := by unfold source; omega
  have good : ¬ Row314OwnThreeFourFive.Raised (source z) := by
    unfold Row314OwnThreeFourFive.Raised source
    omega
  have ft : Foot (source z) := by
    refine ⟨b81_68,.of81_68,b81_68[17]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (104845689586796338+519400496868360192*z)%30958682112 =
      57027151666%30958682112
    omega
  have kept : Keep (source z) := Or.inl (Or.inl ft)
  have middle : Row314StratifiedPrice.Middle (source z) := Or.inl ft
  have price : fee (source z) = 2^65 := by
    unfold fee
    rw [Row314TwoFamilyPrice.off_six _ (by unfold source; omega),
        Row314FlexiblePrice.at_not_one _ (by unfold source; omega),
        Row314StratifiedPrice.price, if_pos ⟨five,good⟩, if_neg (not_not_intro kept),
        if_neg (notFloor z), if_pos middle] <;> rfl
  unfold stock Row314CostedPointed.oldWeight Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 (live z) (by unfold source; omega),price]

private abbrev z141 (t : ℕ) := 469929018760054542065130984816029 + 649037107316853453566312041152512*t
private def buyer141 : TriplingLowerAffineForm := ⟨244081365836833287092534461896563254676069613913906,337110196026376900066442912840092953233059221602304⟩
private def donor141 : TriplingLowerAffineForm := ⟨138518733557071063911426400601540630194386432145631864626,191313569811657415315496258471327916133309474510435516416⟩

private theorem sourceAddress141 (t : ℕ) : source (z141 t) = buyer141.value t := by
  dsimp [source, z141, buyer141, TriplingLowerAffineForm.value]
  omega

private theorem donorFee141 (t : ℕ) : stock (donor141.value t) = donor141.value t := by
  have ticket : Row314PositiveFloor.Ticket (donor141.value t) := by
    refine ⟨by dsimp [donor141, TriplingLowerAffineForm.value]; omega,
      by dsimp [Row314OwnThreeFourFive.Raised, donor141, TriplingLowerAffineForm.value]; omega,?_⟩
    apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,
      Row314JointInterior.b13824_12978[3]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (138518733557071063911426400601540630194386432145631864626+191313569811657415315496258471327916133309474510435516416*t)%1391569403904 = 4089575761714%1391569403904
    omega
  exact stock_floor ticket.1 ticket.2.1 ticket.2.2

private theorem order141 (t : ℕ) : stock (donor141.value t) < stock (buyer141.value t) := by
  rw [donorFee141,← sourceAddress141,source_stock,sourceAddress141]
  change 138518733557071063911426400601540630194386432145631864626+191313569811657415315496258471327916133309474510435516416*t < 36893488147419103232*(244081365836833287092534461896563254676069613913906+337110196026376900066442912840092953233059221602304*t)
  omega

private theorem trajectory141 (t : ℕ) : Paid stock (owner (z141 t)) := by
  have left := affineMeet (show buyer141.Joins donor141 111 100 by decide +kernel) t
  have right := affineMeet
    (show buyer141.upper.Joins donor141.upper 152 141 by decide +kernel) t
  rw [upper_value (show 0 < buyer141.seed by decide),
      upper_value (show 0 < donor141.seed by decide)] at right
  have eq : parent (owner (z141 t))=buyer141.value t := (address _).trans (sourceAddress141 t)
  refine Or.inr (Or.inr (Or.inl ⟨donor141.value t,?_,?_,?_,?_,?_⟩))
  · dsimp [donor141, TriplingLowerAffineForm.value]
    omega
  · dsimp [donor141, TriplingLowerAffineForm.value]
    omega
  · rw [eq]
    exact order141 t
  · rw [eq]
    exact left
  · rw [eq]
    exact right

private theorem class141 (z : ℕ) (deep : 2^141 ∣ W z) : ∃ t, z=z141 t := by
  obtain ⟨k,eq⟩ := deep
  change 734580590445219282944+3639076867831001776128*z = 2787593149816327892691964784081045188247552*k at eq
  have small : 171032871689+847288609443*z = 649037107316853453566312041152512*k := by
    apply Nat.eq_of_mul_eq_mul_left (n := 4294967296) (by decide)
    simpa only [Nat.mul_add, ← Nat.mul_assoc] using eq
  have comb : z+649037107316853453566312041152512*(829978215961*z+167538612149) = 469929018760054542065130984816029+649037107316853453566312041152512*(635777059221246879413714451749131*k) := by
    calc
      _ = 469929018760054542065130984816029+635777059221246879413714451749131*(171032871689+847288609443*z) := by ring
      _ = _ := by rw [small]; ring
  change ∃ t, z=469929018760054542065130984816029+649037107316853453566312041152512*t
  exact natural_index (by decide) comb

theorem paid141 (z : ℕ) (deep : 2^141 ∣ W z) : Paid stock (owner z) := by
  obtain ⟨t,rfl⟩ := class141 z deep
  exact trajectory141 t

private abbrev z191 (t : ℕ) := 372765823495041994839637985550932722063449898397 + 730750818665451459101842416358141509827966271488*t
private def buyer191 : TriplingLowerAffineForm := ⟨193614753938868267721730187842606339445887185008756240555986208562,379552338301796467121909278362613242065334258319520536526843805696⟩
private def donor191 : TriplingLowerAffineForm := ⟨179242644680873676862273213597573512725812929098621179402010829106,351377999496381410332471228371589943692884128252046048582420135936⟩

private theorem sourceAddress191 (t : ℕ) : source (z191 t) = buyer191.value t := by
  dsimp [source, z191, buyer191, TriplingLowerAffineForm.value]
  omega

private theorem donorFee191 (t : ℕ) : stock (donor191.value t) = donor191.value t := by
  have ticket : Row314PositiveFloor.Ticket (donor191.value t) := by
    refine ⟨by dsimp [donor191, TriplingLowerAffineForm.value]; omega,
      by dsimp [Row314OwnThreeFourFive.Raised, donor191, TriplingLowerAffineForm.value]; omega,?_⟩
    apply Or.inl; apply Or.inr; apply Or.inl
    refine ⟨Row314JointInterior.b4608_1202,.b4608_1202Path,
      Row314JointInterior.b4608_1202[2]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (179242644680873676862273213597573512725812929098621179402010829106+351377999496381410332471228371589943692884128252046048582420135936*t)%3057647616 = 6913073458%3057647616
    omega
  exact stock_floor ticket.1 ticket.2.1 ticket.2.2

private theorem order191 (t : ℕ) : stock (donor191.value t) < stock (buyer191.value t) := by
  rw [donorFee191,← sourceAddress191]
  apply lt_of_lt_of_le _ (physical (z191 t))
  rw [sourceAddress191]
  change 179242644680873676862273213597573512725812929098621179402010829106+351377999496381410332471228371589943692884128252046048582420135936*t < 193614753938868267721730187842606339445887185008756240555986208562+379552338301796467121909278362613242065334258319520536526843805696*t
  omega

private theorem trajectory191 (t : ℕ) : Paid stock (owner (z191 t)) := by
  have left := affineMeet (show buyer191.Joins donor191 159 105 by decide +kernel) t
  have right := affineMeet
    (show buyer191.upper.Joins donor191.upper 202 148 by decide +kernel) t
  rw [upper_value (show 0 < buyer191.seed by decide),
      upper_value (show 0 < donor191.seed by decide)] at right
  have eq : parent (owner (z191 t))=buyer191.value t := (address _).trans (sourceAddress191 t)
  refine Or.inr (Or.inr (Or.inl ⟨donor191.value t,?_,?_,?_,?_,?_⟩))
  · dsimp [donor191, TriplingLowerAffineForm.value]
    omega
  · dsimp [donor191, TriplingLowerAffineForm.value]
    omega
  · rw [eq]
    exact order191 t
  · rw [eq]
    exact left
  · rw [eq]
    exact right

private theorem class191 (z : ℕ) (deep : 2^191 ∣ W z) : ∃ t, z=z191 t := by
  obtain ⟨k,eq⟩ := deep
  change 734580590445219282944+3639076867831001776128*z = 3138550867693340381917894711603833208051177722232017256448*k at eq
  have small : 171032871689+847288609443*z = 730750818665451459101842416358141509827966271488*k := by
    apply Nat.eq_of_mul_eq_mul_left (n := 4294967296) (by decide)
    simpa only [Nat.mul_add, ← Nat.mul_assoc] using eq
  have comb : z+730750818665451459101842416358141509827966271488*(439629067423*z+88743104819) = 372765823495041994839637985550932722063449898397+730750818665451459101842416358141509827966271488*(379161595409242212092483479531429001551360350475*k) := by
    calc
      _ = 372765823495041994839637985550932722063449898397+379161595409242212092483479531429001551360350475*(171032871689+847288609443*z) := by ring
      _ = _ := by rw [small]; ring
  change ∃ t, z=372765823495041994839637985550932722063449898397+730750818665451459101842416358141509827966271488*t
  exact natural_index (by decide) comb

theorem paid191 (z : ℕ) (deep : 2^191 ∣ W z) : Paid stock (owner z) := by
  obtain ⟨t,rfl⟩ := class191 z deep
  exact trajectory191 t

/-- The original source must fail the very same stock predicate to mark a child. -/
theorem no_residual141 (z : ℕ) (deep : 2^141 ∣ W z) :
    ¬ Row314BatchPointed.Residual (owner z) :=
  fun residual => residual.2.2.2.1 (paid141 z deep)

#print axioms source_stock
#print axioms paid141
#print axioms paid191
#print axioms no_residual141
end CollatzConjecture.Row314Source4575Paid
