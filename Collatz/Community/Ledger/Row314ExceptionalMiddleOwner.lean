import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314PublicPairedContacts

/-! An actual stock payment at the exceptional selected Middle owner.
The second meeting uses 88 steps of the new Shield helper. -/
namespace CollatzConjecture.Row314ExceptionalMiddleOwner
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314GraphModularAvoid (Ray In disjoint)
open Row314CommonRank (Paid parent)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314TwoFamilyIndependentPointed (Keep fee)
open Row314LocalizedFootprints (LowDonors)
open Row314FootRank (Foot b81_37 b243_44)
open Row314JointOwnOne (tickets81_24)
open Row314OwnOneFullGradeTable (grade)
open ThreeRow224Price (Live)
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
set_option maxRecDepth 60000
set_option maxHeartbeats 36000000
set_option exponentiation.threshold 4096

def phase : Ray := (9282610,56623104)
def sole : Ray := (740957987890,626913312768)

private def clearGate (g : Gate) : Bool :=
  disjoint g.form.constant g.form.slope phase

private theorem incompatible {b : ℕ} {g : Gate} (inside : In phase b)
    (ok : clearGate g = true) (eq : b%g.form.slope = g.form.constant%g.form.slope) :
    False := by
  have a : Nat.ModEq g.form.slope b g.form.constant := eq
  have t : Nat.ModEq phase.2 b phase.1 := inside
  exact (of_decide_eq_true ok)
    ((a.of_dvd (Nat.gcd_dvd_right phase.2 g.form.slope)).symm.trans
      (t.of_dvd (Nat.gcd_dvd_left phase.2 g.form.slope)))

private def allowed (g : Gate) : Bool :=
  clearGate g || decide (g.form = ⟨sole.1,sole.2⟩)

private theorem footCheck {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all allowed = true := by
  cases book <;> decide +kernel

private theorem cheapCheck {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem interiorCheck {rs : List Row314FootInterior.Receipt}
    (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => clearGate r.gate) = true := by
  cases path <;> decide +kernel

theorem not_floor {b : ℕ} (inside : In phase b) :
    ¬ Row314StratifiedPrice.Floor LowDonors b := by
  rintro (low | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · rcases Row314LocalizedFootprints.lowDonors_subset low with
      ⟨gs,book,g,mem,eq⟩ | ⟨rs,path,r,mem,eq⟩
    · exact incompatible inside (List.all_eq_true.mp (cheapCheck book) g mem) eq
    · exact incompatible (g := r.gate) inside (List.all_eq_true.mp (interiorCheck path) r mem) eq
  · change b % 56623104 = 9282610 % 56623104 at inside
    change b = 82+288*(127+288*t) at eq
    omega
  · change b % 56623104 = 9282610 % 56623104 at inside
    change b = 82+288*(1007+1728*t) at eq
    omega

theorem unique_gate {b : ℕ} (inside : In phase b) (kept : Keep b) : In sole b := by
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp kept with
    floorHit | ⟨gs,book,g,mem,eq⟩ | ⟨t,eq,_⟩
  · exact (not_floor inside floorHit).elim
  · have check := List.all_eq_true.mp (footCheck book) g mem
    rcases Bool.or_eq_true_iff.mp check with miss|same
    · exact (incompatible inside miss eq).elim
    · have form : g.form = ⟨sole.1,sole.2⟩ := of_decide_eq_true same
      rw [form] at eq
      exact eq
  · change b % 56623104 = 9282610 % 56623104 at inside
    change b = 82+288*(1007+1728*t) at eq
    omega

def B : TriplingLowerAffineForm := ⟨711989713171742399948235826,1411683280887784006131646464⟩
def D : TriplingLowerAffineForm := ⟨1820637891733023523897243739794,3609833154556168881605846237184⟩
def owner (t : ℕ) := 2472186504068549999820263 + 4901678058638138910179328*t
def posD (t : ℕ) := 6321659346295220569087651874 + 12534142897764475283353632768*t
def arg (t : ℕ) := 2743775757940633927555403 + 5440166188265831286177792*t
def ticketArg (t : ℕ) := 217036949602725925910143 + 430325645751496420098048*t

theorem B_eq (t : ℕ) : B.value t = parent (owner t) := by
  simp only [B,TriplingLowerAffineForm.value,owner,parent]
  omega

theorem D_eq (t : ℕ) : D.value t = parent (posD t) := by
  simp only [D,TriplingLowerAffineForm.value,posD,parent]
  omega

theorem contacts (t : ℕ) :
    shortcutStep^[40] (B.value t) = shortcutStep^[64] (D.value t) ∧
    shortcutStep^[64] (9*B.value t-1) = shortcutStep^[88] (9*D.value t-1) := by
  have lo := join_eq (show B.Joins D 40 64 by decide +kernel) t
  have hi := join_eq (show B.upper.Joins D.upper 64 88 by decide +kernel) t
  rw [upper_value (show 0 < B.seed by decide),upper_value (show 0 < D.seed by decide)] at hi
  exact ⟨lo,hi⟩

private theorem in37 :
    (⟨⟨968338,663552⟩,13,false⟩ : Gate) ∈ b81_37 :=
  List.mem_of_getElem? (show b81_37[0]? = some ⟨⟨968338,663552⟩,13,false⟩ from rfl)

theorem shield (t : ℕ) : Shield (D.value t) := by
  have row : D.value t % 576 = 82 := by rw [D_eq]; unfold parent posD; omega
  have eq : D.value t = 968338 + 663552*arg t := by
    simp only [D,TriplingLowerAffineForm.value,arg]
    omega
  have legacy : Row314RebookCompSix.LegacyH1 (D.value t) := by
    refine ⟨row,b81_37,.of81_37,by decide +kernel,_,in37,?_⟩
    change D.value t % 663552 = 968338 % 663552
    rw [eq, Nat.add_mul_mod_self_left]
  have small : CheapSix (544690+373248*arg t) := by
    left
    refine ⟨by unfold arg; omega,tickets81_24,.btickets81_24,
      ⟨⟨⟨6124978,4718592⟩,19,false⟩,0,729⟩,
      List.mem_of_getElem? (show tickets81_24[0]? =
        some ⟨⟨⟨6124978,4718592⟩,19,false⟩,0,729⟩ from rfl),ticketArg t,?_⟩
    change 544690+373248*arg t = 6124978+4718592*ticketArg t
    unfold arg ticketArg
    omega
  have edge : Row314CarrySix.Edge (544690+373248*arg t) (D.value t) :=
    ⟨⟨544690,373248⟩, b81_37, .b81_37, _, in37, arg t, rfl, eq⟩
  exact .seed (.seed (.inl legacy)) (.inr ⟨_,small,edge⟩)

theorem foot (t : ℕ) : Foot (B.value t) := by
  refine ⟨b243_44,.of243_44,⟨⟨740957987890,626913312768⟩,17,true⟩,
    List.mem_of_getElem? (show b243_44[5]? = some ⟨⟨740957987890,626913312768⟩,17,true⟩ from rfl), ?_⟩
  change B.value t % 626913312768 = 740957987890 % 626913312768
  rw [B_eq]
  unfold parent owner
  omega

theorem buyer_fee (t : ℕ) : fee (B.value t) = 2^65 := by
  classical
  have inside : In phase (B.value t) := by
    change B.value t % 56623104 = 9282610 % 56623104
    rw [B_eq]
    unfold parent owner
    omega
  have addr : B.value t % 56623104 = 9282610 := inside
  have five : B.value t % 2304 = 2098 := by omega
  have good : ¬ Row314OwnThreeFourFive.Raised (B.value t) := by
    unfold Row314OwnThreeFourFive.Raised
    omega
  have kept : Keep (B.value t) := Or.inl (Or.inl (foot t))
  have middle : Row314StratifiedPrice.Middle (B.value t) := Or.inl (foot t)
  unfold fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
      Row314FlexiblePrice.at_not_one _ (by omega),
      Row314StratifiedPrice.price, if_pos ⟨five,good⟩, if_neg (not_not_intro kept),
      if_neg (not_floor inside), if_pos middle] <;> rfl

theorem donor_fee (t : ℕ) : fee (D.value t) = 2^30 := by
  have row : D.value t % 576 = 82 := by rw [D_eq]; unfold parent posD; omega
  unfold fee
  rw [Row314TwoFamilyPrice.off_six _ (by omega),
      Row314FlexiblePrice.at_low _ row (shield t)] <;> rfl

noncomputable abbrev stock := Row314CostedPointed.oldWeight Row314FootRank.high fee

theorem cheaper (t : ℕ) : stock (D.value t) < stock (B.value t) := by
  have ld : Live (D.value t) := by
    rw [D_eq]
    exact Row314OwnOneTwinVariableClock.own1_live (by unfold posD; omega)
  have lb : Live (B.value t) := by
    rw [B_eq]
    exact Row314CompFiveTwinAutomaton.comp5_live (by unfold owner; omega)
  have rd : D.value t % 288 = 82 := by rw [D_eq]; unfold parent; omega
  have rb : B.value t % 288 = 82 := by rw [B_eq]; unfold parent; omega
  unfold stock Row314CostedPointed.oldWeight Row314TariffBottom.weight
  rw [ThreeRow314Price.at_open314 ld rd, ThreeRow314Price.at_open314 lb rb,
      donor_fee, buyer_fee, D_eq, B_eq]
  unfold parent posD owner
  omega

theorem paid (t : ℕ) : Paid stock (owner t) := by
  obtain ⟨lo,hi⟩ := contacts t
  have order := cheaper t
  rw [B_eq,D_eq] at lo hi order
  exact Row314CompFiveTwinAutomaton.comp5_paid order ⟨40,64,lo⟩ ⟨64,88,hi⟩

theorem no_residual (t : ℕ) : ¬ Row314BatchPointed.Residual (owner t) :=
  fun res => res.2.2.2.1 (paid t)

#print axioms unique_gate
#print axioms shield
#print axioms paid
#print axioms no_residual
end CollatzConjecture.Row314ExceptionalMiddleOwner
