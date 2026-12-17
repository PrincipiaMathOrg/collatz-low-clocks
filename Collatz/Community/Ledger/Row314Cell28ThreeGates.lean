import Collatz.Community.Ledger.Row314Cell28Reversed

namespace CollatzConjecture.Row314Cell28ThreeGates
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314FootRank (Foot)
open Row314OwnOneFullGradeTable (grade)
open ThreeLowPairRank (Q)
open Row314TariffBottom (parent)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private factor_ge_low from Collatz.Community.Ledger.Row314FlexiblePrice
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 26000000
set_option exponentiation.threshold 2048

def owner : Form := ⟨19862290,107495424⟩
def caller : Form := ⟨158898322,859963392⟩
def gate : Fin 3 → Form := ![⟨5485332220210,29686813949952⟩,⟨24105463858,130459631616⟩,⟨28569438514,154618822656⟩]
def index (t : ℕ) := 551730+2985984*t

theorem parent_index (t : ℕ) : parent (index t)=value caller t := by
  change 82+288*(551730+2985984*t)=158898322+859963392*t
  omega

/-- The old gate zero and both intermediate labels cancel. Four fixed affine contacts remain. -/
theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (fund : ∀ i : Fin 3, Q P (value (gate i) t)) : Q P (value caller t) := by
  have cut {f g : Form} {i j : ℕ} (fp : 0<f.constant) (gp : 0<g.constant)
      (ai : 2^i∣f.slope) (bj : 2^j∣g.slope) :
      (endpoint f i=endpoint g j → (P (value f t) ↔ P (value g t))) ∧
      (endpoint (upper f) i=endpoint (upper g) j → (P (9*value f t-1) ↔ P (9*value g t-1))) := by
    have a := endpoints_labels inv (k:=t) fp ai
    have b := endpoints_labels inv (k:=t) gp bj
    constructor <;> intro eq
    · exact a.1.trans (eq ▸ b.1.symm)
    · exact a.2.trans (eq ▸ b.2.symm)
  have a := (cut (f:=caller) (g:=gate 0) (i:=8) (j:=31) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)
  have b := (cut (f:=gate 0) (g:=gate 1) (i:=31) (j:=20) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)
  have c := (cut (f:=gate 1) (g:=gate 2) (i:=17) (j:=22) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)).1 (by decide +kernel)
  have d := (cut (f:=gate 2) (g:=caller) (i:=34) (j:=17) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)).2 (by decide +kernel)
  exact a.trans ((fund 0).trans (b.trans ((fund 1).symm.trans (c.trans ((fund 2).trans d)))))

theorem registered (i : Fin 3) (t : ℕ) (foot : Foot (value owner t)) :
    Row314FootCallerCheap.Called (value (gate i) t) := by
  let gs := Row314JointCheap.book729_220
  let k := 46+256*t
  have idx : i.val+1<gs.length := by fin_cases i <;> decide +kernel
  have d : value ⟨546706,419904⟩ k=value owner t := by
    change 546706+419904*(46+256*t)=19862290+107495424*t
    omega
  refine ⟨_,gs,.of729_220,gs[i.val+1]'idx,List.getElem_mem idx,k,d ▸ foot,?_⟩
  fin_cases i <;> simp [gs,Row314JointCheap.book729_220,gate,value,k] <;> omega

theorem one_lower (U : ℕ → Prop) (L b : ℕ) (one : b%576=82) :
    2^30*b≤Row314MiddleRaise.weight U L b := by
  have phase : b=82+576*(b/576) := by omega
  have live : ThreeRow224Price.Live b := phase ▸ Original54HeightOneRank.live _
  change _ ≤ ThreeRow314Price.weight L _ _ b
  rw [ThreeRow314Price.at_open314 live (by omega),Row314MiddleRaise.non_five (by omega : b%2304≠2098),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : b%4608≠946)]
  apply Nat.mul_le_mul_right b
  by_cases held : Shield b
  · rw [Row314FlexiblePrice.at_low grade one held]; decide
  rw [Row314FlexiblePrice.at_grade grade one held]
  exact factor_ge_low _

theorem at_unit {U : ℕ → Prop} (L t : ℕ) (i : Fin 3) (source : Foot (value owner t)) :
    Row314MiddleRaise.weight U L (value (gate i) t)=value (gate i) t := by
  let g := value (gate i) t
  have phase : g%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised g := by
    fin_cases i <;> simp [g,gate,value,Row314OwnThreeFourFive.Raised] <;> omega
  have eq : g=2098+2304*(g/2304) := by omega
  have live : ThreeRow224Price.Live g := eq ▸ Original54CrossedRank.h2live _
  have low : Row314LocalizedFootprints.LowDonors g := Or.inl (registered i t source)
  change ThreeRow314Price.weight L _ _ g=g
  rw [ThreeRow314Price.at_open314 live (by omega),Row314MiddleRaise.at_floor (Or.inl low),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega : g%4608≠946),
    Row314FlexiblePrice.at_not_one grade (by omega : g%576≠82),
    Row314StratifiedPrice.of_A grade phase.1 phase.2 low,Nat.one_mul]

theorem pay {U P : ℕ → Prop} {L : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (foot : Foot (value owner t))
    (below : TriplingAgreementBelowWith (Row314MiddleRaise.weight U L) P (value caller t)) :
    Q P (value caller t) := by
  apply labels inv t
  intro i
  have row : 0<value (gate i) t ∧ value (gate i) t%9=1 := by
    fin_cases i <;> simp [gate,value] <;> omega
  apply below _ row.1 row.2
  rw [at_unit L t i foot]
  apply lt_of_lt_of_le _ (one_lower U L _ (by change (158898322+859963392*t)%576=82; omega))
  fin_cases i <;> simp [gate,caller,value] <;> omega

def Cut (h : ℕ) : Prop := ∃ t, h=index t ∧ Foot (value owner t)

theorem cut_pay {U P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Cut h) : Row314TariffBottom.Goal (Row314MiddleRaise.weight U L) P h := by
  obtain ⟨t,rfl,foot⟩ := hit
  intro below
  rw [parent_index] at below ⊢
  exact pay inv t foot below

theorem widest (t : ℕ) : Cut (index (9+64*t)) := by
  let gs := Row314FootRank.b729_452
  refine ⟨_,rfl,gs,.of729_452,gs[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (19862290+107495424*(9+64*t))%9437184=15291154%9437184
  omega

theorem contains_reversed {h : ℕ} (cut : Row314Cell28Reversed.Cut h) : Cut h := by
  obtain ⟨t,rfl⟩ := cut
  let u := 7885712158+208971104256*t
  have sh := (TwoHelperCatalogCarry.donor_shields (R:=Row314TwoFamilyIndependentFootprints.CheapSix)
    (fun _ hit => Or.inl hit) 4 t).1
  have same : value owner u=TwoHelperCatalog.D 4 t := by
    change 19862290+107495424*u=847677971986027282+22463437455746924544*t
    unfold u; omega
  refine ⟨u,?_,same ▸ Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset sh)⟩
  unfold index Row314Cell28Reversed.index u
  omega

private def Test (g : ThreeHeightSixGateCertificates.Gate) := decide (
  ThreeHeightSixGateCertificates.Avoids 158898322 859963392 g.form.slope (g.form.constant%g.form.slope) ∨
  (g.form.slope=1207959552 ∧ g.form.constant%g.form.slope=1496619154%1207959552))

private theorem book_test {gs} (reg : Row314FootRank.CompanionBook gs) : gs.all Test=true := by
  cases reg <;> decide +kernel

/-- Among all 787 companion books, only gate four of 729/174 can sponsor this caller.
Gate three of that same book sponsors the owner for the same parameter. -/
theorem owner_of_caller {t : ℕ} (foot : Foot (value caller t)) : Foot (value owner t) := by
  obtain ⟨gs,reg,g,mem,congr⟩ := foot
  have hit := of_decide_eq_true (List.all_eq_true.mp (book_test reg) g mem)
  rcases hit with impossible|⟨slope,res⟩
  · exact (avoids_at impossible t congr).elim
  let donors := Row314FootRank.b729_174
  refine ⟨donors,.of729_174,donors[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  rw [slope] at congr res
  change (158898322+859963392*t)%1207959552=_ at congr
  change (19862290+107495424*t)%150994944=187077394%150994944
  omega

def Whole (h : ℕ) : Prop := ∃ t, h=index t

theorem whole_pay {U P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Whole h) (shield : Shield (parent h)) :
    Row314TariffBottom.Goal (Row314MiddleRaise.weight U L) P h := by
  obtain ⟨t,rfl⟩ := hit
  rw [parent_index] at shield
  apply cut_pay inv
  exact ⟨t,rfl,owner_of_caller (Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield))⟩

theorem whole_explicit_pay {P : ℕ → Prop} {L h : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (hit : Whole h) (scope : Row314BuyerFootprints.Explicit L h) :
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h := by
  apply whole_pay inv hit
  rcases scope.1 with ⟨_,sh⟩|⟨odd,_⟩
  · exact sh
  obtain ⟨t,rfl⟩ := hit
  unfold index at odd; omega

def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, Row314BuyerFootprints.Explicit L h → ¬Row314CommonRank.Paid (Row314BuyerFootprints.weight L) h →
    ¬Row314TwoDonorCuts.Cut h → ¬Row314Cell28FloorCover.Covered h → ¬Whole h →
    Row314TariffBottom.Goal (Row314BuyerFootprints.weight L) P h

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne := by
  rw [Row314Cell28FloorCover.open_steps_iff_remaining big]
  constructor
  · intro old h scope unpaid nine covered _
    exact old h scope unpaid nine covered
  intro next h scope unpaid nine covered
  by_cases hit : Whole h
  · exact whole_explicit_pay invariant hit scope
  exact next h scope unpaid nine covered hit

#print axioms cut_pay
#print axioms widest
#print axioms contains_reversed
#print axioms owner_of_caller
#print axioms whole_explicit_pay
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314Cell28ThreeGates
