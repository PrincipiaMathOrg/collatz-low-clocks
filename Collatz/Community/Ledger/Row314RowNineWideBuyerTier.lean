import Collatz.Community.Ledger.Row314MiddleRaise
import Collatz.Community.Ledger.Row314RawOneDonor
import Collatz.Community.Ledger.TwoHelperLedgerCuts

namespace CollatzConjecture.Row314RowNineWideBuyerTier
open ThreeHeightSixGateCertificates (Form Gate value Safe safe_at)
open ThreeRow224Price (Live)
open TwoHelperBook (B E)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open RebookedCrossedCuts (separated excludes)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option exponentiation.threshold 4096
set_option maxRecDepth 36000
set_option maxHeartbeats 21000000

def parameter (u : ℕ) : ℕ := 72724+131072*u
def caller : Form := ⟨719649774093233458,1297036692682702848⟩
def donor : Form := ⟨45591759156451474,82170781731127296⟩

theorem caller_chart (u : ℕ) : value caller u=B 9 (parameter u) := by
  change 719649774093233458+1297036692682702848*u =
    1821527797042+9895604649984*(72724+131072*u)
  omega

theorem donor_chart (u : ℕ) : value donor u=E 9 (parameter u) := by
  change 45591759156451474+82170781731127296*u =
    115398711442+626913312768*(72724+131072*u)
  omega

private def imageSource : Form := ⟨114092137445365972018,166020696663385964544⟩
private def cut : Bool → Form
  | false => caller
  | true => imageSource

private def Clean (image : Bool) (a m : ℕ) : Prop :=
  separated (cut image).constant (cut image).slope a m
private instance (image : Bool) (a m : ℕ) : Decidable (Clean image a m) := by
  delta Clean RebookedCrossedCuts.separated
  infer_instance

private theorem misses {image : Bool} {a m : ℕ} (clean : Clean image a m) (t u : ℕ) : value (cut image) t ≠ a+m*u :=
  TwoHelperLedgerCuts.different clean t u

private theorem called_tests (image : Bool) {f : Form} {gs : List Gate} (p : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (Clean image g.form.constant g.form.slope))=true := by
  cases image <;> cases p <;> decide +kernel

private theorem interior_tests (image : Bool) {rs : List Row314FootInterior.Receipt} (p : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (Clean image r.gate.form.constant r.gate.form.slope))=true := by
  cases image <;> cases p <;> decide +kernel

private theorem virtual_tests (image : Bool) {gs : List Gate} {a d : ℕ} (p : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (Clean image (g.form.constant+g.form.slope*a) (g.form.slope*d)))=true := by
  cases image <;> cases p <;> decide +kernel

private theorem direct_form (image : Bool) {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m u, Clean image a m ∧ n=a+m*u := by
  cases p with
  | gate0 t => exact ⟨31129325362,19327352832,t,by cases image <;> decide +kernel,rfl⟩
  | gate1 t => exact ⟨102956847922,57982058496,t,by cases image <;> decide +kernel,rfl⟩
  | gate2 t => exact ⟨64302142258,57982058496,t,by cases image <;> decide +kernel,rfl⟩
  | gate3 t => exact ⟨132185465650,77309411328,t,by cases image <;> decide +kernel,rfl⟩
  | gate4 t => exact ⟨810292663090,463856467968,t,by cases image <;> decide +kernel,rfl⟩
  | gate5 t => exact ⟨14296163122,9663676416,t,by cases image <;> decide +kernel,rfl⟩
  | gate6 t => exact ⟨655673840434,463856467968,t,by cases image <;> decide +kernel,rfl⟩
  | gate7 t => exact ⟨83629495090,57982058496,t,by cases image <;> decide +kernel,rfl⟩
  | gate8 t => exact ⟨501055017778,463856467968,t,by cases image <;> decide +kernel,rfl⟩
  | gate9 t => exact ⟨678889313074,463856467968,t,by cases image <;> decide +kernel,rfl⟩
  | gate10 t => exact ⟨833508135730,463856467968,t,by cases image <;> decide +kernel,rfl⟩
  | gate11 t => exact ⟨524270490418,463856467968,t,by cases image <;> decide +kernel,rfl⟩
  | gate12 t => exact ⟨136054711090,77309411328,t,by cases image <;> decide +kernel,rfl⟩

private theorem no_low (image : Bool) (t : ℕ) : ¬LowDonors (value (cut image) t) := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests image reg) g mem)
    exact misses clean t u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests image reg) r mem)
    exact excludes clean t eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form image direct
    exact misses clean t u eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests image reg) g mem)
  apply misses clean t u
  rw [eq]
  delta ThreeHeightSixGateCertificates.value
  ring

private theorem mod27 : ∀ r : Fin 27, (9+25*(r : ℕ))%27=0 → (r : ℕ)=18 := by decide +kernel
private theorem image_parameter (t u : ℕ) (eq : 719649774093233458+1297036692682702848*t = 82+288*(1007+1728*u)) :
    u=48358551638016+70368744177664*(t/27) := by
  have gap : 18432*(39043499028480+70368744177664*t)+290098=18432*(27*u)+290098 := by
    convert eq using 1 <;> ring
  have scaled := Nat.eq_of_mul_eq_mul_left (by decide : 0<18432) (Nat.add_right_cancel gap)
  have congruence : (9+25*(t%27))%27=0 := by
    calc
      (9+25*(t%27))%27 = (39043499028480+70368744177664*t)%27 := by
        conv_rhs => rw [Nat.add_mod, Nat.mul_mod]
        simp only [Nat.add_mod_mod,show 39043499028480%27=9 from by decide,
          show 70368744177664%27=25 from by decide]
      _ = 0 := by rw [scaled]; exact Nat.mul_mod_right 27 u
  have phase : t%27=18 := mod27 ⟨t%27,Nat.mod_lt t (by decide)⟩ congruence
  have splitT : t=18+27*(t/27) := by
    conv_rhs => rw [←phase]
    exact (Nat.mod_add_div t 27).symm
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<27)
  calc
    27*u = 39043499028480+70368744177664*t := scaled.symm
    _ = 27*(48358551638016+70368744177664*(t/27)) := by
      conv_lhs => rw [splitT]
      ring

theorem no_floor (t : ℕ) :
    ¬Row314StratifiedPrice.Floor LowDonors (value caller t) := by
  rintro (low|⟨u,eq,_⟩|⟨u,eq,sourceLow⟩)
  · exact no_low false t low
  · apply misses (image:=false) (a:=82+288*127) (m:=288*288) (by decide +kernel) t u
    change value caller t = _
    rw [eq]
    change 82+288*(127+288*u) = 82+288*127+(288*288)*u
    ring
  change 719649774093233458+1297036692682702848*t = 82+288*(1007+1728*u) at eq
  have param := image_parameter t u eq
  apply no_low true (t/27)
  change LowDonors (value imageSource (t/27))
  rw [param] at sourceLow
  change LowDonors (82+288*(4775+8192*(48358551638016+70368744177664*(t/27)))) at sourceLow
  convert sourceLow using 1
  change 114092137445365972018+166020696663385964544*(t/27) =
    82+288*(4775+8192*(48358551638016+70368744177664*(t/27)))
  ring

private def buyer (u : ℕ) : ℕ := 126786775303090+228509902503936*u
private def sourceGate : Gate := ⟨⟨1496619154,1207959552⟩,27,true⟩

private theorem source_ticket (u : ℕ) : CheapSix (buyer u) := by
  apply Or.inl
  let ticket : Row314FootOne.Ticket := ⟨⟨⟨1328050,1769472⟩,16,true⟩,0,1⟩
  have belongs : ticket ∈ Row314IndependentOwnOne.replace729_547 :=
    List.mem_iff_getElem.mpr ⟨30,by decide,rfl⟩
  have phase : buyer u%4608=946 := by delta buyer;omega
  refine ⟨phase,_,.breplace729_547,ticket,belongs,71652320+129140163*u,?_⟩
  change 126786775303090+228509902503936*u =
     1328050+1769472*(71652320+129140163*u)
  omega

theorem actual_shield (u : ℕ) : Shield (value donor u) := by
  have members : sourceGate ∈ Row314FootRank.b729_174 :=
    List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩
  have one : value donor u%576=82 := mod_val donor u _ _ (by decide) (by decide)
  have old : Row314RebookedFootprints.Shield (value donor u) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    have different : Row314RebookCompSix.seeds Row314FootRank.b729_174 ≠
        Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
    exact ⟨one,_,.of729_174,different,sourceGate,members,mod_val donor u _ _ (by decide) (by decide)⟩
  refine Row314CarrySixShield.Shield.seed old (Or.inr ?_)
  refine ⟨buyer u,source_ticket u,⟨4161970,3359232⟩,_,.b729_174,sourceGate,members,
    37742785+68024448*u,?_⟩
  constructor
  · change 126786775303090+228509902503936*u =
      4161970+3359232*(37742785+68024448*u)
    omega
  · change 45591759156451474+82170781731127296*u =
      1496619154+1207959552*(37742785+68024448*u)
    omega

private theorem donor_live (u : ℕ) : Live (value donor u) :=
  ThreeRow224Price.live_of_cheap (safe_at (by decide +kernel : Safe donor) u).1
    (Or.inr (mod_val donor u _ _ (by decide) (by decide)))

private theorem caller_live (u : ℕ) : Live (value caller u) :=
  ThreeRow224Price.live_of_cheap (safe_at (by decide +kernel : Safe caller) u).1
    (Or.inr (mod_val caller u _ _ (by decide) (by decide)))

theorem donor_weight (A : ℕ → Prop) (L u : ℕ) :
    Row314MiddleRaise.weight A L (value donor u)=2^30*value donor u := by
  have one : value donor u%576=82 := mod_val donor u _ _ (by decide) (by decide)
  have nonfive : value donor u%2304≠2098 := by omega
  have stays : ¬Row314MiddleRaise.Promoted A (value donor u) := fun raised => nonfive raised.1
  rw [Row314MiddleRaise.weight_eq stays L]
  change ThreeRow314Price.weight L (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
    (Row314TariffBottom.ceiling Row314FootRank.high) (value donor u) = _
  rw [ThreeRow314Price.at_open314 (donor_live u) (by omega : value donor u%288=82),
    Row314TwoFamilyPrice.off_six grade (by omega : value donor u%4608≠946),
    Row314FlexiblePrice.at_low grade one (actual_shield u)]
  rfl

theorem caller_weight_lower (A : ℕ → Prop) (L u : ℕ) :
    (2^65)*value caller u≤Row314MiddleRaise.weight A L (value caller u) := by
  classical
  have five : value caller u%2304=2098 := mod_val caller u _ _ (by decide) (by decide)
  have b1 : value caller u%4608=4402 := mod_val caller u _ _ (by decide) (by decide)
  have b2 : value caller u%9216=4402 := mod_val caller u _ _ (by decide) (by decide)
  have b3 : value caller u%9437184=290098 := mod_val caller u _ _ (by decide) (by decide)
  have ordinary : ¬Row314OwnThreeFourFive.Raised (value caller u) := by
    rintro (a|b|c|d) <;> omega
  have previous : (2^65)*value caller u≤Row314TwoFamilyIndependentFootprints.weight L (value caller u) := by
    change (2^65)*value caller u≤ThreeRow314Price.weight L
      (Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade)
      (Row314TariffBottom.ceiling Row314FootRank.high) (value caller u)
    rw [ThreeRow314Price.at_open314 (caller_live u) (by omega : value caller u%288=82),
      Row314TwoFamilyPrice.off_six grade (by omega : value caller u%4608≠946),
      Row314FlexiblePrice.at_not_one grade (by omega : value caller u%576≠82)]
    apply Nat.mul_le_mul_right
    delta Row314StratifiedPrice.price
    rw [ite_eq_left (show value caller u%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised (value caller u) from ⟨five,ordinary⟩)]
    by_cases kept : Row314StratifiedPrice.Keep LowDonors Donors (value caller u)
    · rw [ite_eq_right (not_not_intro kept),ite_eq_right (no_floor u)]
      split
      · exact (by decide : (2:ℕ)^65≤Row314StratifiedPrice.middleCharge)
      · exact (by decide : (2:ℕ)^65≤Row314StratifiedPrice.gradeCharge)
    · rw [ite_eq_left kept]
      exact (by decide : (2:ℕ)^65≤Row314StratifiedPrice.highCharge)
  exact previous.trans (Row314MiddleRaise.weight_le A L _)

theorem cheaper (A : ℕ → Prop) (L u : ℕ) :
    Row314MiddleRaise.weight A L (E 9 (parameter u)) <
      Row314MiddleRaise.weight A L (B 9 (parameter u)) := by
  rw [← donor_chart,← caller_chart,donor_weight A]
  have sizes : value donor u < value caller u := by
    change 45591759156451474+82170781731127296*u <
      719649774093233458+1297036692682702848*u
    omega
  exact (Nat.mul_lt_mul_of_pos_left sizes (by decide : 0 < (2:ℕ)^30)).trans_le
    ((Nat.mul_le_mul_right _ (by decide : (2:ℕ)^30 ≤ 2^65)).trans (caller_weight_lower A L u))

#print axioms no_floor
#print axioms actual_shield
#print axioms donor_weight
#print axioms caller_weight_lower
#print axioms cheaper
end CollatzConjecture.Row314RowNineWideBuyerTier
