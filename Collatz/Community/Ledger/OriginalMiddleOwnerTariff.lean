import Collatz.Community.Ledger.OriginalMarkedOwner
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.OriginalMiddleOwnerTariff
open RebookedCrossedCuts (separated excludes)
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314OwnOneFullGradeTable (grade)
open Row314FootRank (b2187_2019)
set_option maxHeartbeats 60000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

def base : ℕ := 1156402+2239488*570
def step : ℕ := 2239488*8192
def point (t : ℕ) := base+step*t
def Clean (a m : ℕ) := separated base step a m
instance (a m : ℕ) : Decidable (Clean a m) := by unfold Clean;infer_instance
theorem misses {a m : ℕ} (clean : Clean a m) (t u : ℕ) : point t≠a+m*u :=
  TwoHelperLedgerCuts.different clean t u

private theorem called_tests {f : Form} {gs : List Gate} (p : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (Clean g.form.constant g.form.slope))=true := by
  cases p <;> decide +kernel

private theorem interior_tests {rs : List Row314FootInterior.Receipt} (p : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (Clean r.gate.form.constant r.gate.form.slope))=true := by
  cases p <;> decide +kernel

private theorem virtual_tests {gs : List Gate} {a d : ℕ} (p : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (Clean (g.form.constant+g.form.slope*a) (g.form.slope*d)))=true := by
  cases p <;> decide +kernel

private theorem direct_form {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m u, Clean a m ∧ n=a+m*u := by
  cases p with
  | gate0 t => exact ⟨31129325362,19327352832,t,by decide +kernel,rfl⟩
  | gate1 t => exact ⟨102956847922,57982058496,t,by decide +kernel,rfl⟩
  | gate2 t => exact ⟨64302142258,57982058496,t,by decide +kernel,rfl⟩
  | gate3 t => exact ⟨132185465650,77309411328,t,by decide +kernel,rfl⟩
  | gate4 t => exact ⟨810292663090,463856467968,t,by decide +kernel,rfl⟩
  | gate5 t => exact ⟨14296163122,9663676416,t,by decide +kernel,rfl⟩
  | gate6 t => exact ⟨655673840434,463856467968,t,by decide +kernel,rfl⟩
  | gate7 t => exact ⟨83629495090,57982058496,t,by decide +kernel,rfl⟩
  | gate8 t => exact ⟨501055017778,463856467968,t,by decide +kernel,rfl⟩
  | gate9 t => exact ⟨678889313074,463856467968,t,by decide +kernel,rfl⟩
  | gate10 t => exact ⟨833508135730,463856467968,t,by decide +kernel,rfl⟩
  | gate11 t => exact ⟨524270490418,463856467968,t,by decide +kernel,rfl⟩
  | gate12 t => exact ⟨136054711090,77309411328,t,by decide +kernel,rfl⟩

theorem no_low (t : ℕ) : ¬Row314LocalizedFootprints.LowDonors (point t) := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)
    exact misses clean t u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)
    exact excludes clean t eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form direct
    exact misses clean t u eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)
  apply misses clean t u
  rw [eq]
  unfold value
  ring

theorem no_floor (t : ℕ) :
    ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (point t) := by
  rintro (low|⟨u,eq,_⟩|⟨u,eq,_⟩)
  · exact no_low t low
  · apply misses (a:=82+288*127) (m:=288*288) (by decide +kernel) t u
    rw [eq]
    change 82+288*(127+288*u) = _
    ring
  · apply misses (a:=82+288*1007) (m:=288*1728) (by decide +kernel) t u
    rw [eq]
    change 82+288*(1007+1728*u) = _
    ring

theorem foot (t : ℕ) : Row314FootRank.Foot (point t) := by
  refine ⟨b2187_2019,.of2187_2019,b2187_2019[3]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change point t%75497472=145202482%75497472
  unfold point base step;omega

theorem price (t : ℕ) : OriginalMarkedOwner.tariff (point t)=2^65*point t := by
  classical
  have five : point t%2304=2098 :=by unfold point base step;omega
  have plain : ¬Row314OwnThreeFourFive.Raised (point t) :=by unfold Row314OwnThreeFourFive.Raised point base step;omega
  have mid : Row314StratifiedPrice.Middle (point t) := Or.inl (foot t)
  have kept : Keep (point t) :=Row314JointPrice.keep_of_foot (foot t)
  have rate : fee (point t)=2^65 :=by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade (point t)=_
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    unfold Row314StratifiedPrice.price
    rw [if_pos ⟨five,plain⟩,if_neg (not_not_intro kept),if_neg (no_floor t),if_pos mid]
    rfl
  have live : ThreeRow224Price.Live (point t) :=by
    rw [show point t=2098+2304*((point t)/2304) by omega];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight _ fee _ (point t)=_
  rw [ThreeRow314Price.at_open314 live (by omega),rate]
#print axioms no_floor
#print axioms price
end CollatzConjecture.OriginalMiddleOwnerTariff
