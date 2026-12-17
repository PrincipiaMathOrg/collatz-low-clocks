import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.WalletLastRawFoot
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

def base : ℕ := 33529906
def step : ℕ := 35831808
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



open Row314GraphModularAvoid (Ray In pull pull_sound)
def phases : List Ray := [(36194,65536),(1073,8192),(28497,32768),(72721,131072),(401,8192),(10658,32768),(942,16384),(7978,8192),(27452,32768)]
private theorem foot_checks {gs : List Gate} (actual : Row314FootRank.CompanionBook gs) :
    gs.all (fun g=>pull base step (g.form.constant,g.form.slope) phases)=true :=by
  cases actual <;> decide +kernel
theorem trace {u : ℕ} (kp : Keep (point u)) : ∃ r∈phases, In r u :=by
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp kp with fl|fo|⟨t,eq,_⟩
  · exact False.elim (no_floor u fl)
  · obtain ⟨gs,book,g,mem,hit⟩:=fo
    exact pull_sound (List.all_eq_true.mp (foot_checks book) g mem) hit
  · exfalso
    apply misses (a:=82+288*1007) (m:=288*1728) (by decide +kernel) u t
    rw [eq]
    change 82+288*(1007+1728*t) = _
    ring
#print axioms trace
end CollatzConjecture.WalletLastRawFoot
