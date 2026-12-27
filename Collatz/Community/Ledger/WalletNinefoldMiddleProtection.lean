import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.WalletNinefoldMiddleBook
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.WalletNinefoldMiddleProtection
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

open WalletNinefoldMiddleBook (Chart hard phases c398_2514898 c1958_91090)
open AffineMergeChecker (Aff)
open Row314GraphModularAvoid (Ray In pull pull_sound)
def Clean (a m : ℕ) := hard.all (fun e=>pull e.o.a e.o.s (a,m) (phases e))=true
instance (a m : ℕ) : Decidable (Clean a m) := by unfold Clean;infer_instance
private theorem admit {e : Chart} (mem : e∈hard) {a m t : ℕ} (checked : Clean a m)
    (hit : In (a,m) (e.o.eval t)) : ∃ r∈(phases e), In r t :=
  pull_sound (List.all_eq_true.mp checked _ mem) hit
private theorem at_value {e : Chart} (mem : e∈hard) {a m t u : ℕ} (checked : Clean a m)
    (hit : e.o.eval t=a+m*u) : ∃ r∈(phases e), In r t :=by
  apply admit mem checked;rw [hit];change (a+m*u)%m=a%m;simp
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

theorem low {e : Chart} (memE : e∈hard) (t : ℕ) : LowDonors (e.o.eval t) → ∃ r∈(phases e), In r t :=by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    exact at_value memE (of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)) eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    exact admit memE (of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)) eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form direct
    exact at_value memE clean eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  apply at_value memE (of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)) (u:=u)
  rw [eq];unfold value;ring

private def a127 : ℕ :=82+288*(226+512*136)
private def s127 : ℕ :=288*512*972
private theorem foot_checks {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all (fun g=>decide (Clean g.form.constant g.form.slope) &&
      pull a127 s127 (g.form.constant,g.form.slope) (phases c398_2514898))=true :=by
  cases book <;> decide +kernel
private theorem from127 {e : Chart} (mem : e∈hard) (t u : ℕ)
    (eq : e.o.eval t=82+288*(127+288*u))
    (fo : Row314FootRank.Foot (82+288*(226+512*u))) : ∃ r∈phases e,In r t :=by
  simp only [hard,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · change 11317042+80621568*t=82+288*(127+288*u) at eq
    have param : u=136+972*t :=by omega
    obtain ⟨gs,book,g,ing,hit⟩:=fo
    apply pull_sound (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (foot_checks book) g ing)).2
    have form : a127+s127*t=82+288*(226+512*u) :=by rw [param];unfold a127 s127;ring
    rw [form];exact hit
  · change 409906+746496*t=82+288*(127+288*u) at eq
    omega
private theorem avoid1007 {e : Chart} (mem : e∈hard) (t u : ℕ) :
    e.o.eval t≠82+288*(1007+1728*u) :=by
  have test : hard.all (fun e=>decide (separated e.o.a e.o.s (82+288*1007) (288*1728)))=true :=by decide +kernel
  have diff:=TwoHelperLedgerCuts.different (of_decide_eq_true (List.all_eq_true.mp test e mem)) t u
  intro eq;apply diff;change e.o.eval t=_;rw [eq];ring
theorem trace {e : Chart} (mem : e∈hard) (t : ℕ) (kp : Keep (e.o.eval t)) :
    ∃ r∈(phases e), In r t :=by
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp kp with fl|fo|⟨u,eq,_⟩
  · rcases fl with hit|⟨u,eq,hit⟩|⟨u,eq,_⟩
    · exact low mem t hit
    · exact from127 mem t u eq hit
    · exact False.elim (avoid1007 mem t u eq)
  · obtain ⟨gs,book,g,ing,addr⟩:=fo
    exact admit mem (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (foot_checks book) g ing)).1) addr
  · exact False.elim (avoid1007 mem t u eq)
#print axioms trace
end CollatzConjecture.WalletNinefoldMiddleProtection
