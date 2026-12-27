import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.WalletLockTrapReceipts
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.WalletLockTrapProtection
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

open WalletLockTrapReceipts (Chart charts)
open AffineMergeChecker (Aff)
open Row314GraphModularAvoid (Ray In pull pull_sound)
def Clean (a m : ℕ) := charts.all (fun e=>pull e.o.a e.o.s (a,m) e.phases)=true
instance (a m : ℕ) : Decidable (Clean a m) := by unfold Clean;infer_instance
private theorem admit {e : Chart} (mem : e∈charts) {a m t : ℕ} (checked : Clean a m)
    (hit : In (a,m) (e.o.eval t)) : ∃ r∈e.phases, In r t :=
  pull_sound (List.all_eq_true.mp checked _ mem) hit
private theorem at_value {e : Chart} (mem : e∈charts) {a m t u : ℕ} (checked : Clean a m)
    (hit : e.o.eval t=a+m*u) : ∃ r∈e.phases, In r t :=by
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

theorem low {e : Chart} (memE : e∈charts) (t : ℕ) : LowDonors (e.o.eval t) → ∃ r∈e.phases, In r t :=by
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

private def phases127 : List Aff := [⟨49708,62208⟩]
private def companion127 (f : Aff) : Aff := ⟨82+288*(226+512*f.a),288*512*f.s⟩
private theorem starts : charts.all (fun e=>decide (separated e.o.a e.o.s (82+288*127) (288*288)) ||
    phases127.any (fun f=>decide (e.o.a=82+288*(127+288*f.a) ∧ e.o.s=288*288*f.s)))=true :=by decide +kernel
private theorem foot_checks {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all (fun g=>decide (Clean g.form.constant g.form.slope) && phases127.all (fun f=>decide
      (separated (companion127 f).a (companion127 f).s g.form.constant g.form.slope)))=true :=by
  cases book <;> decide +kernel
private theorem avoid127 {e : Chart} (mem : e∈charts) (t u : ℕ)
    (eq : e.o.eval t=82+288*(127+288*u)) (fo : Row314FootRank.Foot (82+288*(226+512*u))) : False :=by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp starts e mem) with apart|possible
  · apply TwoHelperLedgerCuts.different (of_decide_eq_true apart) t u
    rw [show e.o.a+e.o.s*t=e.o.eval t from rfl,eq];ring
  · obtain ⟨f,inF,yes⟩:=List.any_eq_true.mp possible
    obtain ⟨a,s⟩:=of_decide_eq_true yes
    have param : u=f.a+f.s*t :=by
      have h : 82+288*(127+288*(f.a+f.s*t))=82+288*(127+288*u) :=by
        calc
          _=e.o.eval t :=by unfold Aff.eval;rw [a,s];ring
          _=_ :=eq
      omega
    obtain ⟨gs,book,g,ing,addr⟩:=fo
    have cl:=of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (foot_checks book) g ing)).2 f inF)
    apply excludes cl t
    have form : (companion127 f).a+(companion127 f).s*t=82+288*(226+512*u) :=by
      rw [param];dsimp [companion127];ring
    rwa [form]

private theorem avoid1007 {e : Chart} (mem : e∈charts) (t u : ℕ) :
    e.o.eval t≠82+288*(1007+1728*u) :=by
  have test : charts.all (fun e=>decide (separated e.o.a e.o.s (82+288*1007) (288*1728)))=true :=by decide +kernel
  have diff:=TwoHelperLedgerCuts.different (of_decide_eq_true (List.all_eq_true.mp test e mem)) t u
  intro eq;apply diff;change e.o.eval t=_;rw [eq];ring
theorem trace {e : Chart} (mem : e∈charts) (t : ℕ) (kp : Keep (e.o.eval t)) :
    ∃ r∈e.phases, In r t :=by
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp kp with fl|fo|⟨u,eq,_⟩
  · rcases fl with hit|⟨u,eq,hit⟩|⟨u,eq,_⟩
    · exact low mem t hit
    · exact False.elim (avoid127 mem t u eq hit)
    · exact False.elim (avoid1007 mem t u eq)
  · obtain ⟨gs,book,g,ing,addr⟩:=fo
    exact admit mem (of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (foot_checks book) g ing)).1) addr
  · exact False.elim (avoid1007 mem t u eq)
#print axioms trace
end CollatzConjecture.WalletLockTrapProtection
