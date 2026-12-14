import Collatz.Community.Ledger.WalletEightShieldReceipts
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.WalletEightShieldFloors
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

open WalletEightShieldReceipts (Case cases)
open AffineMergeChecker (Aff)
def Clean (a m : ℕ) := cases.all (fun c=>decide (separated c.owner.a c.owner.s a m))=true
instance (a m : ℕ) : Decidable (Clean a m) := by unfold Clean;infer_instance
private theorem misses {e : Case} (mem : e∈cases) {a m : ℕ} (clean : Clean a m) (t u : ℕ) :
    e.owner.eval t≠a+m*u := TwoHelperLedgerCuts.different (of_decide_eq_true (List.all_eq_true.mp clean e mem)) t u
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

theorem no_low {e : Case} (memE : e∈cases) (t : ℕ) : ¬Row314LocalizedFootprints.LowDonors (e.owner.eval t) := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)
    exact misses memE clean t u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)
    exact excludes (of_decide_eq_true (List.all_eq_true.mp clean e memE)) t eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form direct
    exact misses memE clean t u eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)
  apply misses memE clean t u
  rw [eq]
  unfold value
  ring

private def phases127 : List Aff := [⟨3447852159315628,8549802417586176⟩,⟨755437664818,2087354105856⟩]
private def companion127 (f : Aff) : Aff := ⟨82+288*(226+512*f.a),288*512*f.s⟩
private theorem starts : cases.all (fun e=>decide (separated e.owner.a e.owner.s (82+288*127) (288*288)) ||
    phases127.any (fun f=>decide (e.owner.a=82+288*(127+288*f.a) ∧ e.owner.s=288*288*f.s)))=true :=by decide +kernel
private theorem foot_checks {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all (fun g=>phases127.all (fun f=>decide
      (separated (companion127 f).a (companion127 f).s g.form.constant g.form.slope)))=true :=by
  cases book <;> decide +kernel
private theorem avoid127 {e : Case} (mem : e∈cases) (t u : ℕ)
    (eq : e.owner.eval t=82+288*(127+288*u)) (fo : Row314FootRank.Foot (82+288*(226+512*u))) : False :=by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp starts e mem) with apart|possible
  · apply TwoHelperLedgerCuts.different (of_decide_eq_true apart) t u
    rw [show e.owner.a+e.owner.s*t=e.owner.eval t from rfl,eq];ring
  · obtain ⟨f,inF,yes⟩:=List.any_eq_true.mp possible
    obtain ⟨a,s⟩:=of_decide_eq_true yes
    have param : u=f.a+f.s*t :=by
      have h : 82+288*(127+288*(f.a+f.s*t))=82+288*(127+288*u) :=by
        calc
          _=e.owner.eval t :=by unfold Aff.eval;rw [a,s];ring
          _=_ :=eq
      omega
    obtain ⟨gs,book,g,ing,addr⟩:=fo
    have cl:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (foot_checks book) g ing) f inF)
    apply excludes cl t
    have form : (companion127 f).a+(companion127 f).s*t=82+288*(226+512*u) :=by
      rw [param];dsimp [companion127];ring
    rwa [form]

theorem no_floor {e : Case} (memE : e∈cases) (t : ℕ) :
    ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors (e.owner.eval t) := by
  rintro (low|⟨u,eq,foot⟩|⟨u,eq,_⟩)
  · exact no_low memE t low
  · exact avoid127 memE t u eq foot
  · apply misses (a:=82+288*1007) (m:=288*1728) memE (by decide +kernel) t u
    rw [eq]
    change 82+288*(1007+1728*u) = _
    ring


#print axioms no_floor
end CollatzConjecture.WalletEightShieldFloors
