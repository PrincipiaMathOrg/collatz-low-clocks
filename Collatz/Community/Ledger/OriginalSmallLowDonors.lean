import Collatz.Community.Ledger.OriginalMiddleOwnerTariff
import Collatz.Community.Ledger.OriginalSmallOwnerFilter
namespace CollatzConjecture.OriginalSmallLowDonors
open OriginalSmallOwnerFilter (Small clear excludes missing)
open ThreeHeightSixGateCertificates (Form Gate value)
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000
private theorem called_tests {f : Form} {gs : List Gate} (p : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (clear g.form.constant g.form.slope false=true))=true := by
  cases p <;> decide +kernel

private theorem interior_tests {rs : List Row314FootInterior.Receipt} (p : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (clear r.gate.form.constant r.gate.form.slope true=true))=true := by
  cases p <;> decide +kernel

private theorem virtual_tests {gs : List Gate} {a d : ℕ} (p : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (clear (g.form.constant+g.form.slope*a) (g.form.slope*d) false=true))=true := by
  cases p <;> decide +kernel

private theorem direct_form {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m u, clear a m false=true ∧ n=a+m*u := by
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

theorem no_low {c : ℕ} (small : Small c) : ¬Row314LocalizedFootprints.LowDonors c := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)
    exact missing clean small u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)
    exact excludes clean small (by trivial) eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form direct
    exact missing clean small u eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)
  apply missing clean small u
  rw [eq]
  unfold value
  ring

#print axioms no_low
end CollatzConjecture.OriginalSmallLowDonors
