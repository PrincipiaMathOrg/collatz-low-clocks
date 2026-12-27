import Collatz.Community.Ledger.HeavyLockOwnerAtlas
import Collatz.Community.Ledger.Row314LocalizedFootprints
namespace CollatzConjecture.Lower16FootException
open ThreeHeightSixGateCertificates
open HeavyLockOwnerCover (Mask clear_sound)
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
def cells : Mask := .leaf 11298484018 13759414272
def safeForm (a m : ℕ) := cells.clear a m
def safeBook (gs : List Gate) := gs.all (fun g=>safeForm g.form.constant g.form.slope)
theorem safe_gate {gs : List Gate} (ok : safeBook gs=true) {g : Gate} (mem : g∈gs)
    {b : ℕ} (h : cells.hit b=true) : b%g.form.slope ≠ g.form.constant%g.form.slope := by
  intro e
  have yes:=List.all_eq_true.mp ok g mem
  have no:=clear_sound cells h e
  change cells.clear g.form.constant g.form.slope=true at yes
  rw [no] at yes
  contradiction
def oneGate (a m : ℕ) := safeForm a m || decide (a=46291562290 ∧ m=43486543872)
theorem foot_mode {b : ℕ} (h : cells.hit b=true) (ft : Row314FootRank.Foot b) :
    b%43486543872=46291562290%43486543872 :=by
  obtain ⟨gs,tag,g,mem,eqn⟩:=ft
  have ok : gs.all (fun q=>oneGate q.form.constant q.form.slope)=true :=by cases tag <;> decide +kernel
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok g mem) with off|same
  · have dis:=clear_sound cells h eqn
    exact False.elim (Bool.noConfusion (dis.symm.trans off))
  · obtain ⟨a,m⟩:=of_decide_eq_true same
    rwa [a,m] at eqn
theorem noCalled {b : ℕ} (h : cells.hit b=true) : ¬Row314FootCallerCheap.Called b := by
  rintro ⟨f,gs,tag,g,mem,t,_,rfl⟩
  have ok : safeBook gs=true := by
    cases tag <;> decide +kernel
  exact safe_gate ok mem h (by simp [value,Nat.add_mod])
def safeReceipts (rs : List Row314FootInterior.Receipt) := rs.all (fun r=>safeForm r.gate.form.constant r.gate.form.slope)
theorem noInterior {b : ℕ} (h : cells.hit b=true) : ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,tag,r,mem,eqn⟩
  have ok : safeReceipts rs=true := by
    cases tag <;> decide +kernel
  have yes:=List.all_eq_true.mp ok r mem
  change cells.clear r.gate.form.constant r.gate.form.slope=true at yes
  rw [clear_sound cells h eqn] at yes
  contradiction
theorem noAffine {b a m : ℕ} (h : cells.hit b=true) (ok : safeForm a m=true) (t : ℕ) :
    b ≠ a+m*t := by
  rintro rfl
  have eqn : (a+m*t)%m=a%m := by simp [Nat.add_mod]
  change cells.clear a m=true at ok
  rw [clear_sound cells h eqn] at ok
  contradiction
theorem noDirect {b : ℕ} (h : cells.hit b=true) : ¬Row314DirectSupport.Donors b := by
  intro tag
  cases tag with
  | gate0 t => exact noAffine (a:=31129325362) (m:=19327352832) h (by decide +kernel) t rfl
  | gate1 t => exact noAffine (a:=102956847922) (m:=57982058496) h (by decide +kernel) t rfl
  | gate2 t => exact noAffine (a:=64302142258) (m:=57982058496) h (by decide +kernel) t rfl
  | gate3 t => exact noAffine (a:=132185465650) (m:=77309411328) h (by decide +kernel) t rfl
  | gate4 t => exact noAffine (a:=810292663090) (m:=463856467968) h (by decide +kernel) t rfl
  | gate5 t => exact noAffine (a:=14296163122) (m:=9663676416) h (by decide +kernel) t rfl
  | gate6 t => exact noAffine (a:=655673840434) (m:=463856467968) h (by decide +kernel) t rfl
  | gate7 t => exact noAffine (a:=83629495090) (m:=57982058496) h (by decide +kernel) t rfl
  | gate8 t => exact noAffine (a:=501055017778) (m:=463856467968) h (by decide +kernel) t rfl
  | gate9 t => exact noAffine (a:=678889313074) (m:=463856467968) h (by decide +kernel) t rfl
  | gate10 t => exact noAffine (a:=833508135730) (m:=463856467968) h (by decide +kernel) t rfl
  | gate11 t => exact noAffine (a:=524270490418) (m:=463856467968) h (by decide +kernel) t rfl
  | gate12 t => exact noAffine (a:=136054711090) (m:=77309411328) h (by decide +kernel) t rfl
def safeVirtual (gs : List Gate) (a d : ℕ) :=
  gs.all (fun g=>safeForm (value g.form a) (g.form.slope*d))
theorem noVirtual {b : ℕ} (h : cells.hit b=true) : ¬Row314VirtualLocalRays.Donors b := by
  rintro ⟨gs,a,d,tag,g,mem,t,rfl⟩
  have ok : safeVirtual gs a d=true := by
    cases tag <;> decide +kernel
  have yes:=List.all_eq_true.mp ok g mem
  exact noAffine h yes t (by unfold value; ring)
theorem noLow {b : ℕ} (h : cells.hit b=true) : ¬Row314LocalizedFootprints.LowDonors b :=
  fun tag=>tag.elim (noCalled h) (fun row=>row.elim (noInterior h) (fun q=>q.elim (noDirect h) (noVirtual h)))
#print axioms foot_mode
#print axioms noLow
end CollatzConjecture.Lower16FootException
