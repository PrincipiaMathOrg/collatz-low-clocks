import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
import Collatz.Community.Ledger.TwoHelperLedgerCuts
namespace CollatzConjecture.WalletDyadicTerminalOwners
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

def rows : List (ℕ×ℕ) := [(14474918962,73383542784), (1102909904434,4696546738176), (1816702857010,7044820107264), (393104247346,1761205026816), (254504242,2293235712), (78860495117746,676302730297344), (36732183275314,338151365148672), (141848660530,587068342272), (161176013362,195689447424), (18796399847218,37572373905408), (3320007982642,5283615080448)]
def occurs (b : ℕ) := ∃ l∈rows,b%l.2=l.1%l.2
def Clean (a m : ℕ) : Prop := ∀ l∈rows,separated l.1 l.2 a m
instance (a m : ℕ) : Decidable (Clean a m) :=by unfold Clean;infer_instance
private theorem clash {b a m : ℕ} (here : occurs b) (clean : Clean a m) (hit : b%m=a%m) : False :=by
  obtain ⟨l,mem,at_l⟩:=here
  have h : b%(l.2.gcd m) =l.1%(l.2.gcd m) :=
    (show Nat.ModEq l.2 b l.1 from at_l).of_dvd (Nat.gcd_dvd_left _ _)
  have g : b%(l.2.gcd m) =a%(l.2.gcd m) :=
    (show Nat.ModEq m b a from hit).of_dvd (Nat.gcd_dvd_right _ _)
  exact clean l mem (h.symm.trans g)
private theorem misses {b a m : ℕ} (here : occurs b) (clean : Clean a m) (u : ℕ) : b≠a+m*u :=by
  intro h;apply clash here clean;rw [h,Nat.add_mul_mod_self_left]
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

theorem no_low {b : ℕ} (here : occurs b) : ¬Row314LocalizedFootprints.LowDonors b := by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    have clean:=of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)
    exact misses here clean u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    have clean:=of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem)
    exact clash here clean eq
  · obtain ⟨a,m,u,clean,eq⟩:=direct_form direct
    exact misses here clean u eq
  obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
  have clean:=of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)
  apply misses here clean u
  rw [eq]
  unfold value
  ring

theorem no_floor {b : ℕ} (here : occurs b) :
    ¬Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors b := by
  rintro (low|⟨u,eq,_⟩|⟨u,eq,_⟩)
  · exact no_low here low
  · apply misses (a:=82+288*127) (m:=288*288) here (by decide +kernel) u
    rw [eq]
    change 82+288*(127+288*u) = _
    ring
  · apply misses (a:=82+288*1007) (m:=288*1728) here (by decide +kernel) u
    rw [eq]
    change 82+288*(1007+1728*u) = _
    ring


def foot_ok (g : Gate) := decide (Clean g.form.constant g.form.slope ∨
    g.form.slope=150994944 ∧ g.form.constant%150994944=235629874%150994944)
private theorem foot_tests {gs : List Gate} (p : Row314FootRank.CompanionBook gs) :
    gs.all foot_ok=true :=by cases p <;> decide +kernel
theorem foot {b : ℕ} (here : occurs b) (fo : Row314FootRank.Foot b) :
    b%150994944=235629874%150994944 :=by
  obtain ⟨gs,reg,g,mem,eq⟩:=fo
  rcases of_decide_eq_true (List.all_eq_true.mp (foot_tests reg) g mem) with away|⟨size,res⟩
  · exact (clash here away eq).elim
  · simpa only [size,res] using eq
theorem sole {b : ℕ} (here : occurs b) (keep : Keep b) : b%36691771392=23186861362 :=by
  have key : b%150994944=235629874%150994944 :=by
    rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with fl|fo|⟨u,eq,_⟩
    · exact (no_floor here fl).elim
    · exact foot here fo
    · exfalso;apply misses (a:=82+288*1007) (m:=288*1728) here (by decide +kernel) u
      rw [eq];change 82+288*(1007+1728*u) = _;ring
  obtain ⟨l,mem,h⟩:=here
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals dsimp only [Prod.fst,Prod.snd] at h
  all_goals omega
#print axioms sole
end CollatzConjecture.WalletDyadicTerminalOwners
