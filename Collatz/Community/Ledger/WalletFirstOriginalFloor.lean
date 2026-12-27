import Collatz.Community.Ledger.Row314LocalizedFootprints
namespace CollatzConjecture.WalletFirstOriginalFloor
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
set_option maxHeartbeats 60000000
set_option maxRecDepth 50000
def first : ℕ:=1460530
def Small (x : ℕ) := (x%2304=2098 ∧ x<first) ∨ x=1375282 ∨ x=3734578 ∨ x=6093874
def Clean (l a m : ℕ) : Prop :=
    (first ≤ l ∨ 2304∣m ∧ a%2304≠2098) ∧
    (1375282<l ∨ 1375282%m≠a%m) ∧ (3734578<l ∨ 3734578%m≠a%m) ∧
    (6093874<l ∨ 6093874%m≠a%m)
instance (l a m:ℕ) : Decidable (Clean l a m):=by unfold Clean;infer_instance
private theorem incompatible {x l a m : ℕ} (small : Small x) (cut : Clean l a m)
    (le : l ≤ x) (eq : x%m=a%m) : False :=by
  obtain ⟨h,p,q,r⟩:=cut
  rcases small with ⟨f,lt⟩|rfl|rfl|rfl
  · rcases h with lo|⟨dv,ne⟩
    · omega
    · have rem : x%2304=a%2304:=(show Nat.ModEq m x a from eq).of_dvd dv
      exact ne (rem.symm.trans f)
  all_goals omega
private theorem avoid {x a m : ℕ} (sm : Small x) (cut : Clean a a m) (u : ℕ) : x≠a+m*u :=by
  intro eq;subst x;apply incompatible sm cut (Nat.le_add_right ..);simp
private theorem called_tests {f : Form} {gs : List Gate} (p : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g=>decide (Clean g.form.constant g.form.constant g.form.slope))=true :=by
  cases p <;> decide +kernel
private theorem interior_tests {rs : List Row314FootInterior.Receipt} (p : Row314JointInterior.PathData rs) :
    rs.all (fun r=>decide (Clean (r.gate.form.constant%r.gate.form.slope) r.gate.form.constant r.gate.form.slope))=true :=by
  cases p <;> decide +kernel
private theorem virtual_tests {gs : List Gate} {a d : ℕ} (p : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g=>let A:=g.form.constant+g.form.slope*a
                   decide (Clean A A (g.form.slope*d)))=true :=by
  cases p <;> decide +kernel
private theorem direct_form {n : ℕ} (p : Row314DirectSupport.Donors n) :
    ∃ a m u, Clean a a m ∧ n=a+m*u := by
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

private theorem no_low {x : ℕ} (sm : Small x) : ¬LowDonors x :=by
  rintro (called|inside|direct|virtual)
  · obtain ⟨f,gs,reg,g,mem,u,_,eq⟩:=called
    exact avoid sm (of_decide_eq_true (List.all_eq_true.mp (called_tests reg) g mem)) u eq
  · obtain ⟨rs,reg,r,mem,eq⟩:=inside
    exact incompatible sm (of_decide_eq_true (List.all_eq_true.mp (interior_tests reg) r mem))
      (by rw [←eq];exact Nat.mod_le ..) eq
  · obtain ⟨a,m,u,cl,eq⟩:=direct_form direct;exact avoid sm cl u eq
  · obtain ⟨gs,a,d,reg,g,mem,u,eq⟩:=virtual
    apply avoid sm (of_decide_eq_true (List.all_eq_true.mp (virtual_tests reg) g mem)) u
    rw [eq];unfold value;ring

def FootTest (g : Gate) :=decide (2600000 ≤ g.form.constant%g.form.slope ∨
    g.form.constant%(Nat.gcd 147456 g.form.slope)≠65170%(Nat.gcd 147456 g.form.slope))
private theorem foot_tests {gs : List Gate} (p : Row314FootRank.CompanionBook gs) :
    gs.all FootTest=true :=by
  cases p <;> decide +kernel
private theorem no_foot {v : ℕ} (lt : v<18) : ¬Row314FootRank.Foot (65170+147456*v) :=by
  rintro ⟨gs,book,g,mem,eq⟩
  rcases of_decide_eq_true (List.all_eq_true.mp (foot_tests book) g mem) with big|ne
  · rw [←eq] at big;have:=Nat.mod_le (65170+147456*v) g.form.slope;omega
  · have ha : Nat.ModEq 147456 (65170+147456*v) 65170:=by simp [Nat.ModEq]
    have hb : Nat.ModEq g.form.slope (65170+147456*v) g.form.constant:=eq
    exact ne ((hb.of_dvd (Nat.gcd_dvd_right ..)).symm.trans (ha.of_dvd (Nat.gcd_dvd_left ..)))

theorem minimum {x : ℕ} (five : x%2304=2098) (floor : Floor LowDonors x) : first ≤ x :=by
  by_contra! lt
  rcases floor with lo|⟨v,eq,fo⟩|⟨v,eq,lo⟩
  · exact no_low (.inl ⟨five,lt⟩) lo
  · change x=82+288*(127+288*v) at eq
    change Row314FootRank.Foot (82+288*(226+512*v)) at fo
    rw [show 82+288*(226+512*v)=65170+147456*v by ring] at fo
    apply no_foot _ fo;unfold first at lt;omega
  · change x=82+288*(1007+1728*v) at eq
    change LowDonors (82+288*(4775+8192*v)) at lo
    apply no_low _ lo;unfold Small first at *;omega

theorem present : Floor LowDonors first :=by
  apply Or.inl;apply Or.inr;apply Or.inl
  let rs:=Row314JointInterior.b41472_100
  exact ⟨rs,.b41472_100Path,rs[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),by decide +kernel⟩
#print axioms minimum
#print axioms present
end CollatzConjecture.WalletFirstOriginalFloor
