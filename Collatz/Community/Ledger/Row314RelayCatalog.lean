import Collatz.Community.Ledger.Row314FloorTable

namespace CollatzConjecture.Row314RelayCatalog
open Row314FootRank (Foot)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Middle Floor)
open ThreeHeightSixGateCertificates (Form value)
open Row314FloorTable (sub subst_value)
set_option maxRecDepth 120000
set_option maxHeartbeats 240000000
set_option exponentiation.threshold 8192

variable {x s b k : ℕ} {f : Form}

def Apart (x s : ℕ) (f : Form) : Prop :=
  x%Nat.gcd f.slope s ≠ f.constant%Nat.gcd f.slope s
instance (x s : ℕ) (f : Form) : Decidable (Apart x s f) := by
  unfold Apart
  infer_instance

private theorem miss (sep : Apart x s f)
    (hit : (x+s*k)%f.slope=f.constant%f.slope) : False := by
  apply sep
  have d := Nat.gcd_dvd_left f.slope s
  have q := congrArg (fun z => z%Nat.gcd f.slope s) hit
  change ((x+s*k)%f.slope)%Nat.gcd f.slope s=(f.constant%f.slope)%Nat.gcd f.slope s at q
  rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d] at q
  obtain ⟨z,e⟩ := Nat.gcd_dvd_right f.slope s
  generalize Nat.gcd f.slope s = m at q e ⊢
  rw [e,Nat.mul_assoc,Nat.add_mul_mod_self_left] at q
  exact q

private theorem at_residue {t : ℕ} (eq : b=value f t) :
    b%f.slope=f.constant%f.slope := by rw [eq];simp [value]

/-- Pulled back from the actual middle-layer Foot alternatives at node 4319. -/
def On38 (k : ℕ) : Prop :=
  k%4096=3605 ∨
  k%32768=3886 ∨
  k%262144=10814 ∨
  k%32768=13892 ∨
  k%32768=24780 ∨
  k%262144=46481 ∨
  k%524288=345744

/-- The first three are the only Interior slots still requiring a comparison. -/
def On39 (k : ℕ) : Prop :=
  k%32768=29084 ∨
  k%2097152=1009670 ∨
  k%8388608=2119142 ∨
  k%1048576=803756 ∨
  k%1048576=325464 ∨
  k%2097152=1003288 ∨
  k%8388608=5930115 ∨
  k%8388608=8185608 ∨
  k%8388608=4596511

def Left39 (k : ℕ) : Prop :=
  k%32768=29084 ∨
  k%2097152=1009670 ∨
  k%8388608=2119142

theorem middle (md : Middle (4540978+5971968*k)) : On38 k := by
  rcases md with ⟨gs,book,g,mem,hit⟩|⟨u,eq,_⟩
  · have ok : ∀ g∈gs, Apart 4540978 5971968 g.form ∨
        g.form=⟨394193458,301989888⟩ ∨
        g.form=⟨3884255794,2415919104⟩ ∨
        g.form=⟨25930697266,19327352832⟩ ∨
        g.form=⟨3241790002,2415919104⟩ ∨
        g.form=⟨10282519090,7247757312⟩ ∨
        g.form=⟨26331998770,19327352832⟩ ∨
        g.form=⟨54731950642,38654705664⟩ := by
      cases book <;> decide +kernel
    rcases ok g mem with sep|e|e|e|e|e|e|e
    · exact (miss sep hit).elim
    · rw [e] at hit
      change (4540978+5971968*k)%301989888=92203570 at hit
      unfold On38
      omega
    · rw [e] at hit
      change (4540978+5971968*k)%2415919104=1468336690 at hit
      unfold On38
      omega
    · rw [e] at hit
      change (4540978+5971968*k)%19327352832=6603344434 at hit
      unfold On38
      omega
    · rw [e] at hit
      change (4540978+5971968*k)%2415919104=825870898 at hit
      unfold On38
      omega
    · rw [e] at hit
      change (4540978+5971968*k)%7247757312=3034761778 at hit
      unfold On38
      omega
    · rw [e] at hit
      change (4540978+5971968*k)%19327352832=7004645938 at hit
      unfold On38
      omega
    · rw [e] at hit
      change (4540978+5971968*k)%38654705664=16077244978 at hit
      unfold On38
      omega
  · change 4540978+5971968*k = 82+288*(1007+1728*u) at eq
    omega

private theorem inside (a : Row314JointInterior.Donors (3640114+8957952*k)) : On39 k := by
  obtain ⟨gs,book,r,mem,hit⟩ := a
  have ok : ∀ r∈gs, Apart 3640114 8957952 r.gate.form ∨
      r.gate.form=⟨3241331506,1207959552⟩ ∨
      r.gate.form=⟨153996733234,77309411328⟩ ∨
      r.gate.form=⟨738154883890,309237645312⟩ ∨
      r.gate.form=⟨87545465650,38654705664⟩ ∨
      r.gate.form=⟨93701016370,38654705664⟩ ∨
      r.gate.form=⟨174136494898,77309411328⟩ ∨
      r.gate.form=⟨2097477688114,927712935936⟩ := by
    cases book <;> decide +kernel
  rcases ok r mem with sep|e|e|e|e|e|e|e
  · exact (miss sep hit).elim
  · rw [e] at hit
    change (3640114+8957952*k)%1207959552=825412402 at hit
    unfold On39
    omega
  · rw [e] at hit
    change (3640114+8957952*k)%77309411328=76687321906 at hit
    unfold On39
    omega
  · rw [e] at hit
    change (3640114+8957952*k)%309237645312=119679593266 at hit
    unfold On39
    omega
  · rw [e] at hit
    change (3640114+8957952*k)%38654705664=10236054322 at hit
    unfold On39
    omega
  · rw [e] at hit
    change (3640114+8957952*k)%38654705664=16391605042 at hit
    unfold On39
    omega
  · rw [e] at hit
    change (3640114+8957952*k)%77309411328=19517672242 at hit
    unfold On39
    omega
  · rw [e] at hit
    change (3640114+8957952*k)%927712935936=242051816242 at hit
    unfold On39
    omega

private theorem called (a : Row314FootCallerCheap.Called (3640114+8957952*k)) : On39 k := by
  obtain ⟨_,gs,book,g,mem,t,_,eq⟩ := a
  have ok : ∀ g∈gs, Apart 3640114 8957952 g.form ∨
      g.form=⟨346202901298,309237645312⟩ ∨
      g.form=⟨355959364402,309237645312⟩ := by
    cases book <;> decide +kernel
  rcases ok g mem with sep|e|e
  · exact (miss sep (at_residue eq)).elim
  all_goals rw [e] at eq
  all_goals simp only [value] at eq
  all_goals unfold On39
  all_goals omega

private theorem direct (a : Row314DirectSupport.Donors b) (eq : 3640114+8957952*k=b) :
    False := by
  cases a <;> omega

private theorem virtuals (a : Row314VirtualLocalRays.Donors (3640114+8957952*k)) : False := by
  obtain ⟨gs,r,s,tag,g,mem,t,eq⟩ := a
  have ok : ∀ w∈gs, Apart 3640114 8957952 (sub w.form ⟨r,s⟩) := by
    cases tag <;> decide +kernel
  have e : 3640114+8957952*k=value (sub g.form ⟨r,s⟩) t := by
    rw [subst_value]
    exact eq
  exact miss (ok g mem) (at_residue e)

theorem floor_cases (fl : Floor LowDonors (3640114+8957952*k)) : On39 k := by
  rcases fl with low|⟨u,eq,_⟩|⟨u,eq,_⟩
  · rcases low with c|i|d|v
    · exact called c
    · exact inside i
    · exact (direct d (k:=k) rfl).elim
    · exact (virtuals v).elim
  · change 3640114+8957952*k = 82+288*(127+288*u) at eq
    omega
  · change 3640114+8957952*k = 82+288*(1007+1728*u) at eq
    omega

#print axioms middle
#print axioms floor_cases
end CollatzConjecture.Row314RelayCatalog
