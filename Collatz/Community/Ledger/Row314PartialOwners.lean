import Collatz.Community.Ledger.Row314DetachedBook

namespace CollatzConjecture.Row314PartialOwners
open ThreeHeightSixGateCertificates (Form value)
open Row314RequestTree (Tree Receipt)
open Row314RequestedPromotion (CheapSix Demand)
open Row314OppositeAnchorSixDonor (miss)
open Row314CarrySix (Edge)
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 80000
set_option maxHeartbeats 140000000
set_option exponentiation.threshold 4096


def roots : List Form := [⟨123919282,63700992⟩,
  ⟨1601921458,1207959552⟩,
  ⟨4593941938,3623878656⟩,
  ⟨6107508658,3057647616⟩,
  ⟨10042519474,6879707136⟩]

def tickets : List Form := [⟨1367268274,1207959552⟩,
  ⟨6767696818,2415919104⟩,
  ⟨8465408434,5804752896⟩,
  ⟨38386101682,19591041024⟩,
  ⟨40276220338,29386561536⟩,
  ⟨44648968114,38654705664⟩,
  ⟨52236464050,38654705664⟩,
  ⟨78480977842,77309411328⟩,
  ⟨297829740466,231928233984⟩,
  ⟨319721233330,309237645312⟩,
  ⟨336620870578,115964116992⟩,
  ⟨760458959794,463856467968⟩,
  ⟨800909089714,463856467968⟩]

def Away (f g : Form) : Prop :=
  f.constant%Nat.gcd g.slope f.slope ≠ g.constant%Nat.gcd g.slope f.slope

instance (f g : Form) : Decidable (Away f g) := by unfold Away; infer_instance

def Allowed (g : Form) : Prop := (∀ f∈roots, Away f g) ∨ g∈tickets
instance (g : Form) : Decidable (Allowed g) := by unfold Allowed; infer_instance

def Image (a : ℕ) : Prop := ∃ f∈roots, ∃ t, a=value f t
def Asked (a : ℕ) : Prop := ∃ g∈tickets, ∃ t, a=value g t

theorem disjoint {f g : Form} {t u : ℕ} (e : Away f g) : value f t≠value g u :=
  miss (w:=t) (t:=u) e

private theorem ask {a} (img : Image a) {g : Form} (ok : Allowed g)
    {u} (meet : a=value g u) : Asked a := by
  rcases ok with clear|possible
  · obtain ⟨f,mem,t,rfl⟩ := img
    exact (disjoint (clear f mem) meet).elim
  exact ⟨g,possible,u,meet⟩

/-- This checks the originating books as well as every successor book. -/
theorem asked {a} (img : Image a) (low : CheapSix a) : Asked a := by
  cases low with
  | own hit =>
    obtain ⟨_,rs,reg,r,mem,t,eqn⟩ := hit
    have ok : ∀ r∈rs, Allowed r.gate.form := by cases reg <;> decide +kernel
    exact ask img (ok r mem) eqn
  | next _ edge _ =>
    obtain ⟨f,gs,reg,g,mem,t,_,eqn⟩ := edge
    have ok : ∀ g∈gs, Allowed g.form := by cases reg <;> decide +kernel
    exact ask img (ok g mem) eqn

theorem old {a} (img : Image a) : Row314TwoFamilyIndependentFootprints.CheapSix a := by
  obtain ⟨f,mem,t,rfl⟩ := img
  right; right
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact .ray0 t (by omega)
  · exact .ray4 t (by omega)
  · exact .ray8 t (by omega)
  · exact .ray9 t (by omega)
  · exact .ray12 t (by omega)

def Fits (f : Form) : Prop :=
  ∃ r ∈ roots, r.constant ≤ f.constant ∧
    f.constant%r.slope=r.constant%r.slope ∧ f.slope%r.slope=0

instance (f : Form) : Decidable (Fits f) := by unfold Fits; infer_instance

theorem image {f : Form} (fits : Fits f) (t : ℕ) : Image (value f t) := by
  obtain ⟨r,mem,le,addr,flat⟩ := fits
  have eq := mod_val f t _ _ addr flat
  have low := le.trans (Nat.le_add_right f.constant (f.slope*t))
  change r.constant ≤ value f t at low
  refine ⟨r,mem,(value f t-r.constant)/r.slope,?_⟩
  have e1 := Nat.mod_add_div (value f t) r.slope
  have e2 := Nat.mod_add_div r.constant r.slope
  have d : r.slope ∣ value f t-r.constant := by
    rw [show value f t-r.constant =
        r.slope*(value f t/r.slope)-r.slope*(r.constant/r.slope) by omega]
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  change value f t=r.constant+r.slope*((value f t-r.constant)/r.slope)
  rw [Nat.mul_div_cancel' d,Nat.add_sub_of_le low]


/-- A simultaneous parameter period that avoids every price request at
offset zero. The general exclusion below does not require this period. -/
abbrev period : ℕ := 131072*6561

def Free (f : Form) (t : ℕ) : Prop := ¬Asked (value f t)

def Test (f : Form) : Prop := ∀ g∈tickets, Away ⟨f.constant,f.slope*period⟩ g
instance (f : Form) : Decidable (Test f) := by unfold Test; infer_instance

theorem stride {f : Form} (test : Test f) (t : ℕ) : Free f (period*t) := by
  rintro ⟨g,mem,u,hit⟩
  apply disjoint (t:=t) (u:=u) (test g mem)
  change f.constant+f.slope*period*t=value g u
  rw [Nat.mul_assoc]
  exact hit

theorem no_price {f : Form} (fits : Fits f) {t} (off : Free f t) :
    ¬CheapSix (value f t) := fun low => off (asked (image fits t) low)

#print axioms asked
#print axioms old
#print axioms image
#print axioms stride
#print axioms no_price
end CollatzConjecture.Row314PartialOwners
