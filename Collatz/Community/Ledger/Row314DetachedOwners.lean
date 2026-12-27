import Collatz.Community.Ledger.Row314SixthRequests

namespace CollatzConjecture.Row314DetachedOwners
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

/-- Four earlier direct C6 images. Each can have incoming requests. -/
def roots : List Form := [⟨146867122,75497472⟩,⟨363106738,339738624⟩,
  ⟨1601921458,1207959552⟩,⟨4593941938,3623878656⟩]

/-- Only these eleven ticket forms can meet the four images. -/
def tickets : List Form := [⟨66604318655410,23776267862016⟩,⟨486605746,339738624⟩,
  ⟨599851954,339738624⟩,⟨524354482,339738624⟩,⟨637600690,339738624⟩,
  ⟨138847519666,88159684608⟩,⟨214471090,191102976⟩,⟨278172082,191102976⟩,
  ⟨8465408434,5804752896⟩,⟨40276220338,29386561536⟩,⟨38386101682,19591041024⟩]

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

theorem priced {a} (request : Asked a) : CheapSix a := by
  obtain ⟨g,mem,t,rfl⟩ := request
  have addr : ∀ h∈tickets, h.constant%4608=946 ∧ h.slope%4608=0 := by decide +kernel
  refine .own ⟨mod_val g t _ _ (addr g mem).1 (addr g mem).2,?_⟩
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,.breplace729_584,Row314IndependentOwnOne.replace729_584[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_315,Row314IndependentOwnOne.replace729_315[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_558,Row314IndependentOwnOne.replace729_558[12]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_396,Row314IndependentOwnOne.replace729_396[9]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_639,Row314IndependentOwnOne.replace729_639[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_419,Row314IndependentOwnOne.replace729_419[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_89,Row314IndependentOwnOne.replace729_89[7]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_332,Row314IndependentOwnOne.replace729_332[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_334,Row314IndependentOwnOne.replace729_334[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace729_270,Row314IndependentOwnOne.replace729_270[1]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩
  · exact ⟨_,.breplace2187_2098,Row314IndependentOwnOne.replace2187_2098[6]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),t,rfl⟩

theorem iff_asked {a} (img : Image a) : CheapSix a ↔ Asked a :=
  ⟨asked img,priced⟩

theorem old {a} (img : Image a) : Row314TwoFamilyIndependentFootprints.CheapSix a := by
  obtain ⟨f,mem,t,rfl⟩ := img
  right; right
  simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact .ray1 t (by omega)
  · exact .ray2 t (by omega)
  · exact .ray4 t (by omega)
  · exact .ray8 t (by omega)

def Fits (f : Form) : Prop :=
  ∃ r ∈ roots, r.constant ≤ f.constant ∧
    f.constant%r.slope=r.constant%r.slope ∧ f.slope%r.slope=0

def Clear (f : Form) : Prop := Fits f ∧ ∀ g∈tickets, Away f g
instance (f : Form) : Decidable (Clear f) := by unfold Clear Fits; infer_instance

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

theorem no_price {f : Form} (ok : Clear f) (t : ℕ) : ¬CheapSix (value f t) := by
  intro low
  obtain ⟨g,mem,u,h⟩ := asked (image ok.1 t) low
  exact disjoint (ok.2 g mem) h

theorem unpaid {a} (img : Image a) (off : ¬Asked a) : ¬CheapSix a :=
  fun low => off (asked img low)

#print axioms iff_asked
#print axioms old
#print axioms image
#print axioms no_price
end CollatzConjecture.Row314DetachedOwners
