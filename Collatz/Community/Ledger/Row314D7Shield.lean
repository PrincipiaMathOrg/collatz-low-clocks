import Collatz.Community.Ledger.Row314D22Shield
import Collatz.Community.Ledger.TwoHelperLedgerCuts

namespace CollatzConjecture.Row314D7Shield

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TariffBottom (parent)
open Row314TwoFamilyIndependentFootprints (Shield Checked)
open Row314ConditionalInterior (Registered Transition)
open RebookedCrossedCuts (separated)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

def d (u : ℕ) := 102680722+63700992*u
def e (u : ℕ) := 57757906+35831808*u

def Added (b : ℕ) : Prop := Row314D22Shield.Added b ∨ ∃ u, b=d u ∨ b=e u
def Splus (b : ℕ) : Prop := Shield b ∨ Added b

theorem d_phase (u : ℕ) : d u%576=82 :=
  mod_val ⟨102680722,63700992⟩ u _ _ (by decide) (by decide)

theorem e_phase (u : ℕ) : e u%576=82 :=
  mod_val ⟨57757906,35831808⟩ u _ _ (by decide) (by decide)

theorem added_phase {b : ℕ} (hit : Added b) : b%576=82 := by
  rcases hit with ⟨u,rfl⟩|⟨u,rfl|rfl⟩
  · exact Row314D22Shield.d_phase u
  · exact d_phase u
  · exact e_phase u

theorem added_iff {b : ℕ} :
    Added b ↔ Row314D22Shield.Added b ∨
      ∃ t, t%256=156 ∧ 412≤t ∧ (b=161938+248832*t ∨ b=91090+139968*t) := by
  constructor
  · rintro (old|⟨u,hd|he⟩)
    · exact Or.inl old
    · refine Or.inr ⟨412+256*u, by omega, by omega, Or.inl ?_⟩
      unfold d at hd
      omega
    · refine Or.inr ⟨412+256*u, by omega, by omega, Or.inr ?_⟩
      unfold e at he
      omega
  · rintro (old|⟨t,rem,big,hd|he⟩)
    · exact Or.inl old
    · have tEq : t=412+256*((t-412)/256) := by omega
      refine Or.inr ⟨(t-412)/256,Or.inl ?_⟩
      unfold d
      omega
    · have tEq : t=412+256*((t-412)/256) := by omega
      refine Or.inr ⟨(t-412)/256,Or.inr ?_⟩
      unfold e
      omega

theorem interior_of_added {h : ℕ} (hit : Added (parent h)) : Row314JointInterior.Interior h := by
  rcases hit with old|⟨u,hd|he⟩
  · exact Row314D22Shield.interior_of_added old
  · unfold parent d at hd
    have phase : h%13824=10930 := by omega
    simp [Row314JointInterior.Interior, Row314JointInterior.Part0, phase]
  · unfold parent e at he
    have phase : h%41472=34660 := by omega
    simp [Row314JointInterior.Interior, Row314JointInterior.Part1, phase]

theorem checked_of_added {h : ℕ} (hit : Added (parent h)) : Checked h :=
  Or.inr (Or.inr (Or.inl (interior_of_added hit)))

private theorem d_book {f : Form} {rs} (reg : Registered f rs) {u t : ℕ}
    (src : d u = value f t) : rs = Row314JointInterior.b13824_10930 := by
  have split : separated 102680722 63700992 f.constant f.slope ∨ rs = Row314JointInterior.b13824_10930 := by
    cases reg <;> first | exact Or.inr rfl | exact Or.inl (by decide +kernel)
  exact split.resolve_left (fun off => TwoHelperLedgerCuts.different off u t src)

private theorem d_source {f : Form} {rs} (reg : Registered f rs) {u t : ℕ}
    (src : d u = value f t) : f = ⟨11110546,3981312⟩ := by
  have split : separated 102680722 63700992 f.constant f.slope ∨ f = ⟨11110546,3981312⟩ := by
    cases reg <;> first | exact Or.inr rfl | exact Or.inl (by decide +kernel)
  exact split.resolve_left (fun off => TwoHelperLedgerCuts.different off u t src)

private theorem e_book {f : Form} {rs} (reg : Registered f rs) {u t : ℕ}
    (src : e u = value f t) : rs = Row314JointInterior.b41472_34660 := by
  have split : separated 57757906 35831808 f.constant f.slope ∨ rs = Row314JointInterior.b41472_34660 := by
    cases reg <;> first | exact Or.inr rfl | exact Or.inl (by decide +kernel)
  exact split.resolve_left (fun off => TwoHelperLedgerCuts.different off u t src)

theorem d_transition {u b : ℕ} (hit : Transition (d u) b) : b=e u := by
  obtain ⟨one,f,rs,reg,r,mem,t,src,dst⟩ := hit
  rw [d_book reg src] at mem
  have fEq := d_source reg src
  have tEq : t=23+16*u := by rw [fEq] at src; change 102680722+63700992*u=11110546+3981312*t at src; omega
  have test : Row314JointInterior.b13824_10930.all
      (fun r => decide (r.gate.form = (⟨6249682,2239488⟩ : Form) ∨
        (r.gate.form.constant%576≠82 ∧ r.gate.form.slope%576=0))) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp test r mem) with exactForm|⟨off,flat⟩
  · rw [exactForm,tEq] at dst
    change b=6249682+2239488*(23+16*u) at dst
    unfold e
    omega
  · rw [dst,mod_val r.gate.form t 576 _ rfl flat] at one
    exact (off one).elim

theorem e_terminal (u b : ℕ) : ¬Transition (e u) b := by
  rintro ⟨one,f,rs,reg,r,mem,t,src,dst⟩
  rw [e_book reg src] at mem
  have test : Row314JointInterior.b41472_34660.all
      (fun r => decide (r.gate.form.constant%576≠82 ∧ r.gate.form.slope%576=0)) = true := by decide +kernel
  obtain ⟨off,flat⟩ := of_decide_eq_true (List.all_eq_true.mp test r mem)
  rw [dst,mod_val r.gate.form t 576 _ rfl flat] at one
  exact off one

theorem closed {x y : ℕ} (hx : Splus x) (step : Transition x y) : Splus y := by
  rcases hx with old|⟨u,rfl⟩|⟨u,rfl|rfl⟩
  · exact Or.inl (.next old step)
  · exact (Row314D22Shield.no_transition u y step).elim
  · exact Or.inr (Or.inr ⟨u,Or.inr (d_transition step)⟩)
  · exact (e_terminal u y step).elim

private theorem d_foot (u : ℕ) : Row314FootRank.Foot (d u) := by
  let gate : Gate := ⟨⟨198802,147456⟩,14,true⟩
  exact ⟨_, .of81_28, gate, List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩,
    mod_val ⟨102680722,63700992⟩ u _ _ (by decide +kernel) (by decide)⟩

private theorem e_foot (u : ℕ) : Row314FootRank.Foot (e u) := by
  let gate : Gate := ⟨⟨111826,82944⟩,10,false⟩
  exact ⟨_, .of81_28, gate, List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩,
    mod_val ⟨57757906,35831808⟩ u _ _ (by decide +kernel) (by decide)⟩

private theorem from_book (u : ℕ) {gs : List Gate} (book : Row314WideSix.Chosen gs)
    {gD gE : Gate} (hd : gD∈gs) (he : gE∈gs) (t : ℕ)
    (dEq : d u=value gD.form t) (eEq : e u=value gE.form t) :
    Row314RebookedFootprints.Shield (d u) ∧ Row314RebookedFootprints.Shield (e u) :=
  ⟨.seed (.inr (.inl ⟨d_phase u,d_foot u,gs,book,gD,hd,t,dEq⟩)),
   .seed (.inr (.inl ⟨e_phase u,e_foot u,gs,book,gE,he,t,eEq⟩))⟩

theorem rebooked_pair (u : ℕ) :
    Row314RebookedFootprints.Shield (d u) ∧ Row314RebookedFootprints.Shield (e u) := by
  have cases : u%3=0 ∨ u%3=1 ∨ u%3=2 := by omega
  rcases cases with h|h|h
  · apply from_book u Row314WideSix.Chosen.b48
      (gD:=⟨⟨42961042,11943936⟩,14,true⟩) (gE:=⟨⟨24165586,6718464⟩,10,false⟩)
      (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩)
      (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩) (5+16*(u/3))
    · change 102680722+63700992*u=42961042+11943936*(5+16*(u/3))
      omega
    · change 57757906+35831808*u=24165586+6718464*(5+16*(u/3))
      omega
  · apply from_book u Row314WideSix.Chosen.b75
      (gD:=⟨⟨46942354,11943936⟩,14,true⟩) (gE:=⟨⟨26405074,6718464⟩,10,false⟩)
      (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩)
      (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩) (10+16*(u/3))
    · change 102680722+63700992*u=46942354+11943936*(10+16*(u/3))
      omega
    · change 57757906+35831808*u=26405074+6718464*(10+16*(u/3))
      omega
  · apply from_book u Row314WideSix.Chosen.b21
      (gD:=⟨⟨38979730,11943936⟩,14,true⟩) (gE:=⟨⟨21926098,6718464⟩,10,false⟩)
      (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩)
      (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩) (16+16*(u/3))
    · change 102680722+63700992*u=38979730+11943936*(16+16*(u/3))
      omega
    · change 57757906+35831808*u=21926098+6718464*(16+16*(u/3))
      omega

theorem subset {x : ℕ} (hx : Splus x) : Row314RebookedFootprints.Shield x := by
  rcases hx with old|⟨u,rfl⟩|⟨u,rfl|rfl⟩
  · exact Row314CarrySixShield.subset old
  · exact Row314D22Shield.d_rebooked u
  · exact (rebooked_pair u).1
  · exact (rebooked_pair u).2

#print axioms added_iff
#print axioms closed
#print axioms checked_of_added
#print axioms subset
end CollatzConjecture.Row314D7Shield
