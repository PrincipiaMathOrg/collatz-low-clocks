import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

namespace CollatzConjecture.Row314D22Shield

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Checked)
open Row314ConditionalInterior (Registered Transition)
open Row314TariffBottom (parent)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def d (u : ℕ) := 7446431890 + 26121388032*u
def e (u : ℕ) := 282412824274 + 990677827584*u
def b (u : ℕ) := 528926807602 + 1855425871872*u

def Added (c : ℕ) : Prop := ∃ u, c = d u
def Splus (c : ℕ) : Prop := Shield c ∨ Added c

theorem d_param (u : ℕ) : d u = 5359762 + 11943936*(623+2187*u) := by
  unfold d
  omega

theorem d_parent (u : ℕ) : d u = parent (18610+41472*(623+2187*u)) := by
  unfold parent
  rw [d_param]
  omega

theorem d_phase (u : ℕ) : d u % 576 = 82 :=
  mod_val ⟨7446431890,26121388032⟩ u _ _ (by decide) (by decide)

theorem e_phase (u : ℕ) : e u % 576 = 82 :=
  mod_val ⟨282412824274,990677827584⟩ u _ _ (by decide) (by decide)

theorem interior_of_added {h : ℕ} (hit : Added (parent h)) : Row314JointInterior.Interior h := by
  obtain ⟨u,eq⟩ := hit
  rw [d_parent] at eq
  have he : h = 18610+41472*(623+2187*u) := by
    unfold parent at eq
    omega
  have phase : h % 41472 = 18610 := by rw [he]; omega
  simp [Row314JointInterior.Interior, Row314JointInterior.Part0, phase]

theorem checked_of_added {h : ℕ} (hit : Added (parent h)) : Checked h :=
  Or.inr (Or.inr (Or.inl (interior_of_added hit)))

private theorem unique_book {f : Form} {rs} (registered : Registered f rs)
    {u t : ℕ} (eq : d u = value f t) : rs = Row314JointInterior.b41472_18610 := by
  have flat : (26121388032 : ℕ) % f.slope = 0 := by cases registered <;> decide
  have here : d u % f.slope = 7446431890 % f.slope :=
    mod_val ⟨7446431890,26121388032⟩ u _ _ rfl flat
  have there : d u % f.slope = f.constant % f.slope := by
    rw [eq]
    simp [value]
  have phase := here.symm.trans there
  cases registered <;> first | rfl | (exfalso; exact absurd phase (by decide))

theorem no_transition (u c : ℕ) : ¬ Transition (d u) c := by
  rintro ⟨one,f,rs,registered,r,mem,t,src,dst⟩
  rw [unique_book registered src] at mem
  have book : Row314JointInterior.b41472_18610.all
      (fun r => decide (r.gate.form.constant % 576 ≠ 82 ∧ r.gate.form.slope % 576 = 0)) = true := by decide
  have hc : r.gate.form.constant % 576 ≠ 82 ∧ r.gate.form.slope % 576 = 0 :=
    of_decide_eq_true (List.all_eq_true.mp book r mem)
  have phase := mod_val r.gate.form t 576 (r.gate.form.constant % 576) rfl hc.2
  rw [dst, phase] at one
  exact hc.1 one

theorem closed {x y : ℕ} (hx : Splus x) (step : Transition x y) : Splus y := by
  rcases hx with old | ⟨u,rfl⟩
  · exact Or.inl (.next old step)
  · exact (no_transition u y step).elim

private def dFootGate : Gate := ⟨⟨198802,147456⟩,14,true⟩
private def dWideGate : Gate := ⟨⟨41191570,11943936⟩,14,true⟩
private def eGate : Gate := ⟨⟨20665810,15116544⟩,8,true⟩

theorem d_rebooked (u : ℕ) : Row314RebookedFootprints.Shield (d u) := by
  apply Row314RebookedFootprints.Shield.seed
  apply Or.inr
  apply Or.inl
  refine ⟨d_phase u, ⟨_, .of81_28, dFootGate, List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩, ?_⟩,
    _, .b36, dWideGate, List.mem_iff_getElem.mpr ⟨0, by decide, rfl⟩, 620+2187*u, ?_⟩
  · exact mod_val ⟨7446431890,26121388032⟩ u _ _ (by decide) (by decide)
  · change 7446431890 + 26121388032*u = 41191570 + 11943936*(620+2187*u)
    omega

theorem subset {c : ℕ} (hit : Splus c) : Row314RebookedFootprints.Shield c := by
  rcases hit with old | ⟨u,rfl⟩
  · exact Row314CarrySixShield.subset old
  · exact d_rebooked u

private def eBuyer (u : ℕ) := 20919468466+73383542784*u
private def eTicket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace729_515[0]'(by decide)

theorem e_shield (u : ℕ) : Shield (e u) := by
  have emem : eGate ∈ Row314FootRank.b243_89 :=
    List.mem_iff_getElem.mpr ⟨10, by decide, rfl⟩
  have base : Row314RebookedFootprints.Shield (e u) :=
    .seed (.inl ⟨e_phase u, _, .of243_89, by decide, eGate, emem,
      mod_val ⟨282412824274,990677827584⟩ u _ _ (by decide) (by decide)⟩)
  refine .seed base (Or.inr ⟨eBuyer u, Or.inl ?_, ?_⟩)
  · refine ⟨mod_val ⟨20919468466,73383542784⟩ u _ _ (by decide) (by decide),
      _, .breplace729_515, eTicket, List.getElem_mem (by decide), 2215+7776*u, ?_⟩
    change 20919468466+73383542784*u = 16105906+9437184*(2215+7776*u)
    omega
  · refine ⟨⟨1530802,1119744⟩, _, .b243_89, eGate, emem, 18681+65536*u, ?_, ?_⟩
    · change 20919468466+73383542784*u = 1530802+1119744*(18681+65536*u)
      omega
    · change 282412824274+990677827584*u = 20665810+15116544*(18681+65536*u)
      omega

#print axioms checked_of_added
#print axioms no_transition
#print axioms subset
#print axioms e_shield

end CollatzConjecture.Row314D22Shield
