import Collatz.Community.Ledger.Row314MiddleCrossed2533
import Collatz.Community.Ledger.RebookedCrossedCuts

namespace CollatzConjecture.CrossedShieldExclusion
open ThreeHeightSixGateCertificates
open Original54Crossed (D)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open RebookedCrossedCuts (separated excludes)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private abbrev d25 := 14359832258194
private abbrev h25 := 126806761930752
private abbrev d33 := 45897097428370
private abbrev h33 := 95105071448064
private abbrev s25 := 8077405645234
private abbrev k25 := 71328803586048
private abbrev s33 := 5737137178546
private abbrev k33 := 11888133931008

private def apart (a h : ℕ) (g : Form) := separated a h g.constant g.slope
private instance (a h : ℕ) (g : Form) : Decidable (apart a h g) := inferInstanceAs (Decidable (separated a h g.constant g.slope))

private theorem miss {a h : ℕ} {g : Form} (ok : apart a h g) (q t : ℕ) :
    a+h*q ≠ value g t := by
  intro eq
  apply excludes ok q
  rw [eq]
  simp [value]

private theorem rawMiss {a h q c s t : ℕ} (eq : c+s*t = a+h*q)
    (ok : separated a h c s) : False :=
  miss (g := ⟨c,s⟩) ok q t eq.symm

private def SourcesClear (g : Form) := decide (apart s25 k25 g ∧ apart s33 k33 g)
private def TargetsClear (g : Form) := decide (apart d25 h25 g ∧ apart d33 h33 g)
private def gateOK (f g : Form) := decide (
  (apart d25 h25 g ∨ (f.constant=544690 ∧ f.slope=373248 ∧
    g.constant=968338 ∧ g.slope=663552)) ∧
  (apart d33 h33 g ∨ (f.constant=5622706 ∧ f.slope=3359232 ∧
    g.constant=44981650 ∧ g.slope=26873856)))

private theorem bookTest {f gs} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => SourcesClear g.form && gateOK f g.form) = true := by
  cases reg <;> decide +kernel

private theorem ticketsTest {rs} (reg : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => SourcesClear r.gate.form) = true := by
  cases reg <;> decide +kernel

private theorem interiorTest {f rs} (reg : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => TargetsClear r.gate.form) = true := by
  cases reg <;> decide +kernel

private def Source (b : ℕ) := (∃ q, b=s25+k25*q) ∨ ∃ q, b=s33+k33*q
private def Target (b : ℕ) := (∃ q, b=d25+h25*q) ∨ ∃ q, b=d33+h33*q

private theorem noSource {g : Form} (ok : SourcesClear g = true) (t : ℕ) :
    ¬Source (value g t) := by
  obtain ⟨a,b⟩ := of_decide_eq_true ok
  rintro (⟨q,h⟩ | ⟨q,h⟩)
  · exact miss a q t h.symm
  · exact miss b q t h.symm

private theorem noCheap {b : ℕ} (cheap : CheapSix b) : ¬Source b := by
  rcases cheap with ⟨_,rs,reg,r,mem,t,rfl⟩ | ⟨_,a,f,gs,reg,g,mem,t,_,rfl⟩ | image
  · exact noSource (List.all_eq_true.mp (ticketsTest reg) r mem) t
  · exact noSource (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (bookTest reg) g mem)).1 t
  · intro src
    rcases src with ⟨q,h⟩ | ⟨q,h⟩ <;> cases image <;> exact rawMiss h (by decide +kernel)

private theorem noDirect {b : ℕ} (h : Row314RepriceLower.DirectImages b) : ¬Target b := by
  rintro (⟨q,eq⟩ | ⟨q,eq⟩) <;> cases h <;> exact rawMiss eq (by decide +kernel)

private theorem edgeSource {b c : ℕ} (edge : Row314CarrySix.Edge b c) (tar : Target c) : Source b := by
  obtain ⟨f,gs,reg,g,mem,t,rfl,rfl⟩ := edge
  obtain ⟨a,b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (bookTest reg) g mem)).2
  rcases tar with ⟨q,h⟩ | ⟨q,h⟩
  · rcases a with sep | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · apply Or.inl
      refine ⟨q,?_⟩
      simp only [value,gc,gs',d25,h25] at h
      simp only [value,fc,fs,s25,k25]
      omega
  · rcases b with sep | ⟨fc,fs,gc,gs'⟩
    · exact False.elim (miss sep q t h.symm)
    · apply Or.inr
      refine ⟨q,?_⟩
      simp only [value,gc,gs',d33,h33] at h
      simp only [value,fc,fs,s33,k33]
      omega

private theorem noInterior {b c : ℕ} (edge : Row314ConditionalInterior.Transition b c) : ¬Target c := by
  obtain ⟨_,f,rs,reg,r,mem,t,_,rfl⟩ := edge
  obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp (interiorTest reg) r mem)
  rintro (⟨q,h⟩ | ⟨q,h⟩)
  · exact miss a q t h.symm
  · exact miss b q t h.symm

private theorem clear {c : ℕ} (h : Shield c) : ¬Target c := by
  cases h with
  | seed _ via =>
    rcases via with direct | ⟨b,cheap,edge⟩
    · exact noDirect direct
    · exact fun tar => noCheap cheap (edgeSource edge tar)
  | next _ edge => exact noInterior edge

theorem cell25 (q : ℕ) : ¬Shield (D 25 q) :=
  fun h => clear h (Or.inl ⟨q,rfl⟩)

theorem cell33 (q : ℕ) : ¬Shield (D 33 q) :=
  fun h => clear h (Or.inr ⟨q,rfl⟩)

end CollatzConjecture.CrossedShieldExclusion
