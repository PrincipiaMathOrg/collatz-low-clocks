import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314GraphModularAvoid

/-! Necessary physical caller phases for the exceptional Shield-slot terminals.
Each class is excluded even from the larger, unlocalized donor catalog.
The two remaining images have a different residue modulo 9216. -/
namespace CollatzConjecture.Row314ExceptionalOwnerExclusion
open ThreeHeightSixGateCertificates (Gate)
open Row314GraphModularAvoid (Ray In disjoint)
open Row314TwoFamilyIndependentPointed (Keep)
set_option maxHeartbeats 35000000
set_option maxRecDepth 50000

def phases : List Ray :=
  [(3038770,7077888), (98866,75497472), (21738034,37748736), (9148978,9437184)]

def Blocked (b : ℕ) : Prop := ∃ r ∈ phases, In r b

private def clearGate (g : Gate) : Bool :=
  phases.all (disjoint g.form.constant g.form.slope)

private theorem incompatible {b : ℕ} {g : Gate} (blocked : Blocked b)
    (ok : clearGate g = true)
    (eq : b % g.form.slope = g.form.constant % g.form.slope) : False := by
  obtain ⟨r,mem,h⟩ := blocked
  have test := List.all_eq_true.mp ok r mem
  have a : Nat.ModEq g.form.slope b g.form.constant := eq
  have t : Nat.ModEq r.2 b r.1 := h
  exact (of_decide_eq_true test)
    ((a.of_dvd (Nat.gcd_dvd_right r.2 g.form.slope)).symm.trans
      (t.of_dvd (Nat.gcd_dvd_left r.2 g.form.slope)))

private theorem footCheck {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem cheapCheck {gs : List Gate} (book : Row314JointCheap.Known gs) :
    gs.all clearGate = true := by
  cases book <;> decide +kernel

private theorem interiorCheck {rs : List Row314FootInterior.Receipt}
    (path : Row314JointInterior.PathData rs) :
    rs.all (fun r => clearGate r.gate) = true := by
  cases path <;> decide +kernel

theorem off_foot {b : ℕ} (blocked : Blocked b) : ¬ Row314FootRank.Foot b := by
  rintro ⟨gs,book,g,mem,eq⟩
  exact incompatible blocked (List.all_eq_true.mp (footCheck book) g mem) eq

theorem off_low {b : ℕ} (blocked : Blocked b) : ¬ Row314LocalizedFootprints.LowDonors b := by
  intro hit
  rcases Row314LocalizedFootprints.lowDonors_subset hit with
    ⟨gs,book,g,mem,eq⟩ | ⟨rs,path,r,mem,eq⟩
  · exact incompatible blocked (List.all_eq_true.mp (cheapCheck book) g mem) eq
  · exact incompatible (g := r.gate) blocked (List.all_eq_true.mp (interiorCheck path) r mem) eq

theorem phase {b : ℕ} (blocked : Blocked b) : b % 9216 = 6706 := by
  obtain ⟨r,mem,h⟩ := blocked
  simp only [phases,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> dsimp only [In] at h <;> omega

theorem not_keep {b : ℕ} (blocked : Blocked b) : ¬ Keep b := by
  have idx := phase blocked
  rintro ((foot | low | dead) | ⟨t,eq,_⟩ | ⟨t,eq,_⟩)
  · exact off_foot blocked foot
  · exact off_low blocked low
  · exact dead
  · change b = 82 + 288 * (127 + 288 * t) at eq
    omega
  · change b = 82 + 288 * (1007 + 1728 * t) at eq
    omega

#print axioms not_keep
end CollatzConjecture.Row314ExceptionalOwnerExclusion
