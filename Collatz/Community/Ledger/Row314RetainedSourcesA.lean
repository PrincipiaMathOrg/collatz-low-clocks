import Collatz.Community.Ledger.Row314P2ShieldFree

/-!
Companion-six sources of the edges into the retained partners `A_t = 65170+147456*t` of the
25 Floor Kept classes (`Row314MiddleFloorFive.FloorClass`), part A: on each source progression
below, no `SixDonor` ticket (705 Used lists), no `Row314CarrySix.Book` gate and no `SixImages` ray
lands, so the source is never `CheapSix`.  Checked by `decide +kernel` with
`Row314P2ShieldFree.avoids_sound`.
-/

namespace CollatzConjecture.Row314RetainedSourcesA
open ThreeHeightSixGateCertificates
open Row314JointOwnOne Row314IndependentOwnOne Row314FootOne
open Row314P2ShieldFree (avoids avoids_sound)
set_option maxRecDepth 400000
set_option maxHeartbeats 0

/-- Source progressions (classes 0, 1, 2, 3, 4, 5, 6, 7, 8). -/
def sources : List (ℕ × ℕ) := [(824184461746,112717121716224),(35305485248522674,64925062108545024),(6070408665026482,21641687369515008),(3751029683026354,4809263859892224),(22666768767218098,97387593162817536),(44409659398010290,115422332637413376),(57960447549877348786,66483263599150104576),(331076939163269554,4924686192529637376),(6196924847880392626,22161087866383368192)]
def sixRays : List (ℕ × ℕ) := [(123919282,63700992),(146867122,75497472),(363106738,339738624),(610846642,362797056),(1601921458,1207959552),(2316852658,1811939328),(3604323250,2717908992),(3672876466,2717908992),(4593941938,3623878656),(6107508658,3057647616),(6436764082,4831838208),(7422300082,5804752896),(10042519474,6879707136),(14119604146,9663676416)]

def clean (a s' : ℕ) : Bool := sources.all (fun q => avoids q.1 q.2 a s')

private theorem book_ok {f : Form} {gs : List Gate} (h : Row314CarrySix.Book f gs) :
    gs.all (fun g => clean g.form.constant g.form.slope) = true := by
  cases h <;> decide +kernel

private theorem used_ok {rs : List Ticket} (h : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => clean r.gate.form.constant r.gate.form.slope) = true := by
  cases h <;> decide +kernel

private theorem six_ok : sixRays.all (fun p => clean p.1 p.2) = true := by
  decide +kernel

private theorem six_mem {x : ℕ} (h : Row314TwoFamilyLower.SixImages x) :
    ∃ a s, (a,s) ∈ sixRays ∧ ∃ t, x = a+s*t := by
  cases h <;> exact ⟨_,_,by decide +kernel,_,rfl⟩

private theorem clean_sound {a s' : ℕ} (h : clean a s' = true) {c s : ℕ} (mem : (c,s) ∈ sources)
    (k t : ℕ) : c+s*k ≠ a+s'*t :=
  avoids_sound (List.all_eq_true.1 h (c,s) mem) k t

/-- A point on one of these source progressions is never CheapSix. -/
theorem source_clean {c s : ℕ} (mem : (c,s) ∈ sources) (k : ℕ) :
    ¬Row314TwoFamilyIndependentFootprints.CheapSix (c+s*k) := by
  rintro (⟨_,rs,used,r,mr,t,e⟩ | ⟨_,a,f,gs,book,g,mg,t',_,e⟩ | six)
  · exact clean_sound (List.all_eq_true.1 (used_ok used) r mr) mem k t e
  · exact clean_sound (List.all_eq_true.1 (book_ok book) g mg) mem k t' e
  · obtain ⟨a,s',ms,t,e⟩ := six_mem six
    exact clean_sound (List.all_eq_true.1 six_ok (a,s') ms) mem k t e

#print axioms source_clean
end CollatzConjecture.Row314RetainedSourcesA
