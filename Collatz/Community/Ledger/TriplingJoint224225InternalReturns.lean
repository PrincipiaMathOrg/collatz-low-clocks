import Collatz.Community.Ledger.TriplingJoint224225Seven

namespace CollatzConjecture.TriplingJoint224225InternalReturns
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem descent_of_cover {t : NCover} {a s : ℕ}
    (checked : gSafe TriplingJoint224225Seven.marks 38 38 t a s = true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) (k : ℕ)
    (budget : 38*(a+s*k) ≤ TriplingJoint224225Seven.rank B) :
    ∃ y, 0<y ∧ y<a+s*k ∧ (P (a+s*k) ↔ P y) := by
  obtain ⟨y,pos,lt,lab⟩ := gSafe_sound hp (prices TriplingJoint224225Seven.marks)
    below t a s k checked budget
  exact ⟨y,pos,by omega,lab⟩

def cover49695 : NCover := (.two (.two (.fork (digits "") (digits "") (digits "OOOOOOHHHOHHI")) (.two (.fork (digits "OOOOOHOHOHOODDDDIDDDIRH") (digits "IOOHHHOHH") (digits "IDDDIDIDROOHOHHOHHHHI")) (.two (.fork (digits "") (digits "") (digits "OOOOOOHHHOHOHH")) (.two (.two (.fork (digits "") (digits "") (digits "OOOOOOHHHOHOHOHH")) (.two (.word (digits "OOOOOHOHOHOHOHOH")) (.fork (digits "") (digits "") (digits "OOOOOOHHHOHOHODDIDGIDDIDIIDIRHOHHHHOH")))) (.fork (digits "") (digits "") (digits "OOOOOOHHHOHOHODDIDGIDDIDIIDIRHOHHHHOH")))))) (.two (.word (digits "ODGOHHOHHOOOHHIDIIDDIDIIDIR")) (.two (.two (.word (digits "ODGOHHIDIIGHOHOOOHHIDIIOOHOOHHIDIOHOOHHIDIODDIDIIDIDDDIDIIDIRHOHHH")) (.two (.two (.word (digits "OOOOOHOHOOOOOHHIDIIIIODGOHHIDIIDIDIDIIDIDDIIDIRHOHH")) (.two (.two (.two (.word (digits "ODGOHHIDHOOHHIDIOHOOOOHOOHHIDIOHOHOHODDIIODDIDIIDIOHODDIIDDIIDIIDIDDIIDIDROOHODDIRHOOOHHHHHH")) (.word (digits "ODGOHHOHHOOOHOOHHHOHH"))) (.word (digits "ODGOHHIDIIGHOHOOOHHOHHOHOHOHHI"))) (.word (digits "ODGOHHOHHOOOHOOHHHH")))) (.word (digits "ODGOHHIDHOOHHIDIOHOOOOHODDIIIIIODGOHHOHHHHHHI")))) (.two (.two (.two (.fork (digits "OOOOOHOHOOOHOHHIDH") (digits "") (digits "DIODDIDIDIRHI")) (.word (digits "OOOOOHOHOOOHOHODDIDDIDIDDDIRHORHI"))) (.word (digits "ODGOHHIDIIGHOHOOOHHIDIIOOHOOHHIDIOHOOOHHIDIIODDIDIIDIDDDIDIIDIRHOHHH"))) (.fork (digits "OOOOOHOHOOOHHIDIIOOH") (digits "") (digits "ODDIDIDIRHI"))))))

theorem checked49695 : gSafe TriplingJoint224225Seven.marks 38 38 cover49695 49695 124416 = true := by
  decide +kernel

theorem descent49695 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) (k : ℕ)
    (budget : 38*(49695+124416*k) ≤ TriplingJoint224225Seven.rank B) :
    ∃ y, 0<y ∧ y<49695+124416*k ∧ (P (49695+124416*k) ↔ P y) :=
  descent_of_cover checked49695 hp below k budget

def cover24703 : NCover := (.two (.two (.two (.fork (digits "O") (digits "") (digits "DGOHHOHOOHHOOHHHHI")) (.two (.fork (digits "") (digits "") (digits "OOOOOOOOHHHHHOHH")) (.two (.fork (digits "O") (digits "") (digits "DGOHHOHOOHHOOHHIDR")) (.word (digits "OOOOOOOHOHHHOHOH"))))) (.fork (digits "") (digits "") (digits "OOOOOOOOHHHHHH"))) (.two (.two (.word (digits "OOOOOOOHOHGOHHIDIIDDDIIDIIDIDDIIIRHHH")) (.two (.word (digits "OOOOOOOHOHGOHHIDIIDDDIIDIIDIDDIIIRHHH")) (.word (digits "OOOOOOOHOHHIDHOOOHHIDIIDIDIOHODDIIOODDDDIDIIDIDIDROOHOHOOOOHODDIIIRHHHII")))) (.two (.two (.two (.two (.two (.two (.two (.word (digits "OOOOOOOHOHHOHOOHOOHHIDDDDDIDDIIDIRHOHHH")) (.word (digits "OOOOOOOHODDIIIIIIIIODGOHHIDHOOHOOHHOOHOHOOOOHODDIIIRHH"))) (.two (.two (.word (digits "OOOOOOOHODDIIIIIIIIODGOHHIDIIGHOHOOOOHOHOOHOOHHIDIOHOHHIDHOOOHHIDIIDDDIDIIDDDIDDIIIRHHHII")) (.word (digits "OOOOOOOHODDIIIIIIIIODGOHHIDIIGHOHOOOOHOHOOHOOHHHGOHHIDIIDIDIIDIRHOHHH"))) (.word (digits "OOOOOOOHODDIIIIIIIIODGOHHIDIIGHOHOOOOHOHOOHOOHHHGOHHIDIIDIDIIDIRHOHHH")))) (.two (.word (digits "OOOOOOOHODDIIIIIIIIODGOHHIDIIGHOHOOOOHOHOOHOOHHHHHHIII")) (.word (digits "OOOOOOOHOHHIDHOOHOOHOHHI")))) (.word (digits "OOOOOOOHOHHIDHOOHOOHHI"))) (.two (.two (.two (.word (digits "OOOOOOOHODDIIIIIIDDDGOOOHHOOHHOHOHHOHOHHHHIDDIDIIDGOHHIDIIDDDIDDIIIRHHHII")) (.word (digits "OOOOOOOHOHHIDHOOHOOOHODDIIIIODGOHHIDHOOOHHIDIIODDIDDDIDIIIDIRHOHHOOHOHHHH"))) (.fork (digits "OOOOOOOHOHHIDHOOHOOOHHIDIIODDIDI") (digits "HH") (digits "DDDIIDIIDIDDIIIRHHH"))) (.two (.word (digits "OOOOOOOHODDIIIIIIIDGOHHIDIIGHOHOOOOHOHOOHOOHHOHHIDDDIDIIDIRHOHHH")) (.two (.fork (digits "OOOOOOOHOHHIDHOOHOOOOHHIDIIIODDIDI") (digits "HH") (digits "DDDIIDIIDIDDIIIRHHH")) (.word (digits "OOOOOOOHOHHIDHOOHOOOOHODDIIIIIODGOHHIDHOOHHIDIODDIDDDIDIIIDIRHOHHOOHOHHHH")))))) (.two (.word (digits "OOOOOOOHOHHOR")) (.word (digits "OOOOOOOHOHHOHOHH")))) (.word (digits "OOOOOOOHOHHIDHOOHHI")))))

theorem checked24703 : gSafe TriplingJoint224225Seven.marks 38 38 cover24703 24703 165888 = true := by
  decide +kernel

theorem descent24703 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) (k : ℕ)
    (budget : 38*(24703+165888*k) ≤ TriplingJoint224225Seven.rank B) :
    ∃ y, 0<y ∧ y<24703+165888*k ∧ (P (24703+165888*k) ↔ P y) :=
  descent_of_cover checked24703 hp below k budget

#print axioms checked49695
#print axioms descent49695
#print axioms checked24703
#print axioms descent24703
end CollatzConjecture.TriplingJoint224225InternalReturns
