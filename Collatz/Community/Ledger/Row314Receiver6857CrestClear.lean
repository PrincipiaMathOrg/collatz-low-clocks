import Collatz.Community.Ledger.Row314Receiver6857Helpers

namespace CollatzConjecture.Row314Receiver6857CrestClear
open ThreeHeightSixGateCertificates (Form Gate value)
open private apart apart_sound from Collatz.Community.Ledger.Row314Receiver6857Helpers
def parentForm : Form := ⟨951346,4478976⟩
def prefixes : List (ℕ×ℕ) :=
  [(9,32),(1,32),(25,64),(49,64),(57,128),(81,128),(17,256),(249,256),
   (88,512),(121,512),(216,512),(401,512),(145,1024),(889,1024),(1681,2048),
   (1401,2048),(657,4096),(377,4096),(6801,8192),(10897,16384),(19089,32768),(2705,65536)]
def Whole (t : ℕ) : Prop := ∃p∈prefixes, ∃j,t=p.1+p.2*j
def extend (f : Form) (p : ℕ×ℕ) : Form := ⟨f.constant+f.slope*p.1,f.slope*p.2⟩
theorem extended (f : Form) (p : ℕ×ℕ) (j : ℕ) : value (extend f p) j=value f (p.1+p.2*j) := by
  unfold extend value; dsimp only; ring
def ok (g : Form) : Bool := apart parentForm g ||
  prefixes.all fun p => apart (extend parentForm p) g
theorem miss {g : Form} (valid : ok g=true) {t : ℕ} (hit : Whole t) :
    ¬ Nat.ModEq g.slope (value parentForm t) g.constant := by
  rcases Bool.or_eq_true_iff.mp valid with broad|fine
  · exact apart_sound broad t
  obtain ⟨p,mem,j,rfl⟩:=hit
  rw [←extended]
  exact apart_sound (List.all_eq_true.mp fine _ mem) j

theorem no_value {g : Form} (valid : ok g=true) {t : ℕ} (hit : Whole t) (j : ℕ) :
    value parentForm t≠value g j := by
  intro eqn;apply miss valid hit
  rw [eqn]; simp [Nat.ModEq,value,Nat.add_mod]

theorem prefixes_safe {t : ℕ} (hit : Whole t) : t%512≠448 ∧ t%512≠208 := by
  obtain ⟨p,mem,j,rfl⟩:=hit
  simp [prefixes] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  all_goals subst p; dsimp only; constructor <;> omega

set_option maxRecDepth 120000
set_option maxHeartbeats 240000000
theorem foot_books {gs : List Gate} (tag : Row314FootRank.CompanionBook gs) :
    gs.all (fun g => ok g.form)=true := by cases tag <;> decide +kernel
theorem nofoot {t : ℕ} (hit : Whole t) : ¬Row314FootRank.Foot (value parentForm t) := by
  rintro ⟨gs,tag,g,mem,addr⟩
  exact miss (List.all_eq_true.mp (foot_books tag) g mem) hit addr
#print axioms nofoot
end CollatzConjecture.Row314Receiver6857CrestClear
