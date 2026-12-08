import Collatz.Community.Ledger.TriplingUpperClockWordRows

/-!
# Upper clocks 8, 9, 10, 11: 50 whole profiles, every cofactor

Rows (clock, depth, exponent) closed by `TriplingUpperClockWordRows.row_sound`: a checked
word, tower fork or small residue tree from the odd cofactor v of the upper halving run, and
one from the cofactor u (empty from depth six). No residue guard remains on these rows.
Rows per clock: 8: 6, 9: 13, 10: 15, 11: 16. Not covered: the rows with v > B (deep rows) and a few shallow rows.
-/
namespace CollatzConjecture.TriplingClocksEightToElevenWordRows
open TriplingTowerForkRoute TriplingUpperClockWordRows

private def rows : List Row := [
  ⟨8,4,6,1129,5,.word "ODDDDIDIDIRHOHOOHHHHI",.word "OHOOOOHHIDIII"⟩,
  ⟨8,5,7,3107,3,(.two (.two (.two (.three (.word "IDDDIRHOR") (.word "IDDDIRHOR") (.word "IDDDIRDIDIIDDGOOHOHHORHHHH")) (.three (.word "IDDDIRDIDIIDDGOOHOHHORHHHH") (.word "IDDDIRHOR") (.word "IDDDIRHOR"))) (.fork "IDDDIRHOOHOOHHI" "" "OODDDDDDIRHORH")) (.two (.two (.fork "IDDDIRHOOHOOOHHI" "" "ODDIDIDROOHOHHH") (.three (.word "IDDDIRHOR") (.word "IDDDIRDIDIIDDGOOHOHHORHHHH") (.word "IDDDIRHOR"))) (.two (.three (.word "IDDDIRHOR") (.word "IDDDIRHOR") (.word "IDDDIRDIDIIDDGOOHOHHORHHHH")) (.three (.word "IDDDIRDIDIIDDGOOHOHHORHHHH") (.word "IDDDIRHOR") (.word "IDDDIRHOR"))))),.word "I"⟩,
  ⟨8,5,8,353,1,.word "IDDDIRHORH",.word "I"⟩,
  ⟨8,6,8,865,2,(.two (.two (.word "OHODDIRHODDDDIDIIDIRHOHHH") (.three (.word "IDDDIRHOR") (.three (.word "IDDDIRDIDIIDDIIGHOHHHHHHH") (.word "IDDDIRHOR") (.word "IDDDIRHOR")) (.word "IDDDIRHOR"))) (.two (.fork "IDDDIRHOOHOOHHI" "" "OODDDDDDIRHORHI") (.two (.fork "IDDDIRHOOHOOHODDIIDGOHHHH" "IDIDDDIDIIDIRHOHHH" "DDIIDROOOOHODDIIIRHHHI") (.fork "IDDDIRHOOHOOH" "ODDIDDDIDIIDIRHOHHH" "ODGOHHIDIIDIDIDIIDDIRHOOOHHHOOHODDIRHI")))),.word ""⟩,
  ⟨8,7,9,2507,1,.word "IDDDIRHORH",.word ""⟩,
  ⟨8,8,10,1177,1,.word "IDDDIRHORH",.word ""⟩,
  ⟨9,1,3,7187,37,(.two (.two (.two (.word "OOHODDIR") (.word "OOHH")) (.word "DIDIDDGOOHHHHORH")) (.word "OH")),(.three (.two (.two (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH") (.word "OOHHOOHOHHHHI")) (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH")) (.three (.two (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH") (.two (.word "OOHHOOHOHHHHI") (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH"))) (.three (.three (.word "OOHHIDIDDIRHI") (.fork "OOHHOOHOHHI" "DIDIDIDIDDIIDGOHHHHHOHOHOHODDIDDDDIIIRHHH" "ODDIIDDDIDDIIDROOOOHODDIIIRHHHII") (.word "OOHHIDIDDIIDGOHHHHHOHHOHHIDDDIDDIIDGOHHHHHODDIDDIIDROOOOHODDIIIRHHHI")) (.fork "OOHHIDIDDIIDGOHHHHHOHHOHHH" "" "ODDIDIIIIIII") (.three (.word "OOHHIDIDDIIDGOHHHHHOHHOHHHODDDDDDDDIIDDIIIRHHHIII") (.fork "OOHHOOHOHHI" "DIDIDIDIDDIIDGOHHHHHOHOHOHODDIDDDDIIIRHHH" "ODDIIDDDIDDIIDROOOOHODDIIIRHHHII") (.word "OOHHIDIDDIIDGOHHHHHOHHOHHIDDDIDDIIDGOHHHHHODDIDDIIDROOOOHODDIIIRHHHI"))) (.two (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH") (.two (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH") (.word "OOHHOOHOHHHHI")))) (.two (.two (.word "OOHHOOHOHHHHI") (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH")) (.word "OOHHOOHOHGIDDIDIIDROOOOOHODDIIIIRHHHH")))⟩,
  ⟨9,1,4,689,12,(.two (.two (.word "OHHI") (.two (.two (.word "OHOHH") (.two (.three (.word "DIDIDIDGOHOHHOHHIDDDIDDIDROOHHHOHOHOHOHHI") (.word "OHOHODDDDDDIDROOHHIDDDIDIDROOHOHHOHHHOH") (.word "OHOHODDDDDDIDROOHHIDDDIDIDROOHOHHOHHHOH")) (.two (.fork "OHOHOH" "" "ODDIDIIDDIIGHOHHHHHHH") (.word "OHOHOHH")))) (.two (.two (.word "OHOOHHI") (.word "OHOOHODDIRH")) (.two (.three (.word "DDDIDGOHOOHHHOHHODDDDIDIIIIIDROOOHODDIIRHHOHOHOHH") (.word "DIDIDIDGOHOHHOHHHOOHODDIRDDDIDDIDIIRHHOOHOHOH") (.word "OHODDDDDDIDRDDDIRHOOHOOOHOHHODDDDIDROOHHIDDDIDIDROOHOHHOHHHH")) (.word "OHODDDDDDIDROOHHOOHOOHHIDDDDDIIDIRHOHHHOHH"))))) (.two (.two (.three (.three (.word "DIDDDIIIGHOOOHOHHORHODDDDDDIIRHHOHOHH") (.word "DIDDDIIIGHOOOHOHHORHODDDDDDIIRHHOHOHH") (.three (.word "DIDDDIIIGHOOOHOHHORHODDDDDDIIRHHOHOHH") (.word "DIDIDIDGOHOHHOHHIDIDIDDDIIIRHHH") (.word "ODDIDDIDIDDIDIDROOHOHHHOOHHHOHH"))) (.word "DIDDDIIIGHOOOHOHHORHODDDDDDIIRHHOHOHH") (.three (.word "DIDDDIIIGHOOOHOHHORHODDDDDDIIRHHOHOHH") (.word "DIDDDIIIGHOOOHOHHORHODDDDDDIIRHHOHOHH") (.fork "" "OODDDDDDIIRHHOHOHH" "OODDDDIDRDDDIRHOOHOOOHOHOHODDIDDIDROOHHIDDDIDIDROOHOHHOROOHODDIR"))) (.two (.word "OOOHODDIIRH") (.fork "OOOHHI" "" "OODDDDIDIRHOROOHH"))) (.two (.two (.word "OOHHH") (.two (.word "GHOHHHHI") (.two (.word "OOHHOHH") (.fork "OOHHOH" "" "OODDDDIDIIIIDROOOHOOHHHHH")))) (.word "OOHODDIRH")))),(.two (.word "OHOHHHOHOHODDIDDDDIRHOOHHHOH") (.word "OHOHHHOHOHH"))⟩,
  ⟨9,2,4,8881,25,.fork "" "" "ODDIDIRH",.word "OHOHHHOHOH"⟩,
  ⟨9,3,5,7739,16,(.two (.two (.fork "OH" "" "ODGIDDIDIIDROOOOOHODDIIIIRHHHII") (.word "OHH")) (.two (.word "DIDDDIIDGOHHHHOHHHHODDDDDDIIRHHOHOHH") (.word "DIDDDIIDGOHHHHOHHHHH"))),(.two (.two (.word "OOHOOHHHOHOH") (.two (.two (.word "OOHOOHHHOHOOHH") (.word "OOHOOHHHOHOOHODDIR")) (.word "OOHOOHHIDDGOOHHHHORH"))) (.word "OOHOOHHHOHH"))⟩,
  ⟨9,4,6,8041,11,.word "DIDDDIRHI",.word "OHOOOOHHIDIII"⟩,
  ⟨9,5,7,5411,7,.word "DIDDDIRHOOHOHODDDDDDDDIIRHHOHOHHHOH",.word "I"⟩,
  ⟨9,5,8,7265,2,.word "DIDDDIRHORH",.word "I"⟩,
  ⟨9,6,8,3169,4,(.two (.two (.two (.fork "DIDDDIRHOOHOHOHODDIDDIDROOHHHOH" "" "OODDDDIDIDDIDIRHOHOHOHHOHHH") (.word "DIDDDIRHOOHOHOHODDIDDIDROOHHHOHH")) (.word "DIDDDIRHOOHOHOHHI")) (.word "DIDDDIRHOOHOHOODDDDIDIDIIDDIRHOOOHHHOOHHHH")),.word ""⟩,
  ⟨9,6,9,6859,1,.word "DIDDDIRHORHI",.word ""⟩,
  ⟨9,7,9,4811,3,.word "DIDDDIRHOR",.word ""⟩,
  ⟨9,7,10,9113,1,.word "DIDDDIRHORHI",.word ""⟩,
  ⟨9,8,10,8089,2,.word "DIDDDIRHORH",.word ""⟩,
  ⟨9,9,11,1331,1,.word "DIDDDIRHORHI",.word ""⟩,
  ⟨10,1,3,11795,75,.word "",(.two (.two (.fork "OOHHOOHOH" "OODDDDDDIIIIRHHHH" "ODDIDROOHHHHHH") (.two (.word "OOHHOOHOHOOOHHIDDDDDDDIIIIRHHHH") (.word "OOHHOOHOHOOOHODDIIRHHOH"))) (.two (.fork "OOHHOOHOHOOHODDIRH" "I" "IDR") (.fork "OOHHOOHOHGHOHHI" "DIDIRH" "DDDDDIIIIRHHHH")))⟩,
  ⟨10,1,4,5297,25,(.two (.two (.two (.word "OOHH") (.fork "OOH" "" "OODDDDDDIIRHHOHOHHH")) (.three (.word "DGOHHIDIIDIDDDIIGHOHHOHHHHHHI") (.fork "" "" "ODDDDIDIDROOHODDIRHOOHHHH") (.word "DGIDDIDIIRHHOOHOHH"))) (.two (.word "OHH") (.fork "OH" "" "OODDDDIDIRHOHOHHH"))),(.two (.two (.two (.word "OHOHHHOHOOOOHODDIIIIDDDDIRHOOHHHH") (.fork "OHOHHHOHOOOOHHI" "" "OODDDDDDIIRHHOHOHHH")) (.three (.word "OHOHHHOHOODDDDIDIDROOHODDIRHOOHHHH") (.word "OHOHHHOHOODDDDIDIDROOHODDIRHOOHHHH") (.fork "OHOHHHOH" "ODGIDDIDIIRHHOOHOHH" "ODDDDIRHOOHHHH"))) (.two (.word "OHOHHHOHOOOHODDIIRH") (.fork "OHOHHHOHOOOHHI" "" "OODDDDIDIRHOHOHHH")))⟩,
  ⟨10,2,4,13489,50,.word "",(.two (.two (.two (.word "OHOHHHOHOOOOHHI") (.two (.two (.fork "OHOHGOOHHHOOOHHHHI" "" "DDGOOHODDIIIIDDIIDIIRHHOOOHHOHHOHH") (.word "OHOHHHOHOOOOHODDIIIIDGOHHOHHHHH")) (.two (.word "OHOHHHOHOOOOHOHH") (.fork "OHOHHHOHOOOOHOH" "" "ODDIDROOHHH")))) (.two (.two (.two (.two (.word "OHOHHHOHGHOOHOOOHODDIIDDDDIDIIRHHODDIIGHOHHHOHHHHH") (.word "OHOHHHOHOODDDGOOOHHIDIIIIGHOOHHOHHOHHIDDDDDIIDDIIIIRHHHH")) (.word "OHOHHHOHOOOOOOHHIDIIII")) (.word "OHOHGOOHHHOOOOHODDIIIIDDIDROOHHHHHH")) (.two (.fork "OHOHHHOHGHOOHOHHI" "" "ODDIDDIIDGOHHIDIIDIDIRHOHOOOHODDIIIDGOHHOOHHHOOHODDIRDIDDDIDIIDROOOOOHODDIIIIRHHHH") (.word "OHOHHHOHOOOOOHHIDIII")))) (.two (.two (.three (.word "OHOHHHOHOOOHODDIIR") (.three (.word "OHOHHHOHOOOHODDIIR") (.three (.word "OHOHHHOHODDDDDDIDIDDIIDROOOOHOOHHOHOHOOOHODDIIRHHOHHI") (.word "OHOHHHOHOOOHODDIIR") (.word "OHOHHHOHOOOHODDIIR")) (.word "OHOHHHOHOOOHODDIIR")) (.word "OHOHHHOHOOOHODDIIR")) (.two (.word "OHOHHHOHOOOHOHH") (.fork "OHOHHHOHOOOHOH" "" "ODDIDROOHHH"))) (.word "OHOHHHOHOOOHH")))⟩,
  ⟨10,3,5,3131,33,.word "I",(.two (.three (.three (.fork "OOHOOHHH" "" "ODDIDIIDROOOOOHODDIIIIRH") (.word "IIII") (.fork "OOHOOHHH" "" "ODDIDIIDROOOOOHODDIIIIRH")) (.two (.two (.word "OOHOOHHHOOOOHODDIIIIDDIDIIDROOOOOHOHOHODDIDDIDROOHHHOHHI") (.word "OOHOOHHHOOOOHHIDIII")) (.two (.word "OOHOOHHHGHOOHODDIIDDIDDDIRHOOHOHHHHII") (.fork "OOHOOHHH" "" "ODDIDIIDROOOOOHOHOHOHODDIDDIDIRHOHOHODDDDDDIDIRHOROOHH"))) (.fork "OOHOOHHH" "" "ODDIDIIDIDGOHOHOHOHHOOHHIDIIDIIDDIRHOOOHHH")) (.two (.word "OOHOOHHHOOOHODDIIR") (.word "OOHOOHHHOOOHHI")))⟩,
  ⟨10,3,6,10601,11,.word "DDIDDDIRHOOHOHHH",.word "OHOOOOHHHHH"⟩,
  ⟨10,4,6,12649,22,.word "DDIDDDIRHI",.word "OHOOOOHHHH"⟩,
  ⟨10,4,7,8995,7,(.two (.word "DDIDIDIIGHOHOHOHHHHIIDIDDIDROOHH") (.word "DDIDIDIIGHOHOHOHHHODDIIDIDIDDDIDIRHOHOHHOR")),.word "OOHHH"⟩,
  ⟨10,5,7,803,14,.word "DDIDDDIRHOOHOHH",.word "I"⟩,
  ⟨10,5,8,11873,4,.word "DDIDDDIRHORH",.word "I"⟩,
  ⟨10,6,8,7777,9,.word "DDIDDDIRHOOHOHHH",.word ""⟩,
  ⟨10,6,9,11467,3,.word "DDIDDDIRHORH",.word ""⟩,
  ⟨10,7,9,9419,6,.word "DDIDDDIRHOR",.word ""⟩,
  ⟨10,7,10,4505,2,.word "DDIDDDIRHORHI",.word ""⟩,
  ⟨10,8,10,12697,4,.word "DDIDDDIRHORH",.word ""⟩,
  ⟨10,9,11,15155,2,.word "DDIDDDIRHORHI",.word ""⟩,
  ⟨11,1,3,21011,151,.word "",(.two (.two (.word "OOHHOOHOHOHHHH") (.word "OOHHOOHOHOHGIDDDDIIIIRHHHH")) (.word "OOHHOOHOHOHHODDDDIDIRHOR"))⟩,
  ⟨11,1,4,32945,50,.word "",.word "OHOHHHOHOOHHI"⟩,
  ⟨11,2,4,4273,101,.word "",.word "OHOHHHOHOOHH"⟩,
  ⟨11,2,5,8251,33,(.two (.two (.two (.word "OOHH") (.fork "OOH" "" "ODGIDDDDIIIIDIRHOHHIGHOHHHHH")) (.word "ODDIIGHOHHHHI")) (.word "OH")),(.two (.two (.two (.word "OOHOOHHHOOHHOHH") (.fork "OOHOOHHHOOHHOH" "" "ODGIDDDDIIIIDIRHOHHIGHOHHHHH")) (.word "OOHOOHHHGHOHHHHI")) (.word "OOHOOHHHOOHHH"))⟩,
  ⟨11,3,5,12347,67,.word "",.word "OOHOOHHHOOHH"⟩,
  ⟨11,3,6,1385,22,.word "DDDIDDDIRHOOHOHHI",.word "OHOOOOHHHHI"⟩,
  ⟨11,4,6,21865,44,.word "",.word "OHOOOOHHHH"⟩,
  ⟨11,4,7,18211,14,(.two (.word "DDDIDIDIIGHOHOHOHHOHODDIIIDIDIDDDIDIRHOHOHHOR") (.word "DDGOOHHIDIIIDIDIDDDIDIRHOHOHHOR")),.word "OOHHH"⟩,
  ⟨11,5,7,10019,29,.word "DDDIDDDIRHOOHOHH",.word "I"⟩,
  ⟨11,5,8,21089,9,.word "DDDIDDDIRHORH",.word "I"⟩,
  ⟨11,6,8,16993,19,.word "DDDIDDDIRHOOHOHHI",.word ""⟩,
  ⟨11,6,9,20683,6,.word "DDDIDDDIRHORH",.word ""⟩,
  ⟨11,7,9,203,13,.word "DDDIDDDIRHOR",.word ""⟩,
  ⟨11,7,10,13721,4,.word "DDDIDDDIRHORHI",.word ""⟩,
  ⟨11,8,10,21913,8,.word "DDDIDDDIRHORH",.word ""⟩,
  ⟨11,9,11,5939,5,.word "DDDIDDDIRHORHI",.word ""⟩]

/-- Clock, depth and exponent triples covered here. -/
def wordProfiles : List (ℕ × ℕ × ℕ) := rows.map fun r => (r.clock,r.depth,r.phase)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem allRows : ∀ r ∈ rows, r.Valid := by decide +kernel

/-- The listed profiles, for every compatible rank and every odd cofactor. -/
theorem wordRowAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {g d D u v : ℕ} (profile : (g,d,D) ∈ wordProfiles)
    (adm : (2^d*u)%9=1) (hv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  obtain ⟨r,hr,hi⟩ := List.mem_map.mp profile
  have hig : r.clock=g := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hi
  have hid : r.depth=d := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hi
  have hiD : r.phase=D := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hi
  subst hig hid hiD
  exact row_sound hp hw (allRows r hr) adm hv physical below

set_option maxRecDepth 65536 in
theorem wordProfiles_eq : wordProfiles =
    [(8,4,6),(8,5,7),(8,5,8),(8,6,8),(8,7,9),(8,8,10),(9,1,3),(9,1,4),(9,2,4),(9,3,5),(9,4,6),
     (9,5,7),(9,5,8),(9,6,8),(9,6,9),(9,7,9),(9,7,10),(9,8,10),(9,9,11),(10,1,3),(10,1,4),
     (10,2,4),(10,3,5),(10,3,6),(10,4,6),(10,4,7),(10,5,7),(10,5,8),(10,6,8),(10,6,9),(10,7,9),
     (10,7,10),(10,8,10),(10,9,11),(11,1,3),(11,1,4),(11,2,4),(11,2,5),(11,3,5),(11,3,6),
     (11,4,6),(11,4,7),(11,5,7),(11,5,8),(11,6,8),(11,6,9),(11,7,9),(11,7,10),(11,8,10),
     (11,9,11)] := by decide +kernel

#print axioms wordRowAgreement
end CollatzConjecture.TriplingClocksEightToElevenWordRows
