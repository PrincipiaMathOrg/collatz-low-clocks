import Collatz.Community.Ledger.TriplingUpperClockWordRows

/-!
# Upper clocks 16, 18, 19: 142 whole profiles, every cofactor

Rows (clock, depth, exponent) closed by `TriplingUpperClockWordRows.row_sound`: a checked
word, tower fork or small residue tree from the odd cofactor v of the upper halving run, and
one from the cofactor u (empty from depth six). No residue guard remains on these rows.
Rows per clock: 16: 41, 18: 48, 19: 53. Not covered: the rows with v > B (deep rows) and a few shallow rows.
-/
namespace CollatzConjecture.TriplingClocksSixteenEighteenNineteenWordRows
open TriplingTowerForkRoute TriplingUpperClockWordRows

private def rows : List Row := [
  ⟨16,0,3,317971,2427,.word "",(.two (.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHHODDDDIDIIIDDDIDROOHHOHHHOHOHH") (.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHHH"))⟩,
  ⟨16,1,3,186899,4854,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHH"⟩,
  ⟨16,1,4,936113,1618,.word "",.word "OHOHHHOHOOHODDIRH"⟩,
  ⟨16,2,4,280753,3236,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨16,2,5,137275,1078,.word "",.word "OOHOOHHHOOHODDIRH"⟩,
  ⟨16,3,5,399419,2157,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨16,3,6,351593,719,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨16,4,6,482665,1438,.word "",.word "OHOOOOHHHH"⟩,
  ⟨16,4,7,73507,479,.word "",.word "OOHHH"⟩,
  ⟨16,5,7,728867,958,.word "",.word "I"⟩,
  ⟨16,5,8,592481,319,.word "",.word "I"⟩,
  ⟨16,6,8,330337,639,.word "",.word ""⟩,
  ⟨16,6,9,1071307,213,.word "",.word ""⟩,
  ⟨16,7,9,940235,426,.word "",.word ""⟩,
  ⟨16,7,10,400793,142,.word "",.word ""⟩,
  ⟨16,8,10,925081,284,.word "",.word ""⟩,
  ⟨16,8,11,352051,94,.word "",.word ""⟩,
  ⟨16,9,11,614195,189,.word "",.word ""⟩,
  ⟨16,9,12,29969,63,.word "",.word ""⟩,
  ⟨16,10,12,161041,126,.word "",.word ""⟩,
  ⟨16,10,13,1145947,42,.word "",.word ""⟩,
  ⟨16,11,13,621659,84,.word "",.word ""⟩,
  ⟨16,11,14,949961,28,.word "I",.word ""⟩,
  ⟨16,12,14,687817,56,.word "",.word ""⟩,
  ⟨16,12,15,10819,18,.word "DDDDIIDIDIDIIRHH",.word ""⟩,
  ⟨16,13,15,1059395,37,.word "I",.word ""⟩,
  ⟨16,13,16,833729,12,.word "DDDDIIDIDIDIIRHH",.word ""⟩,
  ⟨16,14,16,178369,24,.word "DDDDIIDIDIDIIRH",.word ""⟩,
  ⟨16,14,17,103147,8,.word "DDDDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨16,15,17,365291,16,.word "DDDDIIDIDIDIIRHH",.word ""⟩,
  ⟨16,15,18,340217,5,.word "DDDDIIDIDIDIIRHHOOHHI",.word ""⟩,
  ⟨16,16,18,471289,11,.word "DDDDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨16,16,19,856147,3,.word "DDDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨16,17,19,331859,7,.word "DDDDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨16,17,20,460145,2,.word "DDDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIIII",.word ""⟩,
  ⟨16,18,20,198001,4,.word "DDDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨16,18,21,633979,1,(.two (.three (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIIDGOHHOHOOHOOHOOHHHOHHHOOHHH") (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIR") (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIIDGOHHOHOOHOOHOOHHHOHHHOOHHH")) (.two (.word "OHHIDIDDDIDDDIIIDROOOHHOHOHHORDIDIIIDIDR") (.three (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIIDGOHHOHOOHOOHOOHHHOHHHOOHHH") (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIIDGOHHOHOOHOOHOOHHHOHHHOOHHH") (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIR")))),.word ""⟩,
  ⟨16,19,21,502907,3,.word "DDDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨16,19,22,1041449,1,(.two (.two (.three (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOHOHOOOHHHHOR") (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOHOHOOOHHHHOR") (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIIR")) (.word "OHHIDIDDDIDDDIIIDROOOHHOHOHHORDIDIIIDIDR")) (.three (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOHOHOOOHHHHOR") (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIIIDGOHHOHOOHOOHOOHOHOHOOOHHHHOR") (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIIR"))),.word ""⟩,
  ⟨16,20,22,386089,2,.word "DDDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIIII",.word ""⟩,
  ⟨16,21,23,827747,1,(.two (.fork "" "IDDDIDDDIIIDROOOHHOHOHHOHHIDIDDDIDDIIRHH" "DDIIIDIDIDDIDIDIIIIIIIIIIIIIIDDDGOOOHHOOHHHOOOOHODDIIIRHHHIIII") (.two (.word "OHHIDIDDDIDDDIIIDROOOHHOHOHHORDIDIIIDIDR") (.word "OHODDIIDDIIIDIDIDDIDIDIIIIIIIIIIIIIIDDDGOOOHHOOHHHOOOOHOOHOOHHHOHOOOOHHHHORHI"))),.word ""⟩,
  ⟨18,0,3,2087443,9709,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHHI"⟩,
  ⟨18,1,3,3136019,19418,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHH"⟩,
  ⟨18,1,4,346289,6472,.word "",.word "OHOHHHOHOOHOHOHOH"⟩,
  ⟨18,2,4,870577,12945,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨18,2,5,3086395,4315,.word "",.word "OOHOOHHHOOHODDIRH"⟩,
  ⟨18,3,5,989243,8630,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨18,3,6,3300713,2876,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨18,4,6,2252137,5753,.word "",.word "OHOOOOHHHH"⟩,
  ⟨18,4,7,3022627,1917,.word "",.word "OOHHH"⟩,
  ⟨18,5,7,2498339,3835,.word "",.word "I"⟩,
  ⟨18,5,8,1182305,1278,.word "",.word "I"⟩,
  ⟨18,6,8,3279457,2557,.word "",.word ""⟩,
  ⟨18,6,9,2840779,852,.word "",.word ""⟩,
  ⟨18,7,9,3889355,1704,.word "",.word ""⟩,
  ⟨18,7,10,2170265,568,.word "",.word ""⟩,
  ⟨18,8,10,2694553,1136,.word "",.word ""⟩,
  ⟨18,8,11,2121523,378,.word "",.word ""⟩,
  ⟨18,9,11,24371,757,.word "",.word ""⟩,
  ⟨18,9,12,2979089,252,.word "",.word ""⟩,
  ⟨18,10,12,1930513,505,.word "",.word ""⟩,
  ⟨18,10,13,2915419,168,.word "",.word ""⟩,
  ⟨18,11,13,2391131,336,.word "",.word ""⟩,
  ⟨18,11,14,2719433,112,.word "",.word ""⟩,
  ⟨18,12,14,97993,224,.word "",.word ""⟩,
  ⟨18,12,15,1780291,74,.word "",.word ""⟩,
  ⟨18,13,15,2828867,149,.word "",.word ""⟩,
  ⟨18,13,16,243905,49,.word "",.word ""⟩,
  ⟨18,14,16,768193,99,.word "",.word ""⟩,
  ⟨18,14,17,3052267,33,.word "I",.word ""⟩,
  ⟨18,15,17,955115,66,.word "",.word ""⟩,
  ⟨18,15,18,3289337,22,.word "II",.word ""⟩,
  ⟨18,16,18,2240761,44,.word "",.word ""⟩,
  ⟨18,16,19,1445971,14,.word "III",.word ""⟩,
  ⟨18,17,19,921683,29,.word "I",.word ""⟩,
  ⟨18,17,20,2229617,9,.word "IIIDDDIDDIIRH",.word ""⟩,
  ⟨18,18,20,4326769,19,.word "II",.word ""⟩,
  ⟨18,18,21,44155,6,.word "IIIDDDIDDIIRH",.word ""⟩,
  ⟨18,19,21,1092731,13,.word "III",.word ""⟩,
  ⟨18,19,22,2810921,4,.word "IIIDDDIDDIIRHH",.word ""⟩,
  ⟨18,20,22,3335209,8,.word "IIIDDDIDDIIRH",.word ""⟩,
  ⟨18,20,23,2335075,2,.word "IIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨18,21,23,237923,5,.word "IIIDDDIDDIIRHH",.word ""⟩,
  ⟨18,21,24,4623137,1,.word "IIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨18,22,24,3574561,3,.word "IIIDDDIDDIIRHH",.word ""⟩,
  ⟨18,22,25,1890571,1,.word "IIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨18,23,25,1366283,2,.word "IIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨18,24,26,2902105,1,.word "IIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨18,25,27,3763571,1,.word "IIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨19,0,2,8097337,58254,.word "",.fork "OHOOHOHOHOHOHOHOHOHHI" "" "DIDDDIDDDDIIRHHOHOHOHOHOH"⟩,
  ⟨19,0,3,4446739,19418,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHODDIDDIDIIIDDDIDROOHHOHHHOHOHOH"⟩,
  ⟨19,1,3,5495315,38836,.word "",.word "OOHHOOHOHOHOHOHOHOHHI"⟩,
  ⟨19,1,4,7424177,12945,.word "",.word "OHOHHHOHOOHOHOHOH"⟩,
  ⟨19,2,4,3229873,25890,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨19,2,5,727099,8630,.word "",.word "OOHOOHHHOOHOHOHOHOHH"⟩,
  ⟨19,3,5,8067131,17260,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨19,3,6,941417,5753,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨19,4,6,9330025,11507,.word "",.word "OHOOOOHHHH"⟩,
  ⟨19,4,7,663331,3835,.word "",.word "OOHHH"⟩,
  ⟨19,5,7,4857635,7671,.word "",.word "I"⟩,
  ⟨19,5,8,8260193,2557,.word "",.word "I"⟩,
  ⟨19,6,8,920161,5114,.word "",.word ""⟩,
  ⟨19,6,9,5200075,1704,.word "",.word ""⟩,
  ⟨19,7,9,6248651,3409,.word "",.word ""⟩,
  ⟨19,7,10,4529561,1136,.word "",.word ""⟩,
  ⟨19,8,10,335257,2272,.word "",.word ""⟩,
  ⟨19,8,11,9199411,757,.word "",.word ""⟩,
  ⟨19,9,11,7102259,1515,.word "",.word ""⟩,
  ⟨19,9,12,619793,505,.word "",.word ""⟩,
  ⟨19,10,12,9008401,1010,.word "",.word ""⟩,
  ⟨19,10,13,556123,336,.word "",.word ""⟩,
  ⟨19,11,13,4750427,673,.word "",.word ""⟩,
  ⟨19,11,14,5078729,224,.word "",.word ""⟩,
  ⟨19,12,14,7175881,448,.word "",.word ""⟩,
  ⟨19,12,15,4139587,149,.word "",.word ""⟩,
  ⟨19,13,15,5188163,299,.word "",.word ""⟩,
  ⟨19,13,16,7321793,99,.word "",.word ""⟩,
  ⟨19,14,16,3127489,199,.word "",.word ""⟩,
  ⟨19,14,17,692971,66,.word "",.word ""⟩,
  ⟨19,15,17,8033003,133,.word "",.word ""⟩,
  ⟨19,15,18,930041,44,.word "",.word ""⟩,
  ⟨19,16,18,9318649,88,.word "",.word ""⟩,
  ⟨19,16,19,3805267,29,.word "DIII",.word ""⟩,
  ⟨19,17,19,7999571,59,.word "",.word ""⟩,
  ⟨19,17,20,9307505,19,.word "ODDIIR",.word ""⟩,
  ⟨19,18,20,1967473,39,.word "",.word ""⟩,
  ⟨19,18,21,2403451,13,.word "ODDIIR",.word ""⟩,
  ⟨19,19,21,3452027,26,.word "DIII",.word ""⟩,
  ⟨19,19,22,451625,8,.word "ODDIIRH",.word ""⟩,
  ⟨19,20,22,5694505,17,.word "ODDIIR",.word ""⟩,
  ⟨19,20,23,4694371,5,.word "ODDIIRHH",.word ""⟩,
  ⟨19,21,23,2597219,11,.word "ODDIIRH",.word ""⟩,
  ⟨19,21,24,2263841,3,.word "ODDIIRHH",.word ""⟩,
  ⟨19,22,24,1215265,7,.word "ODDIIRH",.word ""⟩,
  ⟨19,22,25,4249867,2,.word "ODDIIRDIDIIIDIDROOHOOHH",.word ""⟩,
  ⟨19,23,25,8444171,5,.word "ODDIIRHH",.word ""⟩,
  ⟨19,23,26,3164249,1,.word "ODDIIRDIDIIIDIDROOHOOHHH",.word ""⟩,
  ⟨19,24,26,5261401,3,.word "ODDIIRHH",.word ""⟩,
  ⟨19,24,27,355699,1,.word "ODDIIRDIDIIIDIDROOHOOHHH",.word ""⟩,
  ⟨19,25,27,1404275,2,.word "ODDIIRDIDIIIDIDROOHOOHH",.word ""⟩,
  ⟨19,26,28,1866193,1,.word "ODDIIRDIDIIIDIDROOHOOHHH",.word ""⟩,
  ⟨19,27,29,4466843,1,.word "ODDIIRDIDIIIDIDROOHOOHHH",.word ""⟩]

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
    [(16,0,3),(16,1,3),(16,1,4),(16,2,4),(16,2,5),(16,3,5),(16,3,6),(16,4,6),(16,4,7),(16,5,7),
     (16,5,8),(16,6,8),(16,6,9),(16,7,9),(16,7,10),(16,8,10),(16,8,11),(16,9,11),(16,9,12),
     (16,10,12),(16,10,13),(16,11,13),(16,11,14),(16,12,14),(16,12,15),(16,13,15),(16,13,16),
     (16,14,16),(16,14,17),(16,15,17),(16,15,18),(16,16,18),(16,16,19),(16,17,19),(16,17,20),
     (16,18,20),(16,18,21),(16,19,21),(16,19,22),(16,20,22),(16,21,23),(18,0,3),(18,1,3),
     (18,1,4),(18,2,4),(18,2,5),(18,3,5),(18,3,6),(18,4,6),(18,4,7),(18,5,7),(18,5,8),(18,6,8),
     (18,6,9),(18,7,9),(18,7,10),(18,8,10),(18,8,11),(18,9,11),(18,9,12),(18,10,12),(18,10,13),
     (18,11,13),(18,11,14),(18,12,14),(18,12,15),(18,13,15),(18,13,16),(18,14,16),(18,14,17),
     (18,15,17),(18,15,18),(18,16,18),(18,16,19),(18,17,19),(18,17,20),(18,18,20),(18,18,21),
     (18,19,21),(18,19,22),(18,20,22),(18,20,23),(18,21,23),(18,21,24),(18,22,24),(18,22,25),
     (18,23,25),(18,24,26),(18,25,27),(19,0,2),(19,0,3),(19,1,3),(19,1,4),(19,2,4),(19,2,5),
     (19,3,5),(19,3,6),(19,4,6),(19,4,7),(19,5,7),(19,5,8),(19,6,8),(19,6,9),(19,7,9),(19,7,10),
     (19,8,10),(19,8,11),(19,9,11),(19,9,12),(19,10,12),(19,10,13),(19,11,13),(19,11,14),
     (19,12,14),(19,12,15),(19,13,15),(19,13,16),(19,14,16),(19,14,17),(19,15,17),(19,15,18),
     (19,16,18),(19,16,19),(19,17,19),(19,17,20),(19,18,20),(19,18,21),(19,19,21),(19,19,22),
     (19,20,22),(19,20,23),(19,21,23),(19,21,24),(19,22,24),(19,22,25),(19,23,25),(19,23,26),
     (19,24,26),(19,24,27),(19,25,27),(19,26,28),(19,27,29)] := by decide +kernel

#print axioms wordRowAgreement
end CollatzConjecture.TriplingClocksSixteenEighteenNineteenWordRows
