import Collatz.Community.Ledger.TriplingUpperClockWordRows

/-!
# Upper clocks 12, 14, 15: 101 whole profiles, every cofactor

Rows (clock, depth, exponent) closed by `TriplingUpperClockWordRows.row_sound`: a checked
word, tower fork or small residue tree from the odd cofactor v of the upper halving run, and
one from the cofactor u (empty from depth six). No residue guard remains on these rows.
Rows per clock: 12: 28, 14: 34, 15: 39. Not covered: the rows with v > B (deep rows) and a few shallow rows.
-/
namespace CollatzConjecture.TriplingClocksTwelveFourteenFifteenWordRows
open TriplingTowerForkRoute TriplingUpperClockWordRows

private def rows : List Row := [
  ⟨12,0,3,59923,151,.word "",(.three (.fork "OOHHOOHOHOH" "ODDIDIDDDIIDIRHOHHHOHOOHODDIR" "ODDIDIRHOROOHODDIR") (.fork "OOHHOOHOHOHODDIDDIDROOHHHOHHI" "DIIDII" "DIDROOHODDIR") (.three (.three (.word "OOHHOOHOHOHODDIDDIDRDDDIIDIRHOHHHOHOH") (.fork "OOHHOOHOHOH" "ODDIDIDDDIIDIRHOHHHODDDDDDIDROOHHOOHOHHHOHHI" "ODDIDIRDIDIIDDIIGHOHHHHHHHODDDDDDIDROOHHOOHOHHHOHHI") (.fork "OOHHOOHOHOH" "ODDIDIDDDIIDIRHOHHHOHOOHODDIR" "ODDIDIRHOROOHODDIR")) (.fork "OOHHOOHOHOH" "ODDIDIDDDIIDIRHOHHHOHOOHODDIR" "ODDIDIRHOROOHODDIR") (.fork "OOHHOOHOHOHODDIDDIDROOHHHOHHI" "DIIDII" "DIDROOHODDIR")))⟩,
  ⟨12,1,3,2579,303,.word "",.fork "OOHHOOHOHOHODDIDDIDROOHHHOHHI" "" "DIDR"⟩,
  ⟨12,1,4,14513,101,.word "",.word "OHOHHHOHOOHODDIRH"⟩,
  ⟨12,2,4,22705,202,.word "",(.two (.word "OHOHHHOHOOHODDIIDGOHHHHHHI") (.two (.word "OHOHHHOHOOHOOHH") (.word "OHOHHHOHOOHODDIIDGOHHIDIIGHOHOHHOHHIDIDDDDDIDIIDROOOOOHODDIIIIRHHHH")))⟩,
  ⟨12,2,5,26683,67,.word "",.word "OOHOOHHHOOHODDIRH"⟩,
  ⟨12,3,5,67643,134,.word "",.word "OOHOOHHHOOHODDIR"⟩,
  ⟨12,3,6,19817,44,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨12,4,6,3433,89,.word "",.word "OHOOOOHHHH"⟩,
  ⟨12,4,7,36643,29,.word "I",.word "OOHHH"⟩,
  ⟨12,5,7,28451,59,.word "",.word "I"⟩,
  ⟨12,5,8,39521,19,.word "II",.word "I"⟩,
  ⟨12,6,8,72289,39,.word "",.word ""⟩,
  ⟨12,6,9,2251,13,.word "IIDIDIDIIII",.word ""⟩,
  ⟨12,7,9,18635,26,.word "I",.word ""⟩,
  ⟨12,7,10,69017,8,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,8,10,3481,17,.word "II",.word ""⟩,
  ⟨12,8,11,20275,5,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,9,11,61235,11,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,9,12,66833,3,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,10,12,50449,7,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,10,13,3163,2,.word "IIDIDIDIIRH",.word ""⟩,
  ⟨12,11,13,68699,5,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,11,14,28361,1,.word "IIDIDIDIIRHH",.word ""⟩,
  ⟨12,12,14,61129,3,.word "IIDIDIDIIR",.word ""⟩,
  ⟨12,12,15,47683,1,.word "IIDIDIDIIRHH",.word ""⟩,
  ⟨12,13,15,64067,2,.word "IIDIDIDIIRH",.word ""⟩,
  ⟨12,14,16,67777,1,.word "IIDIDIDIIRHH",.word ""⟩,
  ⟨12,15,17,33515,1,.word "IIDIDIDIIRHH",.word ""⟩,
  ⟨14,0,3,170515,606,.word "",(.two (.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHHODDDDDDIIRHHOHOHH") (.two (.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHHHH") (.fork "OOHHOOHOHOHODDIDDIDROOHHHOHOHHH" "" "ODDIDDDIDIDROOHOHHOROODDDDIDIDIRHOHOOHHH")))⟩,
  ⟨14,1,3,39443,1213,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHHI"⟩,
  ⟨14,1,4,198833,404,.word "",.word "OHOHHHOHOOHODDIRH"⟩,
  ⟨14,2,4,133297,809,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨14,2,5,284731,269,.word "",.word "OOHOOHHHOOHODDIRH"⟩,
  ⟨14,3,5,251963,539,.word "",.word "OOHOOHHHOOHODDIR"⟩,
  ⟨14,3,6,204137,179,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨14,4,6,40297,359,.word "",.word "OHOOOOHHHH"⟩,
  ⟨14,4,7,220963,119,.word "",.word "OOHHH"⟩,
  ⟨14,5,7,286499,239,.word "",.word "I"⟩,
  ⟨14,5,8,150113,79,.word "",.word "I"⟩,
  ⟨14,6,8,182881,159,.word "",.word ""⟩,
  ⟨14,6,9,39115,53,.word "",.word ""⟩,
  ⟨14,7,9,202955,106,.word "",.word ""⟩,
  ⟨14,7,10,253337,35,.word "I",.word ""⟩,
  ⟨14,8,10,187801,71,.word "",.word ""⟩,
  ⟨14,8,11,204595,23,.word "DDIIDIDIDIIR",.word ""⟩,
  ⟨14,9,11,171827,47,.word "",.word ""⟩,
  ⟨14,9,12,177425,15,.word "DDIIDIDIDIIR",.word ""⟩,
  ⟨14,10,12,13585,31,.word "I",.word ""⟩,
  ⟨14,10,13,113755,10,.word "DDIIDIDIDIIRH",.word ""⟩,
  ⟨14,11,13,179291,21,.word "DDIIDIDIDIIR",.word ""⟩,
  ⟨14,11,14,212681,7,.word "DDIIDIDIDIIRH",.word ""⟩,
  ⟨14,12,14,245449,14,.word "DDIIDIDIDIIR",.word ""⟩,
  ⟨14,12,15,158275,4,.word "DDIIDIDIDIIRHH",.word ""⟩,
  ⟨14,13,15,27203,9,.word "DDIIDIDIDIIRH",.word ""⟩,
  ⟨14,13,16,96449,3,.word "DDIIDIDIDIIRHH",.word ""⟩,
  ⟨14,14,16,30913,6,.word "DDIIDIDIDIIRH",.word ""⟩,
  ⟨14,14,17,250603,2,.word "DDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨14,15,17,217835,4,.word "DDIIDIDIDIIRHH",.word ""⟩,
  ⟨14,15,18,192761,1,.word "DDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨14,16,18,28921,2,.word "DDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨14,17,19,184403,1,.word "DDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨14,18,20,50545,1,.word "DDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨15,0,2,134713,3640,.word "",(.two (.two (.word "OHOOHOHOHOHOHOHHOODDDDDDIIDIRHOHHHOHHH") (.two (.word "OHOOHOHOHOHOHOHHOHODDIIDDIDDDDIIRHHOHOHOHOOHH") (.word "OHOOHOHOHOHOHOHHOHHI"))) (.two (.word "OHOOHOHOHOHOHOHHHH") (.word "OHOOHOHOHOHOHOHHHODDIDDIDDDDIIRHHOHOHOHODDDDDDIDROOHHOOHOOHHIDDDDDIIDIRHOHHHOH")))⟩,
  ⟨15,0,3,23059,1213,.word "",.word "OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHHI"⟩,
  ⟨15,1,3,481811,2427,.word "",.word "OOHHOOHOHOHOHODDIDDIDIRHOR"⟩,
  ⟨15,1,4,51377,809,.word "",.word "OHOHHHOHOOHOHOHH"⟩,
  ⟨15,2,4,575665,1618,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨15,2,5,432187,539,.word "",.word "OOHOOHHHOOHOHOHH"⟩,
  ⟨15,3,5,104507,1078,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨15,3,6,56681,359,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨15,4,6,187753,719,.word "",.word "OHOOOOHHHH"⟩,
  ⟨15,4,7,368419,239,.word "",.word "OOHHH"⟩,
  ⟨15,5,7,433955,479,.word "",.word "I"⟩,
  ⟨15,5,8,297569,159,.word "",.word "I"⟩,
  ⟨15,6,8,35425,319,.word "",.word ""⟩,
  ⟨15,6,9,186571,106,.word "",.word ""⟩,
  ⟨15,7,9,55499,213,.word "",.word ""⟩,
  ⟨15,7,10,105881,71,.word "",.word ""⟩,
  ⟨15,8,10,40345,142,.word "",.word ""⟩,
  ⟨15,8,11,57139,47,.word "",.word ""⟩,
  ⟨15,9,11,319283,94,.word "",.word ""⟩,
  ⟨15,9,12,324881,31,.word "DDDIIDIDIDIIR",.word ""⟩,
  ⟨15,10,12,455953,63,.word "",.word ""⟩,
  ⟨15,10,13,261211,21,.word "DDDIIDIDIDIIRH",.word ""⟩,
  ⟨15,11,13,326747,42,.word "",.word ""⟩,
  ⟨15,11,14,65225,14,.word "DDDIIDIDIDIIRH",.word ""⟩,
  ⟨15,12,14,392905,28,.word "DDDIIDIDIDIIR",.word ""⟩,
  ⟨15,12,15,305731,9,.word "DDDIIDIDIDIIRHH",.word ""⟩,
  ⟨15,13,15,174659,18,.word "DDDIIDIDIDIIRH",.word ""⟩,
  ⟨15,13,16,538817,6,.word "DDDIIDIDIDIIRHH",.word ""⟩,
  ⟨15,14,16,473281,12,.word "DDDIIDIDIDIIRH",.word ""⟩,
  ⟨15,14,17,398059,4,.word "DDDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨15,15,17,70379,8,.word "DDDIIDIDIDIIRHH",.word ""⟩,
  ⟨15,15,18,45305,2,.word "DDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨15,16,18,176377,5,.word "DDDIIDIDIDIIRHHOOHH",.word ""⟩,
  ⟨15,16,19,561235,1,.word "DDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIIII",.word ""⟩,
  ⟨15,17,19,36947,3,.word "DDDIIDIDIDIIRHHOOHHI",.word ""⟩,
  ⟨15,17,20,165233,1,.word "DDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIIII",.word ""⟩,
  ⟨15,18,20,492913,2,.word "DDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIII",.word ""⟩,
  ⟨15,19,21,207995,1,.word "DDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIIII",.word ""⟩,
  ⟨15,20,22,91177,1,.word "DDDIIDIDIDIIRHHOOHHIDDDIDRDIDIIIII",.word ""⟩]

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
    [(12,0,3),(12,1,3),(12,1,4),(12,2,4),(12,2,5),(12,3,5),(12,3,6),(12,4,6),(12,4,7),(12,5,7),
     (12,5,8),(12,6,8),(12,6,9),(12,7,9),(12,7,10),(12,8,10),(12,8,11),(12,9,11),(12,9,12),
     (12,10,12),(12,10,13),(12,11,13),(12,11,14),(12,12,14),(12,12,15),(12,13,15),(12,14,16),
     (12,15,17),(14,0,3),(14,1,3),(14,1,4),(14,2,4),(14,2,5),(14,3,5),(14,3,6),(14,4,6),
     (14,4,7),(14,5,7),(14,5,8),(14,6,8),(14,6,9),(14,7,9),(14,7,10),(14,8,10),(14,8,11),
     (14,9,11),(14,9,12),(14,10,12),(14,10,13),(14,11,13),(14,11,14),(14,12,14),(14,12,15),
     (14,13,15),(14,13,16),(14,14,16),(14,14,17),(14,15,17),(14,15,18),(14,16,18),(14,17,19),
     (14,18,20),(15,0,2),(15,0,3),(15,1,3),(15,1,4),(15,2,4),(15,2,5),(15,3,5),(15,3,6),
     (15,4,6),(15,4,7),(15,5,7),(15,5,8),(15,6,8),(15,6,9),(15,7,9),(15,7,10),(15,8,10),
     (15,8,11),(15,9,11),(15,9,12),(15,10,12),(15,10,13),(15,11,13),(15,11,14),(15,12,14),
     (15,12,15),(15,13,15),(15,13,16),(15,14,16),(15,14,17),(15,15,17),(15,15,18),(15,16,18),
     (15,16,19),(15,17,19),(15,17,20),(15,18,20),(15,19,21),(15,20,22)] := by decide +kernel

#print axioms wordRowAgreement
end CollatzConjecture.TriplingClocksTwelveFourteenFifteenWordRows
