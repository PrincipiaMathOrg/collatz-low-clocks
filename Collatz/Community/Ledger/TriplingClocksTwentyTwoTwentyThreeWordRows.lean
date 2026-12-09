import Collatz.Community.Ledger.TriplingUpperClockWordRows

/-!
# Upper clocks 22, 23: 110 whole profiles, every cofactor

Rows (clock, depth, exponent) closed by `TriplingUpperClockWordRows.row_sound`: a checked
word, tower fork or small residue tree from the odd cofactor v of the upper halving run, and
one from the cofactor u (empty from depth six). No residue guard remains on these rows.
Rows per clock: 22: 55, 23: 55. Not covered at either clock: the 25 deep rows
(26,29), (27,30), (28,31) and all rows of depth 29 to 39, where v > B.
-/
namespace CollatzConjecture.TriplingClocksTwentyTwoTwentyThreeWordRows
open TriplingTowerForkRoute TriplingUpperClockWordRows

private def rows : List Row := [
  ⟨22,0,2,69439033,466033,.word "",(.two (.two (.fork "OHOOHOHOHOHOHOHOHOHOH" "OOODDDDDDIIDIRHOHHHOHH" "OODDDDIDRDDDIIDIRHOHHHOHOH") (.word "OHOOHOHOHOHOHOHOHOHOHGHODDIIDDIIDDDIIDIRHOHHHOHOHOHOHOOHH")) (.word "OHOOHOHOHOHOHOHOHOHOHGHODDIIDDIIDDDIIDIRHOHHHODDIDDIDIRHOHOHOHOH"))⟩,
  ⟨22,0,3,9165331,155344,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHOHOHH"⟩,
  ⟨22,1,3,776723,310689,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHOHOH"⟩,
  ⟨22,1,4,31017137,103563,.word "",.word "OHOHHHOHOOHOHOHOH"⟩,
  ⟨22,2,4,64571569,207126,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨22,2,5,24320059,69042,.word "",.word "OOHOOHHHOOHOHOHOHOHOH"⟩,
  ⟨22,3,5,41097275,138084,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨22,3,6,52845929,46028,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨22,4,6,61234537,92056,.word "",.word "OHOOOOHHHH"⟩,
  ⟨22,4,7,14819107,30685,.word "",.word "OOHHH"⟩,
  ⟨22,5,7,56762147,61370,.word "",.word "I"⟩,
  ⟨22,5,8,41290337,20456,.word "",.word "I"⟩,
  ⟨22,6,8,24513121,40913,.word "",.word ""⟩,
  ⟨22,6,9,19355851,13637,.word "",.word ""⟩,
  ⟨22,7,9,10967243,27275,.word "",.word ""⟩,
  ⟨22,7,10,9248153,9091,.word "",.word ""⟩,
  ⟨22,8,10,42802585,18183,.word "",.word ""⟩,
  ⟨22,8,11,42229555,6061,.word "",.word ""⟩,
  ⟨22,9,11,59006771,12122,.word "",.word ""⟩,
  ⟨22,9,12,33649937,4040,.word "",.word ""⟩,
  ⟨22,10,12,42038545,8081,.word "",.word ""⟩,
  ⟨22,10,13,33586267,2693,.word "",.word ""⟩,
  ⟨22,11,13,31835,5387,.word "",.word ""⟩,
  ⟨22,11,14,47546057,1795,.word "",.word ""⟩,
  ⟨22,12,14,30768841,3591,.word "",.word ""⟩,
  ⟨22,12,15,46606915,1197,.word "",.word ""⟩,
  ⟨22,13,15,38218307,2394,.word "",.word ""⟩,
  ⟨22,13,16,68663489,798,.word "",.word ""⟩,
  ⟨22,14,16,26720449,1596,.word "",.word ""⟩,
  ⟨22,14,17,62034667,532,.word "",.word ""⟩,
  ⟨22,15,17,3314411,1064,.word "",.word ""⟩,
  ⟨22,15,18,15085817,354,.word "",.word ""⟩,
  ⟨22,16,18,23474425,709,.word "",.word ""⟩,
  ⟨22,16,19,27398227,236,.word "",.word ""⟩,
  ⟨22,17,19,69341267,473,.word "",.word ""⟩,
  ⟨22,17,20,70649201,157,.word "",.word ""⟩,
  ⟨22,18,20,53871985,315,.word "",.word ""⟩,
  ⟨22,18,21,54307963,105,.word "",.word ""⟩,
  ⟨22,19,21,45919355,210,.word "",.word ""⟩,
  ⟨22,19,22,71230505,70,.word "",.word ""⟩,
  ⟨22,20,22,29287465,140,.word "",.word ""⟩,
  ⟨22,20,23,37724515,46,.word "",.word ""⟩,
  ⟨22,21,23,54501731,93,.word "",.word ""⟩,
  ⟨22,21,24,6982433,31,.word "I",.word ""⟩,
  ⟨22,22,24,15371041,62,.word "",.word ""⟩,
  ⟨22,22,25,75028747,20,.word "DDDDIIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨22,23,25,41474315,41,.word "",.word ""⟩,
  ⟨22,23,26,36194393,13,.word "DDDDIIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨22,24,26,19417177,27,.word "I",.word ""⟩,
  ⟨22,24,27,42823027,9,.word "DDDDIIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨22,25,27,34434419,18,.word "DDDDIIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨22,25,28,67402193,6,.word "DDDDIIIDDDIDDIIRHHOHHHOHOH",.word ""⟩,
  ⟨22,26,28,25459153,12,.word "DDDDIIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨22,27,29,28059803,8,.word "DDDDIIIDDDIDDIIRHHOHHHOH",.word ""⟩,
  ⟨22,28,30,31722889,5,.word "DDDDIIIDDDIDDIIRHHOHHHOHOHH",.word ""⟩,
  ⟨23,0,2,107187769,932067,.word "",.word "OHOOHOHOHOHOHOHOHOHOHOHHI"⟩,
  ⟨23,0,3,46914067,310689,.word "",.word "OOHHOOHOHOHOHOHOHOHOHOHHI"⟩,
  ⟨23,1,3,114022931,621378,.word "",.word "OOHHOOHOHOHOHOHOHOHOHOHH"⟩,
  ⟨23,1,4,144263345,207126,.word "",.word "OHOHHHOHOOHOHOHOH"⟩,
  ⟨23,2,4,26822833,414252,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨23,2,5,137566267,138084,.word "",.word "OOHOOHHHOOHOHOHOHOHOH"⟩,
  ⟨23,3,5,3348539,276168,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨23,3,6,90594665,92056,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨23,4,6,23485801,184112,.word "",.word "OHOOOOHHHH"⟩,
  ⟨23,4,7,52567843,61370,.word "",.word "OOHHH"⟩,
  ⟨23,5,7,19013411,122741,.word "",.word "I"⟩,
  ⟨23,5,8,79039073,40913,.word "",.word "I"⟩,
  ⟨23,6,8,62261857,81827,.word "",.word ""⟩,
  ⟨23,6,9,132602059,27275,.word "",.word ""⟩,
  ⟨23,7,9,48715979,54551,.word "",.word ""⟩,
  ⟨23,7,10,122494361,18183,.word "",.word ""⟩,
  ⟨23,8,10,5053849,36367,.word "",.word ""⟩,
  ⟨23,8,11,79978291,12122,.word "",.word ""⟩,
  ⟨23,9,11,96755507,24245,.word "",.word ""⟩,
  ⟨23,9,12,71398673,8081,.word "",.word ""⟩,
  ⟨23,10,12,4289809,16163,.word "",.word ""⟩,
  ⟨23,10,13,146832475,5387,.word "",.word ""⟩,
  ⟨23,11,13,113278043,10775,.word "",.word ""⟩,
  ⟨23,11,14,9797321,3591,.word "",.word ""⟩,
  ⟨23,12,14,144015049,7183,.word "",.word ""⟩,
  ⟨23,12,15,8858179,2394,.word "",.word ""⟩,
  ⟨23,13,15,75967043,4789,.word "",.word ""⟩,
  ⟨23,13,16,30914753,1596,.word "",.word ""⟩,
  ⟨23,14,16,64469185,3192,.word "",.word ""⟩,
  ⟨23,14,17,99783403,1064,.word "",.word ""⟩,
  ⟨23,15,17,116560619,2128,.word "",.word ""⟩,
  ⟨23,15,18,128332025,709,.word "",.word ""⟩,
  ⟨23,16,18,61223161,1419,.word "",.word ""⟩,
  ⟨23,16,19,65146963,473,.word "",.word ""⟩,
  ⟨23,17,19,31592531,946,.word "",.word ""⟩,
  ⟨23,17,20,32900465,315,.word "",.word ""⟩,
  ⟨23,18,20,16123249,630,.word "",.word ""⟩,
  ⟨23,18,21,16559227,210,.word "",.word ""⟩,
  ⟨23,19,21,83668091,420,.word "",.word ""⟩,
  ⟨23,19,22,33481769,140,.word "",.word ""⟩,
  ⟨23,20,22,67036201,280,.word "",.word ""⟩,
  ⟨23,20,23,150970723,93,.word "",.word ""⟩,
  ⟨23,21,23,16752995,186,.word "",.word ""⟩,
  ⟨23,21,24,44731169,62,.word "",.word ""⟩,
  ⟨23,22,24,128617249,124,.word "",.word ""⟩,
  ⟨23,22,25,37280011,41,.word "",.word ""⟩,
  ⟨23,23,25,3725579,83,.word "",.word ""⟩,
  ⟨23,23,26,73943129,27,.word "ODDIDDIIDDDIDROOHHOHHOHH",.word ""⟩,
  ⟨23,24,26,57165913,55,.word "",.word ""⟩,
  ⟨23,24,27,80571763,18,.word "ODDIDDIIDDDIDROOHHOHHOHHI",.word ""⟩,
  ⟨23,25,27,147680627,36,.word "ODDIDDIIDDDIDROOHHOHHOHH",.word ""⟩,
  ⟨23,25,28,105150929,12,.word "ODDIDDIIDDDIDROOHHOHHOHHIDDDIDROOHH",.word ""⟩,
  ⟨23,26,28,138705361,24,.word "ODDIDDIIDDDIDROOHHOHHOHHI",.word ""⟩,
  ⟨23,27,29,141306011,16,.word "ODDIDDIIDDDIDROOHHOHHOHHIDDDIDROOHH",.word ""⟩,
  ⟨23,28,30,69471625,10,.word "ODDIDDIIDDDIDROOHHOHHOHHIDDDIDROOHHI",.word ""⟩]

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
    [(22,0,2),(22,0,3),(22,1,3),(22,1,4),(22,2,4),(22,2,5),(22,3,5),(22,3,6),(22,4,6),(22,4,7),
     (22,5,7),(22,5,8),(22,6,8),(22,6,9),(22,7,9),(22,7,10),(22,8,10),(22,8,11),(22,9,11),
     (22,9,12),(22,10,12),(22,10,13),(22,11,13),(22,11,14),(22,12,14),(22,12,15),(22,13,15),
     (22,13,16),(22,14,16),(22,14,17),(22,15,17),(22,15,18),(22,16,18),(22,16,19),(22,17,19),
     (22,17,20),(22,18,20),(22,18,21),(22,19,21),(22,19,22),(22,20,22),(22,20,23),(22,21,23),
     (22,21,24),(22,22,24),(22,22,25),(22,23,25),(22,23,26),(22,24,26),(22,24,27),(22,25,27),
     (22,25,28),(22,26,28),(22,27,29),(22,28,30),(23,0,2),(23,0,3),(23,1,3),(23,1,4),(23,2,4),
     (23,2,5),(23,3,5),(23,3,6),(23,4,6),(23,4,7),(23,5,7),(23,5,8),(23,6,8),(23,6,9),(23,7,9),
     (23,7,10),(23,8,10),(23,8,11),(23,9,11),(23,9,12),(23,10,12),(23,10,13),(23,11,13),
     (23,11,14),(23,12,14),(23,12,15),(23,13,15),(23,13,16),(23,14,16),(23,14,17),(23,15,17),
     (23,15,18),(23,16,18),(23,16,19),(23,17,19),(23,17,20),(23,18,20),(23,18,21),(23,19,21),
     (23,19,22),(23,20,22),(23,20,23),(23,21,23),(23,21,24),(23,22,24),(23,22,25),(23,23,25),
     (23,23,26),(23,24,26),(23,24,27),(23,25,27),(23,25,28),(23,26,28),(23,27,29),
     (23,28,30)] := by decide +kernel

#print axioms wordRowAgreement
end CollatzConjecture.TriplingClocksTwentyTwoTwentyThreeWordRows
