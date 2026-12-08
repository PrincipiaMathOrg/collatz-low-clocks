import Collatz.Community.Ledger.TriplingUpperClockWordRows

/-!
# Upper clock 20: 52 whole profiles, every cofactor

Rows (clock, depth, exponent) closed by `TriplingUpperClockWordRows.row_sound`: a checked
word from the odd cofactor v of the upper halving run, and one from the cofactor u (empty
from depth six). No residue guard remains on these rows. The first three entries of each
row below are its clock, depth and exponent.
Not covered: (0,2), (25,28), (26,29), (27,30) and all rows of depth 28 to 39.
-/
namespace CollatzConjecture.TriplingClockTwentyWordRows
open TriplingTowerForkRoute TriplingUpperClockWordRows

private def rows : List Row := [
  ⟨20,0,3,18602515,38836,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHOHHI"⟩,
  ⟨20,1,3,10213907,77672,.word "",.word "OOHHOOHOHOHODDIDDIDROOHHHOHOHOHOHOHH"⟩,
  ⟨20,1,4,2705585,25890,.word "",.word "OHOHHHOHOOHOHOHOH"⟩,
  ⟨20,2,4,17385649,51781,.word "",.word "OHOHHHOHOOHOH"⟩,
  ⟨20,2,5,14882875,17260,.word "",.word "OOHOOHHHOOHODDIRH"⟩,
  ⟨20,3,5,12785723,34521,.word "",.word "OOHOOHHHOOHOHOH"⟩,
  ⟨20,3,6,5660009,11507,.word "",.word "OHOOOOHHHHI"⟩,
  ⟨20,4,6,14048617,23014,.word "",.word "OHOOOOHHHH"⟩,
  ⟨20,4,7,5381923,7671,.word "",.word "OOHHH"⟩,
  ⟨20,5,7,9576227,15342,.word "",.word "I"⟩,
  ⟨20,5,8,12978785,5114,.word "",.word "I"⟩,
  ⟨20,6,8,15075937,10228,.word "",.word ""⟩,
  ⟨20,6,9,9918667,3409,.word "",.word ""⟩,
  ⟨20,7,9,1530059,6818,.word "",.word ""⟩,
  ⟨20,7,10,18685337,2272,.word "",.word ""⟩,
  ⟨20,8,10,14491033,4545,.word "",.word ""⟩,
  ⟨20,8,11,13918003,1515,.word "",.word ""⟩,
  ⟨20,9,11,11820851,3030,.word "",.word ""⟩,
  ⟨20,9,12,5338385,1010,.word "",.word ""⟩,
  ⟨20,10,12,13726993,2020,.word "",.word ""⟩,
  ⟨20,10,13,5274715,673,.word "",.word ""⟩,
  ⟨20,11,13,9469019,1346,.word "",.word ""⟩,
  ⟨20,11,14,360137,448,.word "",.word ""⟩,
  ⟨20,12,14,2457289,897,.word "",.word ""⟩,
  ⟨20,12,15,18295363,299,.word "",.word ""⟩,
  ⟨20,13,15,9906755,598,.word "",.word ""⟩,
  ⟨20,13,16,2603201,199,.word "",.word ""⟩,
  ⟨20,14,16,17283265,399,.word "",.word ""⟩,
  ⟨20,14,17,14848747,133,.word "",.word ""⟩,
  ⟨20,15,17,12751595,266,.word "",.word ""⟩,
  ⟨20,15,18,5648633,88,.word "",.word ""⟩,
  ⟨20,16,18,14037241,177,.word "",.word ""⟩,
  ⟨20,16,19,17961043,59,.word "",.word ""⟩,
  ⟨20,17,19,3280979,118,.word "",.word ""⟩,
  ⟨20,17,20,4588913,39,.word "",.word ""⟩,
  ⟨20,18,20,6686065,78,.word "",.word ""⟩,
  ⟨20,18,21,7122043,26,.word "I",.word ""⟩,
  ⟨20,19,21,17607803,52,.word "",.word ""⟩,
  ⟨20,19,22,5170217,17,.word "DDIIIDDDIDDIIRHH",.word ""⟩,
  ⟨20,20,22,975913,35,.word "I",.word ""⟩,
  ⟨20,20,23,9412963,11,.word "DDIIIDDDIDDIIRHHOH",.word ""⟩,
  ⟨20,21,23,7315811,23,.word "IDII",.word ""⟩,
  ⟨20,21,24,16419617,7,.word "DDIIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨20,22,24,5933857,15,.word "DDIIIDDDIDDIIRHH",.word ""⟩,
  ⟨20,22,25,8968459,5,.word "DDIIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨20,23,25,13162763,10,.word "DDIIIDDDIDDIIRHHOH",.word ""⟩,
  ⟨20,23,26,7882841,3,.word "DDIIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨20,24,26,9979993,6,.word "DDIIIDDDIDDIIRHHOHH",.word ""⟩,
  ⟨20,24,27,14511475,2,.word "DDIIIDDDIDDIIRHHOHHHOH",.word ""⟩,
  ⟨20,25,27,6122867,4,.word "DDIIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨20,26,28,16021969,3,.word "DDIIIDDDIDDIIRHHOHHH",.word ""⟩,
  ⟨20,27,29,18622619,2,.word "DDIIIDDDIDDIIRHHOHHHOH",.word ""⟩]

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

#print axioms wordRowAgreement
end CollatzConjecture.TriplingClockTwentyWordRows
