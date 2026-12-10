import Collatz.Community.Ledger.TriplingJoint214PartialCountTools

namespace CollatzConjecture.TriplingJoint214PartialCountBinder
open TriplingProfile214 TriplingJoint214PartialRank
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem piece678 : Tally (H (L 53064337) (L 54244273) (T (L 35988041) (L 35988041))) 95 576 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece679 : Tally (H (H (L 1081602) (L 5375257) (L 32769)) (H (L 6689833) (L 1081602) (H (L 1081602) (L 1081602) (L 86168097))) (H (L 71746657) (L 2425418) (L 229425))) 383 2304 9 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece680 : Tally (H (H (L 2425418) (L 229425) (L 1081602)) (H (L 32769) (L 1081602) (L 5375257)) (H (L 72762714) (L 6689833) (L 1081602))) 1535 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece681 : Tally (H (H (L 68895145) (L 6689833) (L 30317794)) (H (L 229425) (L 30317794) (L 2425418)) (H (L 30317794) (L 5375257) (L 32769))) 959 2304 7 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece682 : Tally (H (H (L 5375257) (L 32769) (L 1081602)) (H (L 1081602) (H (T (L 86561409) (L 6882953)) (L 1081602) (L 1081602)) (L 6689833)) (H (L 2425418) (L 229425) (L 1081602))) 2111 2304 11 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece683 : Tally (H (L 1769897) (L 1999329) (L 1868225)) 191 288 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

private theorem piece684 : Tally (H (L 14817161) (L 14817161) (L 14817161)) 287 288 3 :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tally_s104 : Tally s104 95 96 40 :=
  (tally_three (a:=95) (s:=96) (tally_two (a:=95) (s:=288) piece678 (tally_two (a:=383) (s:=576) (tally_two (a:=383) (s:=1152) piece679 piece680) (tally_two (a:=959) (s:=1152) piece681 piece682))) piece683 piece684)

#print axioms tally_s104

end CollatzConjecture.TriplingJoint214PartialCountBinder
