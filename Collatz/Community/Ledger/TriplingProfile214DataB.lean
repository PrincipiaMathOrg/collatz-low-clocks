import Collatz.Community.Ledger.TriplingProfile214Words

/-! Certificate data for profile (2;1,4): subtrees 104–104 of the residue tree over k. -/

namespace CollatzConjecture.TriplingProfile214

def s104 : Cert := (H (T (H (L 53064337) (L 54244273) (T (L 35988041) (L 35988041))) (T (T (H (H (L 1081602) (L 5375257) (L 32769)) (H (L 6689833) (L 1081602) (H (L 1081602) (L 1081602) (L 86168097))) (H (L 71746657) (L 2425418) (L 229425))) (H (H (L 2425418) (L 229425) (L 1081602)) (H (L 32769) (L 1081602) (L 5375257)) (H (L 72762714) (L 6689833) (L 1081602)))) (T (H (H (L 68895145) (L 6689833) (L 30317794)) (H (L 229425) (L 30317794) (L 2425418)) (H (L 30317794) (L 5375257) (L 32769))) (H (H (L 5375257) (L 32769) (L 1081602)) (H (L 1081602) (H (T (L 86561409) (L 6882953)) (L 1081602) (L 1081602)) (L 6689833)) (H (L 2425418) (L 229425) (L 1081602)))))) (H (L 1769897) (L 1999329) (L 1868225)) (H (L 14817161) (L 14817161) (L 14817161)))

theorem leavesB : leafCount s104 = 51 := by decide +kernel

end CollatzConjecture.TriplingProfile214
