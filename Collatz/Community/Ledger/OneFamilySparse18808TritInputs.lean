import Collatz.Community.Ledger.OneFamilySparseMaximumSmallerSender

namespace CollatzConjecture.OneFamilySparse18808TritInputs
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd TriplingMersenneSupport
open private row from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxRecDepth 90000
set_option maxHeartbeats 1200000

private theorem chart0 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(331+2187*j))) :
    Q P (326743752981898+253613523861504*(331+2187*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (331+2187*j) (334115142143+2199023255552*j) 0 25 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(331+2187*j)=428633728795+2821109907456*j by omega]
  exact (row 428633728795 2821109907456 0 428633728795 2821109907456 j (by decide +kernel) (by decide +kernel)).trans
    (row 334115142143 2199023255552 25 428633728795 2821109907456 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart1 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(1746+2187*j))) :
    Q P (326743752981898+253613523861504*(1746+2187*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (1746+2187*j) (1756894248959+2199023255552*j) 0 25 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(1746+2187*j)=2253906028315+2821109907456*j by omega]
  exact (row 2253906028315 2821109907456 0 2253906028315 2821109907456 j (by decide +kernel) (by decide +kernel)).trans
    (row 1756894248959 2199023255552 25 2253906028315 2821109907456 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart2 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(8886+19683*j))) :
    Q P (326743752981898+253613523861504*(8886+19683*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (8886+19683*j) (7943241890815+17592186044416*j) 0 28 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(8886+19683*j)=11464113956635+25389989167104*j by omega]
  exact (row 11464113956635 25389989167104 0 11464113956635 25389989167104 j (by decide +kernel) (by decide +kernel)).trans
    (row 7943241890815 17592186044416 28 11464113956635 25389989167104 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart3 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(5895+59049*j))) :
    Q P (326743752981898+253613523861504*(5895+59049*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (5895+59049*j) (7026611910655+70368744177664*j) 0 30 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(5895+59049*j)=7605888198427+76169967501312*j by omega]
  exact (row 7605888198427 76169967501312 0 7605888198427 76169967501312 j (by decide +kernel) (by decide +kernel)).trans
    (row 7026611910655 70368744177664 30 7605888198427 76169967501312 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart4 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(46676+59049*j))) :
    Q P (326743752981898+253613523861504*(46676+59049*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (46676+59049*j) (55625364748287+70368744177664*j) 0 30 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(46676+59049*j)=60211138832155+76169967501312*j by omega]
  exact (row 60211138832155 76169967501312 0 60211138832155 76169967501312 j (by decide +kernel) (by decide +kernel)).trans
    (row 55625364748287 70368744177664 30 60211138832155 76169967501312 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart5 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(51243+59049*j))) :
    Q P (326743752981898+253613523861504*(51243+59049*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (51243+59049*j) (61067862583295+70368744177664*j) 0 30 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(51243+59049*j)=66102318049051+76169967501312*j by omega]
  exact (row 66102318049051 76169967501312 0 66102318049051 76169967501312 j (by decide +kernel) (by decide +kernel)).trans
    (row 61067862583295 70368744177664 30 66102318049051 76169967501312 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart6 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(26044+531441*j))) :
    Q P (326743752981898+253613523861504*(26044+531441*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (26044+531441*j) (27589504507903+562949953421312*j) 4 37 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(26044+531441*j)=33596991776539+685529707511808*j by omega]
  exact (row 33596991776539 685529707511808 4 56694923622911 1156831381426176 j (by decide +kernel) (by decide +kernel)).trans
    (row 27589504507903 562949953421312 37 56694923622911 1156831381426176 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart7 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(49040+531441*j))) :
    Q P (326743752981898+253613523861504*(49040+531441*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (49040+531441*j) (51948929409023+562949953421312*j) 0 33 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(49040+531441*j)=63260569020187+685529707511808*j by omega]
  exact (row 63260569020187 685529707511808 0 63260569020187 685529707511808 j (by decide +kernel) (by decide +kernel)).trans
    (row 51948929409023 562949953421312 33 63260569020187 685529707511808 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart8 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(162571+531441*j))) :
    Q P (326743752981898+253613523861504*(162571+531441*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (162571+531441*j) (172211143204863+562949953421312*j) 0 33 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(162571+531441*j)=209709324805915+685529707511808*j by omega]
  exact (row 209709324805915 685529707511808 0 209709324805915 685529707511808 j (by decide +kernel) (by decide +kernel)).trans
    (row 172211143204863 562949953421312 33 209709324805915 685529707511808 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart9 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(138715+4782969*j))) :
    Q P (326743752981898+253613523861504*(138715+4782969*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (138715+4782969*j) (130613981511679+4503599627370496*j) 1 37 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(138715+4782969*j)=178936394786587+6169767367606272*j by omega]
  exact (row 178936394786587 6169767367606272 1 268404592179881 9254651051409408 j (by decide +kernel) (by decide +kernel)).trans
    (row 130613981511679 4503599627370496 37 268404592179881 9254651051409408 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart10 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(944930+4782969*j))) :
    Q P (326743752981898+253613523861504*(944930+4782969*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (944930+4782969*j) (889738611752959+4503599627370496*j) 2 38 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(944930+4782969*j)=1218909473908507+6169767367606272*j by omega]
  exact (row 1218909473908507 6169767367606272 2 2742546316294142 13881976577114112 j (by decide +kernel) (by decide +kernel)).trans
    (row 889738611752959 4503599627370496 38 2742546316294142 13881976577114112 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart11 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(3792983+4782969*j))) :
    Q P (326743752981898+253613523861504*(3792983+4782969*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (3792983+4782969*j) (3571439126544383+4503599627370496*j) 0 36 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(3792983+4782969*j)=4892741451622171+6169767367606272*j by omega]
  exact (row 4892741451622171 6169767367606272 0 4892741451622171 6169767367606272 j (by decide +kernel) (by decide +kernel)).trans
    (row 3571439126544383 4503599627370496 36 4892741451622171 6169767367606272 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart12 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(3954226+4782969*j))) :
    Q P (326743752981898+253613523861504*(3954226+4782969*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (3954226+4782969*j) (3723264052592639+4503599627370496*j) 0 36 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(3954226+4782969*j)=5100736067446555+6169767367606272*j by omega]
  exact (row 5100736067446555 6169767367606272 0 5100736067446555 6169767367606272 j (by decide +kernel) (by decide +kernel)).trans
    (row 3723264052592639 4503599627370496 36 5100736067446555 6169767367606272 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart13 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(4276712+4782969*j))) :
    Q P (326743752981898+253613523861504*(4276712+4782969*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (4276712+4782969*j) (4026913904689151+4503599627370496*j) 0 36 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(4276712+4782969*j)=5516725299095323+6169767367606272*j by omega]
  exact (row 5516725299095323 6169767367606272 0 5516725299095323 6169767367606272 j (by decide +kernel) (by decide +kernel)).trans
    (row 4026913904689151 4503599627370496 36 5516725299095323 6169767367606272 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart14 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(4760441+4782969*j))) :
    Q P (326743752981898+253613523861504*(4760441+4782969*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (4760441+4782969*j) (4482388682833919+4503599627370496*j) 0 36 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(4760441+4782969*j)=6140709146568475+6169767367606272*j by omega]
  exact (row 6140709146568475 6169767367606272 0 6140709146568475 6169767367606272 j (by decide +kernel) (by decide +kernel)).trans
    (row 4482388682833919 4503599627370496 36 6140709146568475 6169767367606272 j (by decide +kernel) (by decide +kernel)).symm

private theorem chart15 (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ k,P k ↔ P (shortcutStep k))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*(7501142+14348907*j))) :
    Q P (326743752981898+253613523861504*(7501142+14348907*j)) := by
  apply OneFamilySparseMaximumSmallerSender.original18808_of_smaller (7501142+14348907*j) (9417343388811263+18014398509481984*j) 2 40 inv below (by omega) (by omega)
  left
  rw [show 1661904667+1289945088*(7501142+14348907*j)=9676062939195163+18509302102818816*j by omega]
  exact (row 9676062939195163 18509302102818816 2 21771141613189118 41645929731342336 j (by decide +kernel) (by decide +kernel)).trans
    (row 9417343388811263 18014398509481984 40 21771141613189118 41645929731342336 j (by decide +kernel) (by decide +kernel)).symm

def Accepted (u : ℕ) : Prop :=
  u%2187=331 ∨
  u%2187=1746 ∨
  u%19683=8886 ∨
  u%59049=5895 ∨
  u%59049=46676 ∨
  u%59049=51243 ∨
  u%531441=26044 ∨
  u%531441=49040 ∨
  u%531441=162571 ∨
  u%4782969=138715 ∨
  u%4782969=944930 ∨
  u%4782969=3792983 ∨
  u%4782969=3954226 ∨
  u%4782969=4276712 ∨
  u%4782969=4760441 ∨
  u%14348907=7501142

theorem original18808 (u : ℕ) {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (326743752981898+253613523861504*u))
    (selected : Accepted u) : Q P (326743752981898+253613523861504*u) := by
  unfold Accepted at selected
  rcases selected with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · have z : u=331+2187*(u/2187) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart0 (u/2187) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=1746+2187*(u/2187) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart1 (u/2187) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=8886+19683*(u/19683) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart2 (u/19683) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=5895+59049*(u/59049) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart3 (u/59049) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=46676+59049*(u/59049) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart4 (u/59049) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=51243+59049*(u/59049) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart5 (u/59049) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=26044+531441*(u/531441) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart6 (u/531441) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=49040+531441*(u/531441) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart7 (u/531441) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=162571+531441*(u/531441) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart8 (u/531441) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=138715+4782969*(u/4782969) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart9 (u/4782969) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=944930+4782969*(u/4782969) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart10 (u/4782969) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=3792983+4782969*(u/4782969) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart11 (u/4782969) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=3954226+4782969*(u/4782969) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart12 (u/4782969) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=4276712+4782969*(u/4782969) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart13 (u/4782969) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=4760441+4782969*(u/4782969) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart14 (u/4782969) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))
  · have z : u=7501142+14348907*(u/14348907) := by omega
    exact Eq.mp (congrArg (fun k => Q P (326743752981898+253613523861504*k)) z.symm)
      (chart15 (u/14348907) inv (Eq.mp (congrArg (fun k => TriplingAgreementBelowWith V P (326743752981898+253613523861504*k)) z) below))

#print axioms original18808
end CollatzConjecture.OneFamilySparse18808TritInputs
