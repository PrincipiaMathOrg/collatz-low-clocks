import Collatz.Community.Ledger.UpperSignedExitRelayCore
import Collatz.Community.Ledger.OriginalSparseSourceWallet
import Collatz.Community.Ledger.ResidualBandExcursionMember

/-!
A relay from an observed upper exit to a smaller positive start. Two suffixes
can have the same signed affine constant even when the signed orbits of their
centres do not meet. The natural-number route identity checks their parities.
The three-step orbit of each of the centres -5, -7, -10 supplies arbitrarily
many repeats on the donor side.
-/

namespace CollatzConjecture.UpperSignedExitRelay

open Function TriplingPhysicalBitHorizonWords
open TriplingOneFamilySparseRequests
open OriginalSparseSourceWallet
open OneFamilyResidual (StepOn)

/-- A certificate is found from a given parent. Both clocks and both suffixes
are free, and the donor is priced at the original source-derived wallet. -/
def UpperReceipt (B : ℕ) : Prop :=
  ∃ (t z e v m d r M : ℕ) (w alt : List Bool),
    shortcutStep^[t] (9*B-1) = 3^e*v-m ∧ m ≤ 3^e*v ∧
    Route w (3^e*v-m) z ∧ w.length = alt.length ∧
    offset w + 3^(odds alt)*M = offset alt + 3^(odds w)*m ∧
    e+odds w = 2*r+d+odds alt ∧ cyclePhase M ∧ M < 3^d*v ∧
    SourceWallet B (2^(3*r)*(3^d*v)-M)

theorem upperLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (sB : TriplingMersenneSupport.S B) (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (receipt : UpperReceipt B) : P (9*B-1) ↔ P 1 := by
  obtain ⟨t,z,e,v,m,d,r,M,w,alt,ex,pos,hw,hlen,off,scale,phase,u,fee⟩ := receipt
  have hm := relay (x := 3^e*v-m) rfl pos hw hlen off scale phase u
  have hfirst := (itinerary hw).1
  have lowpos : 0 < 2^(3*r)*(3^d*v)-M := Nat.sub_pos_of_lt
    (u.trans_le (Nat.le_mul_of_pos_left _ (by positivity)))
  have start := TriplingR3NativeAdapter.labels hp t (9*B-1)
  rw [ex] at start
  have mid := TriplingR3NativeAdapter.labels hp w.length (3^e*v-m)
  rw [hfirst] at mid
  have lower := TriplingR3NativeAdapter.labels hp (alt.length+3*r) (2^(3*r)*(3^d*v)-M)
  rw [hm] at lower
  exact start.trans (mid.trans (lower.symm.trans (label_of_sourceWallet hp sB below lowpos fee)))

def LowerReceipt (B : ℕ) : Prop :=
  ∃ i j y, 0 < y ∧ SourceWallet B y ∧ shortcutStep^[i] B = shortcutStep^[j] y

def Cleared (B : ℕ) : Prop := LowerReceipt B ∧ UpperReceipt B

theorem stepOn : StepOn Cleared := by
  intro P hp B _ sB both below
  obtain ⟨i,j,y,yp,fee,join⟩ := both.1
  have lo := TriplingR3NativeAdapter.labels hp i B
  have donor := TriplingR3NativeAdapter.labels hp j y
  rw [join] at lo
  exact (lo.trans (donor.symm.trans (label_of_sourceWallet hp sB below yp fee))).trans
    (upperLabel hp sB below both.2).symm

def Residual (B : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 B ∧ ¬ Cleared B

theorem collatz_iff_residual : (∀ n, 0 < n → ReachesOne n) ↔ StepOn Residual := by
  rw [TriplingFullHorizonResidual.r4_iff_collatz]
  constructor
  · intro h P hp B pos sB res below
    exact h P hp B pos sB res.1 below
  · intro h P hp B pos sB r4 below
    by_cases both : Cleared B
    · exact stepOn P hp B pos sB both below
    · exact h P hp B pos sB ⟨r4,both⟩ below

/-- The same callback may also be removed from the quadratic band. -/
def BandResidual (B : ℕ) : Prop := TriplingForwardBandResidual.ResidualBand B ∧ ¬ Cleared B

theorem collatz_iff_band_residual : (∀ n, 0 < n → ReachesOne n) ↔ StepOn BandResidual :=
  OriginalSparsePaidUpper.collatz_iff_band_except stepOn

private abbrev excursionParent := ResidualBandExcursionMember.bigParent

set_option maxRecDepth 8192 in
private theorem lower_receipt : LowerReceipt excursionParent := by
  exact ⟨173,0,4443950,by decide,sourceWallet_of_fee (by decide +kernel),by decide +kernel⟩

set_option maxRecDepth 8192 in
private theorem upper_receipt : UpperReceipt excursionParent := by
  exact ⟨436,1591796,2,176867,7,0,1,7,[],[],by decide +kernel,by decide,by rfl,
    rfl,rfl,rfl,Or.inr (Or.inl rfl),by decide,sourceWallet_of_fee (by decide +kernel)⟩

/-- The known excursion parent gives strict inclusion. Its later forward
payment is also the earlier clock-based witness. -/
theorem strict_band :
    TriplingMersenneSupport.S excursionParent ∧
      TriplingForwardBandResidual.ResidualBand excursionParent ∧ ¬ BandResidual excursionParent := by
  obtain ⟨_,sparse,band,_⟩ := ResidualBandExcursionMember.big_member
  exact ⟨sparse,band,fun h => h.2 ⟨lower_receipt,upper_receipt⟩⟩

#print axioms upperLabel
#print axioms collatz_iff_residual
#print axioms collatz_iff_band_residual
#print axioms strict_band

end CollatzConjecture.UpperSignedExitRelay
