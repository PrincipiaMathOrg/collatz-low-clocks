import Collatz.Community.Ledger.TriplingCrossClockSignedFold

namespace CollatzConjecture.TriplingCrossClockSignedFold

/-- Six powers of two between the signed site and the parent pay the
uniform factor 38. A positive preliminary odd run keeps the signed site positive. -/
theorem fundedFoldOfSixHalvings {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {r : Certificate} {b d D h p g u v : ℕ} (cert : r.Valid g p) (hg : 2≤g)
    (base : b=2^d*u) (phase : D=d+2 ∨ D=d+3) (donorPhase : D=h+p)
    (hh : 1≤h) (discount : h+6≤d)
    (hu : 0<u) (oddv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have rank := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have large : 2≤2^h := Nat.pow_le_pow_right (by decide : 0<2) hh
  have leftprice : 38*u<b := by
    rw [base]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^6)
      (Nat.pow_le_pow_right (by decide) (by omega : 6≤d))) hu
  have factor : (2^h)*64≤2^d := by
    simpa only [pow_add,show (2:ℕ)^6=64 by decide] using
      (Nat.pow_le_pow_right (by decide : 0<2) discount)
  have val := Nat.mul_le_mul_right u factor
  rw [Nat.mul_right_comm (2^h) 64 u,←base] at val
  have pos : 2≤2^h*u := large.trans (Nat.le_mul_of_pos_right _ hu)
  exact fundedFold hp hw cert hg base phase donorPhase hu oddv physical below (leftprice.trans_le rank)
    (by omega) ((by clear * - pos val;omega : 38*(2^h*u-1)<b).trans_le rank)

/-- Four accepted clocks reduce directly to the same original parent interval
for every depth with at least one preliminary odd shortcut. -/
theorem fourDeepUpperClocks {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {b d D g u v : ℕ} (base : b=2^d*u) (phase : D=d+2 ∨ D=d+3)
    (clocks : (g=21 ∧ 10≤D) ∨ (g=28 ∧ 14≤D) ∨ (g=31 ∧ 12≤D) ∨ (g=49 ∧ 24≤D))
    (oddv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have hu : 0<u := by
    by_contra! hz
    rw [show u=0 by omega,mul_zero] at physical
    omega
  rcases clocks with ⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩|⟨rfl,hd⟩
  · exact fundedFoldOfSixHalvings hp hw clock21 (by decide) base phase (h:=D-9)
      (by omega) (by omega) (by omega) hu oddv physical below
  · exact fundedFoldOfSixHalvings hp hw clock28 (by decide) base phase (h:=D-13)
      (by omega) (by omega) (by omega) hu oddv physical below
  · exact fundedFoldOfSixHalvings hp hw clock31 (by decide) base phase (h:=D-11)
      (by omega) (by omega) (by omega) hu oddv physical below
  · exact fundedFoldOfSixHalvings hp hw clock49 (by decide) base phase (h:=D-23)
      (by omega) (by omega) (by omega) hu oddv physical below

#print axioms fundedFoldOfSixHalvings
#print axioms fourDeepUpperClocks


end CollatzConjecture.TriplingCrossClockSignedFold
