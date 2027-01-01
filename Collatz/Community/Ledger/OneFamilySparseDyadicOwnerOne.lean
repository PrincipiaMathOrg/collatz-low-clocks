import Collatz.Community.Ledger.HeightOneE4DyadicPort
import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.OneFamilySparseDyadicOwnerOne
open TriplingOneFamilySparseRequests
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct

/-- The shifted original buyer degree for each of the two weight-four coefficients. -/
def degree (v : ℕ) := 10+144*v+224758501911222

private theorem binary_address (base g e v r d c : ℕ) (unit : Nat.Coprime 2 g)
    (align : 2^(e+d) ∣ (base+2^e*g*r+c)) :
    (2^(e+d) ∣ (base+2^e*g*v+c)) ↔ v ≡ r [MOD 2^d] := by
  have raw (w : ℕ) : base+2^e*g*w+c=(base+c)+2^e*(g*w) := by ring
  rw [raw] at align ⊢
  rw [← Nat.modEq_zero_iff_dvd] at align ⊢
  constructor
  · intro h
    have H := Nat.ModEq.add_left_cancel' (base+c) (h.trans align.symm)
    rw [pow_add] at H
    exact Nat.ModEq.cancel_left_of_coprime (unit.pow_left d) (Nat.ModEq.mul_left_cancel' (by positivity) H)
  · intro h
    have H:=((h.mul_left g).mul_left' (2^e)).add_left (base+c)
    rw [←pow_add] at H
    exact H.trans align

theorem reading_iff (v : ℕ) :
    padicValRat 2 (HeightOneE4DyadicPort.charge (degree v) 49)≤0 ↔
      v%35184372088832=29714174482356 := by
  rw [HeightOneE4DyadicPort.charge_selects _ _ (by dsimp [degree];omega)]
  exact binary_address 10 9 4 v 29714174482356 45 224758501911222 (by decide) (by decide)

def buyer (j : ℕ) := 4278841125459274+5066549580791808*j
def issuer (j : ℕ) := 401141355511807+474989023199232*j

theorem physical (j : ℕ) :
    shortcutStep^[5] (buyer j)=issuer j ∧
    shortcutStep^[49] (buyer j)=shortcutStep^[44] (issuer j) ∧
    shortcutStep^[49] (9*buyer j-1)=shortcutStep^[44] (issuer j) := by
  have lb := row 4278841125459274 5066549580791808 5 401141355511807 474989023199232 j
      (by decide) (by decide +kernel)
  have lo := row 4278841125459274 5066549580791808 49 10267484434181487236 12157665459056928801 j
      (by decide) (by decide +kernel)
  have hi := row 38509570129133465 45598946227126272 49 10267484434181487236 12157665459056928801 j
      (by decide) (by decide +kernel)
  have own := row 401141355511807 474989023199232 44 10267484434181487236 12157665459056928801 j
      (by decide) (by decide +kernel)
  have ee : 9*buyer j-1=38509570129133465+45598946227126272*j := by dsimp [buyer];omega
  exact ⟨lb,lo.trans own.symm,(by rw [ee];exact hi.trans own.symm)⟩

/-- A positive two-oldform reading at the original buyer gives the actual comparison. -/
theorem original (v : ℕ) {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (paid : padicValRat 2 (HeightOneE4DyadicPort.charge (degree v) 49)≤0) : Q P (10+144*v) := by
  have addr := (reading_iff v).mp paid
  let j := v/35184372088832
  have eqv : v=29714174482356+35184372088832*j := by
    simpa [addr,j] using (Nat.mod_add_div v 35184372088832).symm
  have eqb : 10+144*v=buyer j := by dsimp [buyer];omega
  rw [eqb]
  obtain ⟨_,l,u⟩ := physical j
  exact move inv (l.trans u.symm)

#print axioms reading_iff
#print axioms physical
#print axioms original
end CollatzConjecture.OneFamilySparseDyadicOwnerOne
