import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

/-- An affine cofactor row indexed by the quotient of the common modulus. -/
structure TriplingAffineCofactorChart where
  precision : ℕ
  index : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

/-- Parameters common to a table of cofactor comparisons. -/
structure TriplingAffineCofactorFamily where
  modulus : ℕ
  residue : ℕ
  price : ℕ
  leftMultiplier : ℕ
  leftOffset : ℕ
  rightMultiplier : ℕ
  rightOffset : ℕ

def TriplingAffineCofactorChart.checked (r : TriplingAffineCofactorChart)
    (f : TriplingAffineCofactorFamily) : Bool :=
  let a := f.residue + f.modulus * r.index
  let s := f.modulus * 2 ^ r.precision
  earlySignedCheck ⟨f.price * a, f.price * s⟩
    ⟨f.rightMultiplier * a + f.rightOffset, f.rightMultiplier * s⟩
    0 r.finish ⟨f.leftMultiplier * a + f.leftOffset, f.leftMultiplier * s⟩ r.path

/-- A selected row joins its two affine arms at every cofactor in its
progression whenever the common price is funded. -/
theorem triplingAgreement_of_affineCofactorChart {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} {f : TriplingAffineCofactorFamily} {r : TriplingAffineCofactorChart}
    (hchecked : r.checked f = true) (hres : w % f.modulus = f.residue)
    (hidx : r.index = (w / f.modulus) % 2 ^ r.precision)
    (hprice : f.price * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (f.leftMultiplier * w + f.leftOffset) ↔ P (f.rightMultiplier * w + f.rightOffset) := by
  let a := f.residue + f.modulus * r.index
  let s := f.modulus * 2 ^ r.precision
  let j := w / f.modulus / 2 ^ r.precision
  have hn : w / f.modulus = r.index + 2 ^ r.precision * j := by
    rw [hidx]
    exact (Nat.mod_add_div _ _).symm
  have hval : w = a + s * j := calc
    w = f.residue + f.modulus * (w / f.modulus) := by
      rw [← hres]
      exact (Nat.mod_add_div _ _).symm
    _ = a + s * j := by rw [hn]; dsimp only [a, s]; ring
  have hbudget : (⟨f.price * a, f.price * s⟩ : EarlySignedAffine).value j ≤ b := by
    change f.price * a + (f.price * s) * j ≤ b
    rw [mul_assoc, ← mul_add, ← hval]
    exact hprice
  have hpath := earlySignedCheck_sound hp hW hchecked j hbudget hbelow
  change (P (f.leftMultiplier * a + f.leftOffset + (f.leftMultiplier * s) * j) ↔
    P (f.rightMultiplier * a + f.rightOffset + (f.rightMultiplier * s) * j)) at hpath
  rw [hval]
  convert hpath using 2 <;> ring

#print axioms triplingAgreement_of_affineCofactorChart

end CollatzConjecture
