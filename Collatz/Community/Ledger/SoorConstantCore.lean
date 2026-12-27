import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- S/oor constant conditional EQr: arithmetic core.
   Part lean-ce943b57caac.  Per-ray ballot equidistribution,
   the EQr equivalence, Theta substitution and UF-mix input
   are explicit hypotheses; this file proves the exact
   constant arithmetic for the stated discrete value
   0.58415 and the f = 5 ballot modulus, cleared of
   denominators. -/

namespace SoorConstantCore

/-- The stated discrete constant 0.58415 = 11683/20000,
    cleared of denominators. -/
theorem constant_cleared : 58415 * 20000 = 11683 * 100000 := by decide

/-- The constant lies strictly between 58/100 and 59/100,
    cleared of denominators. -/
theorem constant_bracket :
    58 * 100000 < 58415 * 100 ∧ 58415 * 100 < 59 * 100000 := by decide

/-- Ballot modulus at f = 5. -/
theorem ballot_modulus : 3 ^ 5 = 243 := by decide

/-- Residues modulo the f = 5 ballot modulus are below 243. -/
theorem residue_lt (x : Nat) : x % 3 ^ 5 < 243 := by
  have h : x % 3 ^ 5 < 3 ^ 5 := Nat.mod_lt x (by decide)
  omega

/-- Dominance transport: a bound dominated at one scale
    stays dominated at any larger scale. -/
theorem dominates_transport {a b c : Nat} (h : a ≤ b) (hb : b ≤ c) :
    a ≤ c :=
  Nat.le_trans h hb

/-- Assembly with equidistribution equivalence, Theta
    substitution and UF-mix input explicit. -/
theorem package
    (equidistribution theta ufMix : Prop)
    (he : equidistribution) (ht : theta) (hu : ufMix) :
    equidistribution ∧ theta ∧ ufMix ∧ 3 ^ 5 = 243 :=
  ⟨he, ht, hu, ballot_modulus⟩

end SoorConstantCore
