import Collatz.Community.Ledger.OriginalPrimitiveTwoContacts

/-! # A smaller ordinary partner for the terminal row-zero source

The new outer ternary center has the same first 21 trits as the original
two-return center. The source needs twelve terminal trits and its five
already fixed binary digits. Its smaller partner shares an ordinary value
after twenty-four and five shortcut steps.
-/
namespace CollatzConjecture.OriginalPrimitiveTerminalPartner

open Function OriginalPrimitiveTwoContacts
open OriginalRowZeroInheritedCallback (rowSource)
local notation "T" => shortcutStep
set_option Elab.async false

abbrev center : ℕ := 83755602451
abbrev upperCenter : ℕ := 753800422058
abbrev terminal : ℕ := 73447362586
abbrev sourceSeed : ℕ := 293789450343
abbrev donorSeed : ℕ := 289835152615

theorem address : center=72776827+8*3^21 ∧ upperCenter=9*center-1 ∧
    3^14*terminal+482*(2187+2048)=2^22*center ∧ sourceSeed=4*terminal-1 := by
  decide +kernel

/-- The donor uses no arithmetic hypothesis other than this residue
and the lower bound on the source. -/
theorem source {n : ℕ} (large : sourceSeed≤n)
    (binary : n ≡ sourceSeed [MOD 32]) (ternary : n ≡ sourceSeed [MOD 3^12]) :
    ∃ z, 0<z ∧ z<n ∧ 531441*z+562569=524288*n ∧ T^[24] z=T^[5] n := by
  have near := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 32 (3^12))).mp
    ⟨binary.symm,ternary.symm⟩
  obtain ⟨t,rfl⟩:=(Nat.modEq_iff_exists_eq_add large).mp near
  refine ⟨donorSeed+2^24*t,by dsimp only [donorSeed];omega,by dsimp only [sourceSeed,donorSeed];omega,
    by dsimp only [sourceSeed,donorSeed];omega,?_⟩
  rw [show 32*3^12*t=2^5*(3^12*t) by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show T^[24] donorSeed=743654546183 by decide +kernel,
    show T^[5] sourceSeed=743654546183 by decide +kernel,
    show shortcutSlope 24 donorSeed=3^16 by decide +kernel,show shortcutSlope 5 sourceSeed=3^4 by decide +kernel]
  omega

/-- Only three terminal binary digits are needed: they give the five
binary digits of its row-zero source. -/
theorem at_terminal {d : ℕ} (large : terminal≤d) (binary : d%8=2)
    (near : d ≡ terminal [MOD 3^12]) :
    ∃ z, 0<z ∧ z<rowSource d ∧ 531441*z+562569=524288*rowSource d ∧
      T^[24] z=T^[5] (rowSource d) := by
  obtain ⟨t,ht⟩:=(Nat.modEq_iff_exists_eq_add large).mp near.symm
  apply source
  · unfold rowSource sourceSeed terminal at *;omega
  · unfold rowSource sourceSeed Nat.ModEq;omega
  · have shape : rowSource d=sourceSeed+3^12*(4*t) := by
      unfold rowSource sourceSeed terminal at *;omega
    rw [shape];exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

theorem at_D {v : ℕ} (near : D v ≡ terminal [MOD 3^12]) :
    ∃ z, 0<z ∧ z<rowSource (D v) ∧ 531441*z+562569=524288*rowSource (D v) ∧
      T^[24] z=T^[5] (rowSource (D v)) :=
  at_terminal (by unfold D d₀ terminal;omega) (by unfold D d₀;omega) near

#print axioms source
#print axioms at_terminal
#print axioms at_D
end CollatzConjecture.OriginalPrimitiveTerminalPartner
