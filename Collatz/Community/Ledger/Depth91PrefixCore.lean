import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Depth-91 prefix arithmetic core.
   Part lean-cd6cbe083226.  The approved-contact search,
   old(c) < old(B) comparison, component contact and Source
   guards are explicit hypotheses; this file proves the exact
   arithmetic of the stated depth-91 prefix
   t = 2198171504080851633366083956 modulo 2^91 and of its
   lifts, in particular the mod-9 behaviour relevant to the
   approved c = 1 (mod 9) condition. -/

namespace Depth91PrefixCore

/-- The stated depth-91 prefix. -/
def t : Nat := 2198171504080851633366083956

theorem prefix_lt : t < 2 ^ 91 := by decide

theorem prefix_mod9 : t % 9 = 1 := by decide

theorem prefix_mod16 : t % 16 = 4 := by decide

theorem prefix_mod1024 : t % 1024 = 372 := by decide

theorem prefix_even : t % 2 = 0 := by decide

theorem pow91_mod9 : (2 ^ 91) % 9 = 2 := by decide

/-- Mod-9 residue of the `k`-th lift of the prefix. -/
theorem lift_mod9 (k : Nat) : (t + k * 2 ^ 91) % 9 = (1 + k * 2) % 9 :=
  Nat.ModEq.add prefix_mod9 (Nat.ModEq.mul_left k pow91_mod9)

/-- The lift residue is periodic in `k` with period 9. -/
theorem lift_mod9_period (k : Nat) :
    (t + (k + 9) * 2 ^ 91) % 9 = (t + k * 2 ^ 91) % 9 := by
  rw [lift_mod9, lift_mod9]
  omega

/-- Lifts with `k` a multiple of 9 keep the approved residue 1 mod 9. -/
theorem lift_approved_residue (j : Nat) :
    (t + (9 * j) * 2 ^ 91) % 9 = 1 := by
  rw [lift_mod9]
  omega

/-- Assembly with the contact search, old-weight comparison,
    component contact and Source guards explicit. -/
theorem package
    (contact oldLt sourceGuards : Prop)
    (hc : contact) (ho : oldLt) (hs : sourceGuards) :
    contact ∧ oldLt ∧ sourceGuards ∧ t % 9 = 1 ∧ t < 2 ^ 91 :=
  ⟨hc, ho, hs, prefix_mod9, prefix_lt⟩

end Depth91PrefixCore
