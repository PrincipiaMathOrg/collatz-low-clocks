import Collatz.Community.Ledger.ComplementaryArcGraph
import Collatz.Community.Routes.ArcResiduePacking

/-!
# Canonical finite-residue form of complementary-arc packing

This transports the existing ComplementaryArcGraph theorem from modular
integers to canonical representatives in Fin m. It discharges the exact
ArcResiduePacking route target without repeating the graph-counting proof.
-/

namespace CollatzConjecture.ArcResiduePacking

/-- Canonical finite residues preserve the nonzero displacement and the two
forbidden forward differences used by the modular graph theorem. -/
theorem fin_avoidance (m τ k : ℕ) (hτ : 0 < τ) (hτm : τ < m)
    (B : Fin k → Fin m) (hinj : Function.Injective B)
    (hforward : ∀ i j : Fin k, i.val < j.val →
      (B j).val ≠ ((B i).val + τ) % m) :
    (τ : ZMod m) ≠ 0 ∧
      ∀ i j : Fin k, i < j →
        ((B j).val : ZMod m) - ((B i).val : ZMod m) ≠ 0 ∧
        ((B j).val : ZMod m) - ((B i).val : ZMod m) ≠ (τ : ZMod m) := by
  constructor
  · intro he
    have hz : τ = 0 := by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hτm] using
        congrArg (fun x : ZMod m => x.val) he
    exact hτ.ne' hz
  · intro i j hij
    constructor
    · intro he
      have hc : ((B j).val : ZMod m) = ((B i).val : ZMod m) := sub_eq_zero.mp he
      have hv := congrArg (fun x : ZMod m => x.val) hc
      rw [ZMod.val_natCast_of_lt (B j).isLt,
        ZMod.val_natCast_of_lt (B i).isLt] at hv
      have hji : j = i := hinj (Fin.ext hv)
      exact (ne_of_gt hij) hji
    · intro he
      have hc : ((B j).val : ZMod m) = ((B i).val : ZMod m) + (τ : ZMod m) := by
        simpa only [add_comm] using (sub_eq_iff_eq_add.mp he)
      have hv := congrArg (fun x : ZMod m => x.val) hc
      rw [ZMod.val_natCast_of_lt (B j).isLt, ← Nat.cast_add, ZMod.val_natCast] at hv
      exact hforward i j hij hv


/-- Exact canonical-residue formulation of the G21 packing bound. -/
theorem card_le_sub_gcd (m τ k : ℕ) (hm : 0 < m) (hτ : 0 < τ) (hτm : τ < m)
    (B : Fin k → Fin m) (hinj : Function.Injective B)
    (hforward : ∀ i j : Fin k, i.val < j.val →
      (B j).val ≠ ((B i).val + τ) % m) :
    k ≤ m - Nat.gcd m τ := by
  obtain ⟨htau, havoid⟩ := fin_avoidance m τ k hτ hτm B hinj hforward
  exact ComplementaryArcGraph.card_le_modulus_sub_gcd hm htau
    (fun i => ((B i).val : ZMod m)) havoid

#print axioms fin_avoidance
#print axioms card_le_sub_gcd

end CollatzConjecture.ArcResiduePacking
