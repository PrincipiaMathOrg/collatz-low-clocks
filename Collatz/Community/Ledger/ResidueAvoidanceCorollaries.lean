import Collatz.Community.Ledger.LabelledAvoidance
import Collatz.Community.Ledger.ComplementaryArcGraph

namespace CollatzConjecture.ResidueAvoidanceCorollaries

/-- A strictly positive representative below the modulus is a nonzero residue. -/
theorem natCast_ne_zero_of_pos_lt {m tau : ℕ} (hm : 0 < m)
    (htau : 0 < tau) (hlt : tau < m) : (tau : ZMod m) ≠ 0 := by
  let : NeZero m := ⟨by omega⟩
  intro h
  have hv := congrArg (fun x : ZMod m => x.val) h
  have hz : tau = 0 := by
    simpa only [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt hlt] using hv
  omega

/-- The normalized representative form of the audited finite graph bound.
The modular counting proof is reused from its independently owned shared module. -/
theorem card_le_modulus_sub_gcd {m k tau : ℕ} (hm : 0 < m)
    (htau : 0 < tau) (hlt : tau < m) (B : Fin k → ZMod m)
    (hinj : Function.Injective B)
    (havoid : ∀ i j : Fin k, i < j → B j - B i ≠ (tau : ZMod m)) :
    k ≤ m - Nat.gcd m tau := by
  have hz : ∀ i j : Fin k, i < j → B j - B i ≠ 0 := by
    intro i j hij he
    exact (ne_of_gt hij) (hinj (sub_eq_zero.mp he))
  exact ComplementaryArcGraph.card_le_modulus_sub_gcd hm
    (natCast_ne_zero_of_pos_lt hm htau hlt) B
    (fun i j hij => ⟨hz i j hij, havoid i j hij⟩)

/-- Beyond the threshold, an arbitrary residue list has a forward zero or tau difference. -/
theorem exists_forward_difference {m k tau : ℕ} (hm : 0 < m)
    (htau : 0 < tau) (hlt : tau < m) (B : Fin k → ZMod m)
    (hlarge : m - Nat.gcd m tau < k) :
    ∃ i j : Fin k, i < j ∧
      (B j - B i = 0 ∨ B j - B i = (tau : ZMod m)) :=
  ComplementaryArcGraph.exists_forward_difference hm
    (natCast_ne_zero_of_pos_lt hm htau hlt) B hlarge

#print axioms natCast_ne_zero_of_pos_lt
#print axioms card_le_modulus_sub_gcd
#print axioms exists_forward_difference

end CollatzConjecture.ResidueAvoidanceCorollaries
