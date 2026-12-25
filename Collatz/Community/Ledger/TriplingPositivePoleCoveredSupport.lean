import Collatz.Community.Ledger.TriplingPositivePoleActualSupport
import Collatz.Community.Ledger.TriplingMixed214FullRank

/-! Actual original support and the existing full-family comparison on the
same positive-pole progressions. The comparison hypothesis is the original
full-family induction hypothesis, not a sparse-support induction hypothesis.
This does not assert that these progressions exhaust profile214 or S. -/
namespace CollatzConjecture.TriplingPositivePoleCoveredSupport
open TriplingMersenneSupport TriplingOneFamilyMixed214Interval

set_option maxHeartbeats 400000

/-- At every height and in every ternary class, the funded progression contains
arbitrarily large actual original-S parents. Both conclusions use one base. -/
theorem every_ternary_class {H : ℕ} (high : 96 ≤ H) (e r : ℕ) :
    ∃ b : ℕ, b < 4^H*3^e ∧
      (∀ N, ∃ v, N ≤ v ∧ S (10+144*(b+(4^H*3^e)*v))) ∧
      (∀ t : ℕ, let k := b+(4^H*3^e)*t
        k ≡ r [MOD 3^e] ∧ Realizes H k ∧
        (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
          (∀ i : ℕ, 10+144*i < 10+144*k →
            (P (10+144*i) ↔ P (9*(10+144*i)-1))) →
          (P (10+144*k) ↔ P 1) ∧ (P (9*(10+144*k)-1) ↔ P 1))) := by
  obtain ⟨b, bound, all⟩ := TriplingMixed214FullRank.every_ternary_class high e r
  have first : Realizes H b := by simpa using (all 0).2.1
  obtain ⟨w,z,shape,stop⟩ := first
  have phase : 3^(H+2)*w ≡ 1 [MOD 2^H] := by
    rw [stop]
    exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have cofinal := TriplingPositivePoleActualSupport.cofinal_ternary_ray
    high (by omega : 11≤H) (le_refl H) shape phase e
  have square : 2^(H+H)=4^H := by
    rw [pow_add,←Nat.mul_pow]
  refine ⟨b,bound,?_,all⟩
  simpa only [square] using cofinal

/-- The actual supported comparison instances occur beyond every index bound,
in every ternary class, with no assumed table-occurrence premise. -/
theorem cofinal_supported_instances {H : ℕ} (high : 96≤H) (e r N : ℕ) :
    ∃ k, N≤k ∧ k ≡ r [MOD 3^e] ∧ S (10+144*k) ∧ Realizes H k := by
  obtain ⟨b,_,live,all⟩ := every_ternary_class high e r
  obtain ⟨v,hv,hs⟩ := live N
  have positive : 0<4^H*3^e := by positivity
  have one : 1≤4^H*3^e := by omega
  have growth : v≤(4^H*3^e)*v := by
    simpa using Nat.mul_le_mul_right v one
  exact ⟨b+(4^H*3^e)*v,by omega,(all v).1,hs,(all v).2.1⟩

#print axioms every_ternary_class
#print axioms cofinal_supported_instances
end CollatzConjecture.TriplingPositivePoleCoveredSupport
