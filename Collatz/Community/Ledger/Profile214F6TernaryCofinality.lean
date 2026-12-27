import Collatz.Community.Ledger.Profile214F6TernaryPurchases
import Mathlib.FieldTheory.Finite.Basic

namespace CollatzConjecture.Profile214F6TernaryPurchases

open F6Request (Phase PaysAt)
open Profile214GapThreeF6 (mass parent helper)
open OriginalSparseFirstFailure (Sparse)
open OneFamilyChainEndToEnd (V)

set_option maxHeartbeats 1000000

/-- Every ternary index class contains genuine F6 phases of arbitrarily large height. -/
theorem cofinal_phase_in_ternary_class (H s r : ℕ) :
    ∃ j h w, H < h ∧ Phase j h w ∧ j ≡ r [MOD 3^s] := by
  let d := 3^s
  let modulus := 177147*d
  let b := 112019 + 177147*(r%d)
  let w := if b%2=1 then b else b+modulus
  have modPos : 0 < modulus := by dsimp [modulus,d]; positivity
  have modOdd : modulus%2=1 := by
    have odd3 : Odd (3:ℕ) := by decide
    exact Nat.odd_iff.mp ((by decide : Odd (177147:ℕ)).mul odd3.pow)
  have b_le : b ≤ w := by
    change b ≤ (if b%2=1 then b else b+modulus)
    split_ifs
    · exact le_rfl
    · exact Nat.le_add_right _ _
  have bPos : 0 < b := (by decide : 0 < (112019:ℕ)).trans_le (Nat.le_add_right _ _)
  have wPos : 0 < w := bPos.trans_le b_le
  have wOdd : Odd w := by
    apply Nat.odd_iff.mpr
    dsimp only [w]
    split_ifs with parity
    · exact parity
    · have even : b%2=0 := (Nat.mod_two_eq_zero_or_one b).resolve_right parity
      rw [Nat.add_mod, even, modOdd]
  have wModular : w ≡ b [MOD modulus] := by
    dsimp only [w]
    split_ifs <;> simp [Nat.ModEq]
  let k := 8192+256*w+H
  let h := modulus.totient*k
  have high : k ≤ h := Nat.le_mul_of_pos_left k (Nat.totient_pos.mpr modPos)
  have cop : Nat.Coprime 2 modulus :=
    (by decide : Nat.Coprime 2 177147).mul_right ((by decide : Nat.Coprime 2 3).pow_right s)
  have modularPower : 2^h ≡ 1 [MOD modulus] := by
    simpa only [h, pow_mul, one_pow] using (Nat.ModEq.pow_totient cop).pow k
  have modular : b ≡ 2^h*w [MOD modulus] := by
    simpa only [one_mul] using (modularPower.mul wModular).symm
  have b_le_prod : b ≤ 2^h*w := b_le.trans (Nat.le_mul_of_pos_left w (by positivity))
  obtain ⟨z,eq⟩ := (Nat.modEq_iff_exists_eq_add b_le_prod).mp modular
  let j := r%d+d*z
  have shape : mass j = 2^h*w := by
    rw [eq]
    dsimp [mass,j,b,modulus]
    ring
  have wSmall : w ≤ 2^(h/256) := by
    have wh : w ≤ h/256 := by dsimp [k] at high; omega
    have exponential : h/256 < 2^(h/256) := Nat.lt_two_pow_self
    exact wh.trans exponential.le
  refine ⟨j,h,w,by dsimp [k] at high; omega,
    ⟨shape,by dsimp [k] at high; omega,wOdd,wPos,wSmall⟩,?_⟩
  change (r%d+d*z)%d = r%d
  simp

/-- Both payments and failures of this helper purchase occur at unbounded genuine heights. -/
theorem cofinal_original_rank_outcomes (H : ℕ) :
    (∃ j h w, H < h ∧ Phase j h w ∧ Sparse (parent j) ∧ V (helper j) < V (parent j)) ∧
    (∃ j h w, H < h ∧ Phase j h w ∧ Sparse (parent j) ∧ V (parent j) ≤ V (helper j)) := by
  constructor
  · obtain ⟨j,h,w,big,ph,modular⟩ := cofinal_phase_in_ternary_class H 1 1
    have pay : PaysAt j := Or.inl modular
    exact ⟨j,h,w,big,ph,parent_sparse ph,(helper_price_iff ph).mpr pay⟩
  · obtain ⟨j,h,w,big,ph,modular⟩ := cofinal_phase_in_ternary_class H 3 3
    change j%27=3 at modular
    have n3 : j%3=0 := by
      rw [← Nat.mod_mod_of_dvd j (by decide : (3:ℕ)∣27), modular]
    have n9 : j%9=3 := by
      rw [← Nat.mod_mod_of_dvd j (by decide : (9:ℕ)∣27), modular]
    have excluded : ¬ PaysAt j := by
      intro hit
      rcases hit with hit | hit | hit | hit | hit | hit | hit | hit | hit
      · omega
      · omega
      · omega
      · omega
      all_goals
        have bad := congrArg (· % 27) hit
        rw [Nat.mod_mod_of_dvd _ (by decide), modular] at bad
        omega
    exact ⟨j,h,w,big,ph,parent_sparse ph,not_lt.mp (fun lt => excluded ((helper_price_iff ph).mp lt))⟩

#print axioms cofinal_phase_in_ternary_class
#print axioms cofinal_original_rank_outcomes

end CollatzConjecture.Profile214F6TernaryPurchases
