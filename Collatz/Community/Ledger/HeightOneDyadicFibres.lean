import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Fibres of an affine map on one dyadic period

For `e ≤ n` and odd `u`, the map `t ↦ (a + 2 ^ e * u * t) % 2 ^ n` on `range (2 ^ n)` hits each
`y < 2 ^ n` with `y % 2 ^ e = a % 2 ^ e` exactly `2 ^ e` times and no other value.  Hence for
`S ⊆ range (2 ^ n)` the number of `t` landing in `S` is `2 ^ e` times the number of such `y` in `S`.

The proof works for any modulus `d * M` and any `u` coprime to `M` (`fibre_count`): the map
`t ↦ (value, t / M)` is injective, which bounds every preimage count from above, and the same
bound on the complement of `S` forces equality because the counts add up to `d * M`.
-/

namespace CollatzConjecture.HeightOneDyadicFibres

open Finset

/-- Every value of the map has the residue of `a` modulo `d`. -/
theorem value_residue (d M a k : ℕ) : (a + d * k) % (d * M) % d = a % d := by
  rw [Nat.mod_mul_right_mod]
  exact Nat.add_mul_mod_self_left a d k

/-- Upper bound, for an arbitrary finite set `S`. -/
theorem fibre_le {d M u : ℕ} (d_pos : 0 < d) (coprime : Nat.Coprime u M) (a : ℕ) (S : Finset ℕ) :
    ((range (d * M)).filter (fun t => (a + d * u * t) % (d * M) ∈ S)).card ≤
      d * (S.filter (fun y => y % d = a % d)).card := by
  calc ((range (d * M)).filter (fun t => (a + d * u * t) % (d * M) ∈ S)).card
      ≤ ((S.filter (fun y => y % d = a % d)) ×ˢ range d).card := by
        apply card_le_card_of_injOn (fun t => ((a + d * u * t) % (d * M), t / M))
        · intro t ht
          have ht' := mem_filter.mp (mem_coe.mp ht)
          refine mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨ht'.2, ?_⟩, mem_range.mpr ?_⟩)
          · show (a + d * u * t) % (d * M) % d = a % d
            rw [Nat.mul_assoc]
            exact value_residue d M a (u * t)
          · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact mem_range.mp ht'.1)
        · intro t _ t' _ h
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          have h3 : d * (u * t) ≡ d * (u * t') [MOD d * M] := by
            have h1' : a + d * u * t ≡ a + d * u * t' [MOD d * M] := h1
            rw [Nat.mul_assoc, Nat.mul_assoc] at h1'
            exact Nat.ModEq.add_left_cancel' a h1'
          have h4 : u * t ≡ u * t' [MOD M] := Nat.ModEq.mul_left_cancel' d_pos.ne' h3
          have h5 : t % M = t' % M :=
            Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.mp coprime) h4
          have h2' : t / M = t' / M := h2
          calc t = M * (t / M) + t % M := (Nat.div_add_mod t M).symm
            _ = M * (t' / M) + t' % M := by rw [h2', h5]
            _ = t' := Nat.div_add_mod t' M
    _ = d * (S.filter (fun y => y % d = a % d)).card := by
        rw [card_product, card_range, Nat.mul_comm]

/-- One residue class modulo `d` has at most `M` members below `d * M`. -/
theorem residue_card_le (d M c : ℕ) :
    ((range (d * M)).filter (fun y => y % d = c)).card ≤ M := by
  calc ((range (d * M)).filter (fun y => y % d = c)).card ≤ (range M).card := by
        apply card_le_card_of_injOn (fun y => y / d)
        · intro y hy
          have hy' := mem_filter.mp (mem_coe.mp hy)
          exact mem_coe.mpr (mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hy'.1)))
        · intro y hy y' hy' h
          have h1 := (mem_filter.mp (mem_coe.mp hy)).2
          have h2 := (mem_filter.mp (mem_coe.mp hy')).2
          have h' : y / d = y' / d := h
          calc y = d * (y / d) + y % d := (Nat.div_add_mod y d).symm
            _ = d * (y' / d) + y' % d := by rw [h', h1, h2]
            _ = y' := Nat.div_add_mod y' d
    _ = M := card_range M

/-- Exact count for any modulus `d * M` and any multiplier `u` coprime to `M`. -/
theorem fibre_count {d M u : ℕ} (d_pos : 0 < d) (coprime : Nat.Coprime u M) (a : ℕ)
    {S : Finset ℕ} (subset : S ⊆ range (d * M)) :
    ((range (d * M)).filter (fun t => (a + d * u * t) % (d * M) ∈ S)).card =
      d * (S.filter (fun y => y % d = a % d)).card := by
  have inside := fibre_le d_pos coprime a S
  have outside := fibre_le d_pos coprime a (range (d * M) \ S)
  have total : ((range (d * M)).filter (fun t => (a + d * u * t) % (d * M) ∈ S)).card +
      ((range (d * M)).filter (fun t => (a + d * u * t) % (d * M) ∈ range (d * M) \ S)).card =
        d * M := by
    have split := card_filter_add_card_filter_not (s := range (d * M))
      (fun t => (a + d * u * t) % (d * M) ∈ S)
    rw [card_range] at split
    have same : (range (d * M)).filter (fun t => (a + d * u * t) % (d * M) ∈ range (d * M) \ S) =
        (range (d * M)).filter (fun t => ¬ (a + d * u * t) % (d * M) ∈ S) := by
      apply filter_congr
      intro t ht
      have pos : 0 < d * M := Nat.lt_of_le_of_lt (Nat.zero_le t) (mem_range.mp ht)
      simp only [mem_sdiff, mem_range, Nat.mod_lt _ pos, true_and]
    rw [same]
    exact split
  have classes : (S.filter (fun y => y % d = a % d)).card +
      ((range (d * M) \ S).filter (fun y => y % d = a % d)).card ≤ M := by
    have split := card_filter_add_card_filter_not
      (s := (range (d * M)).filter (fun y => y % d = a % d)) (fun y => y ∈ S)
    have first : ((range (d * M)).filter (fun y => y % d = a % d)).filter (fun y => y ∈ S) =
        S.filter (fun y => y % d = a % d) := by
      ext y
      have := @subset y
      simp only [mem_filter]
      tauto
    have second : ((range (d * M)).filter (fun y => y % d = a % d)).filter (fun y => ¬ y ∈ S) =
        (range (d * M) \ S).filter (fun y => y % d = a % d) := by
      ext y
      simp only [mem_filter, mem_sdiff]
      tauto
    rw [first, second] at split
    rw [split]
    exact residue_card_le d M (a % d)
  have scaled := Nat.mul_le_mul_left d classes
  rw [Nat.mul_add] at scaled
  exact le_antisymm inside (by linarith)

/-- The number of `t < 2 ^ n` whose image `(a + 2 ^ e * u * t) % 2 ^ n` lies in `S` is `2 ^ e`
times the number of members of `S` in the residue class of `a` modulo `2 ^ e`. -/
theorem affine_fibre_count {n e a u : ℕ} (e_le : e ≤ n) (odd : Odd u) {S : Finset ℕ}
    (subset : S ⊆ range (2 ^ n)) :
    ((range (2 ^ n)).filter (fun t => (a + 2 ^ e * u * t) % 2 ^ n ∈ S)).card =
      2 ^ e * (S.filter (fun y => y % 2 ^ e = a % 2 ^ e)).card := by
  have split : 2 ^ n = 2 ^ e * 2 ^ (n - e) := by rw [← pow_add, Nat.add_sub_cancel' e_le]
  rw [split] at subset ⊢
  exact fibre_count (Nat.pow_pos (by norm_num))
    ((Nat.coprime_two_right.mpr odd).pow_right _) a subset

/-- At most `2 ^ e` values of `t` per member of `S`.  No containment of `S` is needed. -/
theorem affine_fibre_le {n e a u : ℕ} (e_le : e ≤ n) (odd : Odd u) (S : Finset ℕ) :
    ((range (2 ^ n)).filter (fun t => (a + 2 ^ e * u * t) % 2 ^ n ∈ S)).card ≤
      2 ^ e * S.card := by
  have split : 2 ^ n = 2 ^ e * 2 ^ (n - e) := by rw [← pow_add, Nat.add_sub_cancel' e_le]
  rw [split]
  exact le_trans (fibre_le (Nat.pow_pos (by norm_num))
    ((Nat.coprime_two_right.mpr odd).pow_right _) a S)
    (Nat.mul_le_mul_left _ (card_filter_le _ _))

/-! ## Finite checks -/

/-- Positive control by enumeration of all 256 inputs: `n = 8`, `e = 3`, `a = 7`, `u = 5`. -/
theorem control_enumerated :
    ((range (2 ^ 8)).filter
      (fun t => (7 + 2 ^ 3 * 5 * t) % 2 ^ 8 ∈ ({7, 15, 99} : Finset ℕ))).card = 16 := by
  decide +kernel

/-- The same number from the formula: two of the three members are `7` modulo `8`. -/
theorem control_formula :
    2 ^ 3 * (({7, 15, 99} : Finset ℕ).filter (fun y => y % 2 ^ 3 = 7 % 2 ^ 3)).card = 16 := by
  decide +kernel

/-- The theorem applied to the control. -/
theorem control_from_theorem :
    ((range (2 ^ 8)).filter
      (fun t => (7 + 2 ^ 3 * 5 * t) % 2 ^ 8 ∈ ({7, 15, 99} : Finset ℕ))).card =
      2 ^ 3 * (({7, 15, 99} : Finset ℕ).filter (fun y => y % 2 ^ 3 = 7 % 2 ^ 3)).card :=
  affine_fibre_count (by norm_num) (by decide) (by decide)

/-- Negative control: with the even multiplier `u = 2` and `S = {7}` the count is 16. -/
theorem even_multiplier_count :
    ((range (2 ^ 8)).filter
      (fun t => (7 + 2 ^ 3 * 2 * t) % 2 ^ 8 ∈ ({7} : Finset ℕ))).card = 16 := by
  decide +kernel

/-- So the bound `2 ^ 3 * S.card = 8` fails for an even multiplier: oddness is necessary. -/
theorem even_multiplier_exceeds :
    ¬ ((range (2 ^ 8)).filter
      (fun t => (7 + 2 ^ 3 * 2 * t) % 2 ^ 8 ∈ ({7} : Finset ℕ))).card ≤
        2 ^ 3 * ({7} : Finset ℕ).card := by
  decide +kernel

/-- The even multiplier is covered by the general statement with `d = 2 ^ 4`, `u = 1`. -/
theorem even_multiplier_from_general :
    ((range (2 ^ 4 * 2 ^ 4)).filter
      (fun t => (7 + 2 ^ 4 * 1 * t) % (2 ^ 4 * 2 ^ 4) ∈ ({7} : Finset ℕ))).card =
      2 ^ 4 * (({7} : Finset ℕ).filter (fun y => y % 2 ^ 4 = 7 % 2 ^ 4)).card :=
  fibre_count (by norm_num) (Nat.coprime_one_left _) 7 (by decide)

#print axioms affine_fibre_count
#print axioms affine_fibre_le
#print axioms fibre_count
#print axioms fibre_le
#print axioms control_enumerated
#print axioms even_multiplier_exceeds

end CollatzConjecture.HeightOneDyadicFibres
