import Collatz.Ledger.HLScopePrice
import Collatz.Ledger.HLScopeScore

/-!
# A single weighted score for escaping packet inputs
-/

namespace CollatzConjecture.HLScopeWeighted

open HLScopePrice Function

open Classical in
noncomputable def weight (m : ℕ) : ℕ := if Tagged m then 28 else 27

theorem bounds (x : ℕ) : 27 ≤ (weight x : ℝ) ∧ (weight x : ℝ) ≤ 28 := by
  unfold weight
  split <;> norm_num

structure Least (m : ℕ) : Prop where
  pos : 0 < m
  escapes : HasUnboundedOrbit m
  minimal : ∀ y, 0 < y → HasUnboundedOrbit y →
    (weight m : ℝ) * shortcutLimitScore m ≤ (weight y : ℝ) * shortcutLimitScore y

variable {m y : ℕ}

theorem exists_least {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ m, Least m := by
  obtain ⟨m,hp,he,h⟩ := HLScopeScore.exists_weighted (fun x => (weight x : ℝ))
    (fun x => le_trans (by norm_num : (1:ℝ) ≤ 27) (bounds x).1) hn hu
  exact ⟨m,hp,he,h⟩

theorem positive (hy : 0 < y) (he : HasUnboundedOrbit y) : 0 < shortcutLimitScore y :=
  lt_of_lt_of_le (by exact_mod_cast hy : (0:ℝ) < y) (shortcutLimitScore_ge_start hy he)

variable (hm : Least m)
include hm

theorem Least.score_pos : 0 < shortcutLimitScore m := positive hm.pos hm.escapes

theorem Least.weighed (hy : 0 < y) (he : HasUnboundedOrbit y) :
    (weight m : ℝ) * shortcutLimitScore m ≤ 28 * shortcutLimitScore y :=
  (hm.minimal y hy he).trans
    (mul_le_mul_of_nonneg_right (bounds y).2 (positive hy he).le)

theorem Least.floor (hy : 0 < y) (he : HasUnboundedOrbit y) :
    27 * shortcutLimitScore m ≤ 28 * shortcutLimitScore y :=
  (mul_le_mul_of_nonneg_right (bounds m).1 hm.score_pos.le).trans (hm.weighed hy he)

theorem Least.pay (hy : 0 < y) (he : HasUnboundedOrbit y)
    (cheap : 28 * shortcutLimitScore y < 27 * shortcutLimitScore m) : False :=
  (not_lt_of_ge (hm.floor hy he)) cheap

theorem Least.pay_tagged (ht : Tagged m) (hy : 0 < y) (he : HasUnboundedOrbit y)
    (cheap : shortcutLimitScore y < shortcutLimitScore m) : False := by
  have h := hm.weighed hy he
  simp only [weight,ite_eq_left ht,Nat.cast_ofNat] at h
  linarith

theorem Least.pay_untagged (ht : Tagged m) (hg : ¬Tagged y)
    (hy : 0 < y) (he : HasUnboundedOrbit y)
    (cheap : 27 * shortcutLimitScore y < 28 * shortcutLimitScore m) : False := by
  have h := hm.minimal y hy he
  simp only [weight,ite_eq_left ht,ite_eq_right hg,Nat.cast_ofNat] at h
  exact (not_lt_of_ge h) cheap

theorem Least.price_change (hy : 0 < y) (he : HasUnboundedOrbit y)
    (cheap : shortcutLimitScore y < shortcutLimitScore m) : ¬ Tagged m ∧ Tagged y := by
  refine ⟨fun ht => hm.pay_tagged ht hy he cheap,?_⟩
  by_contra hg
  have h := hm.minimal y hy he
  have lo := mul_le_mul_of_nonneg_right (bounds m).1 hm.score_pos.le
  have : 27 * shortcutLimitScore m ≤ (weight y : ℝ) * shortcutLimitScore y := lo.trans h
  simp only [weight,ite_eq_right hg,Nat.cast_ofNat] at this
  linarith

theorem Least.prefix (i : ℕ) : (weight m) * 2^i ≤ 28 * 3^shortcutOddCount i m := by
  have hit : shortcutStep^[0] (shortcutStep^[i] m) = shortcutStep^[i] m := rfl
  have he : HasUnboundedOrbit (shortcutStep^[i] m) := by
    apply (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr
    intro hb
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit m).mp hm.escapes
      ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hit).mp hb)
  obtain ⟨t,ht⟩ := exists_collatzIterate_eq_shortcutIterate i m
  have hy : 0 < shortcutStep^[i] m := ht ▸ iterate_collatzStep_pos hm.pos t
  have le := hm.weighed hy he
  rw [shortcutLimitScore_iterate_eq_gain_mul hm.pos hm.escapes,
    ← mul_assoc] at le
  have u := le_of_mul_le_mul_right le hm.score_pos
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at u
  exact_mod_cast u

theorem Least.critical (i : ℕ) : 27 * 2^i ≤ 28 * 3^shortcutOddCount i m := by
  have h : 27 ≤ weight m := by exact_mod_cast (bounds m).1
  exact (Nat.mul_le_mul_right _ h).trans (hm.prefix i)

theorem Least.tagged_critical (ht : Tagged m) (i : ℕ) :
    2^i ≤ 3^shortcutOddCount i m := by
  have h := hm.prefix i
  rw [weight, ite_eq_left ht] at h
  omega

theorem Least.odd : Odd m := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have h := hm.critical 1
  simp [shortcutOddCount,he] at h

#print axioms exists_least
#print axioms Least.pay
#print axioms Least.pay_tagged
#print axioms Least.pay_untagged
#print axioms Least.price_change
#print axioms Least.critical
#print axioms Least.tagged_critical

end CollatzConjecture.HLScopeWeighted
