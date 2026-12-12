import Collatz.Community.Ledger.Row314BatchCrossedShield
import Collatz.Community.Ledger.Row314BatchOrbitForest

namespace CollatzConjecture.Row314BatchStrictOrder

open Row314CommonRank (parent Below)
open Row314BatchPointed (Discounted Callback weight)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchOrbitForest (Active Earlier)
open ThreeLowPairRank (Q)
open private ordinary_price marked_price shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

abbrev multiplier : ℕ := Row314CostedPointed.K * 2^30

theorem retained_shield {h} (cb : Callback h) (unmarked : ¬Discounted (parent h)) :
    Shield (parent h) := by
  obtain ⟨res,one⟩ := cb.resolve_right unmarked
  rcases res.1 with ⟨_,shield⟩ | ⟨five,_⟩
  · exact shield
  · have own := one.1
    unfold parent at own
    omega

theorem retained_price {h} (cb : Callback h) (keep : ¬ Discounted (parent h)) :
    weight (parent h)=multiplier*parent h := by
  rw [ordinary_price keep,shield_stock (Row314BatchPointed.only_height_one cb).1 (retained_shield cb keep)]
  exact (Nat.mul_assoc _ _ _).symm

theorem price_cases {h} (cb : Callback h) :
    (Discounted (parent h) ∧ weight (parent h)=parent h) ∨
    (¬ Discounted (parent h) ∧ weight (parent h)=multiplier*parent h) := by
  by_cases marked : Discounted (parent h)
  · exact Or.inl ⟨marked,marked_price marked⟩
  · exact Or.inr ⟨marked,retained_price cb marked⟩

private theorem different (h k : ℕ) : parent h ≠ multiplier*parent k := by
  have eq : multiplier*parent k = 4*(Row314CostedPointed.K*268435456*parent k) := by
    unfold multiplier
    ring
  rw [eq]
  unfold parent
  omega

theorem weight_injective {h k} (hc : Callback h) (kc : Callback k)
    (same : weight (parent h)=weight (parent k)) : h=k := by
  rcases price_cases hc with ⟨_,hp⟩|⟨_,hp⟩ <;> rcases price_cases kc with ⟨_,kp⟩|⟨_,kp⟩
  · rw [hp,kp] at same
    unfold parent at same
    omega
  · exact (different h k (hp.symm.trans (same.trans kp))).elim
  · exact (different k h (kp.symm.trans (same.symm.trans hp))).elim
  · rw [hp,kp] at same
    have pos : 0 < multiplier := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    have eq := Nat.eq_of_mul_eq_mul_left pos same
    unfold parent at eq
    omega

theorem earlier_iff {k h} (kc : Callback k) (hc : Callback h) :
    Earlier k h ↔ weight (parent k)<weight (parent h) := by
  constructor
  · rintro (lt|⟨same,lt⟩)
    · exact lt
    · exact (Nat.ne_of_lt lt (weight_injective kc hc same)).elim
  · exact Or.inl

theorem earlier_below {k h} {P : ℕ → Prop} (kc : Active k) (hc : Active h)
    (prior : Earlier k h) (below : Below weight P (parent h)) : Q P (parent k) :=
  below (parent k) (by unfold parent; omega) (by unfold parent; omega)
    ((earlier_iff kc.2.1 hc.2.1).mp prior)

#print axioms retained_price
#print axioms weight_injective
#print axioms earlier_iff
#print axioms earlier_below
end CollatzConjecture.Row314BatchStrictOrder
