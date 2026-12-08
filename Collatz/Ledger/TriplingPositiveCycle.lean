import Collatz.Ledger.TriplingJointRank
import Collatz.Ledger.TriplingMinusTwentySixExit

namespace CollatzConjecture

open Function

private theorem positiveCycle_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j a b : ℕ} (h : shortcutStep^[j] a = b) : P a ↔ P b := by
  subst b
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem positiveCycle_affine (n a u x v s k : ℕ)
    (hs : 2 ^ n * u = s) (ha : shortcutStep^[n] a = x)
    (hv : shortcutSlope n a * u = v) :
    shortcutStep^[n] (a + s * k) = x + v * k := by
  rw [← hs, mul_assoc, shortcutIterate_add_pow, ha, ← mul_assoc, hv]

private theorem positiveCycle_avoid {n m d r : ℕ} (hm : d ∣ m)
    (h : n % d ≠ r % d) : n % m ≠ r := by
  intro heq
  apply h
  rw [← Nat.mod_mod_of_dvd n hm, heq]

private theorem positiveCycle_weight_eq {n d : ℕ} (hm : d ∣ 1099511627776)
    (h0 : n % d ≠ 0 % d) (h8 : n % d ≠ 1099511627768 % d)
    (h17 : n % d ≠ 1099511627759 % d) (h1 : n % d ≠ 1099511627775 % d)
    (ht1 : n % 4782969 ≠ 1) (ht17 : n % 4782969 ≠ 4782952) :
    jointTriplingWeight n = n := by
  simp [jointTriplingWeight, ht1, ht17, positiveCycle_avoid hm h0,
    positiveCycle_avoid hm h8, positiveCycle_avoid hm h17, positiveCycle_avoid hm h1]

private theorem positiveCycle_weight_ge (b : ℕ) : b ≤ jointTriplingWeight b := by
  unfold jointTriplingWeight
  split_ifs <;> omega

private theorem positiveCycle_shortChart {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (hk : (1 + 144 * k) % 1594323 ≠ 1)
    (hbelow : JointTriplingAgreementBelow P (1 + 144 * k)) :
    P (1 + 144 * k) ↔ P (9 * (1 + 144 * k) - 1) := by
  have h4 : (1 + 108 * k) % 4 = 1 := by omega
  have h27 : (1 + 108 * k) % 27 = 1 := by omega
  have ht1 : (1 + 108 * k) % 4782969 ≠ 1 := by
    intro heq
    have h := Nat.mod_add_div (1 + 108 * k) 4782969
    rw [heq] at h
    have hh : 1 + 144 * k = 1 + 1594323 * (4 * ((1 + 108 * k) / 4782969)) := by omega
    apply hk
    rw [hh, Nat.add_mod, Nat.mul_mod]
    simp
  have hw : jointTriplingWeight (1 + 108 * k) = 1 + 108 * k := by
    apply positiveCycle_weight_eq (d := 4) (by decide) <;> simp [h4]
    · exact ht1
    · exact positiveCycle_avoid (d := 27) (by decide) (by rw [h27]; decide)
  have hc : P (1 + 108 * k) ↔ P (9 * (1 + 108 * k) - 1) := by
    apply hbelow _ (by omega) (by omega)
    rw [hw]
    exact lt_of_lt_of_le (by omega) (positiveCycle_weight_ge _)
  have ha := positiveCycle_affine 2 1 36 1 108 144 k (by decide) (by decide) (by decide)
  have hb := positiveCycle_affine 4 8 81 2 243 1296 k (by decide) (by decide) (by decide)
  have hh := positiveCycle_affine 2 8 243 2 243 972 k (by decide) (by decide) (by decide)
  rw [show 9 * (1 + 108 * k) - 1 = 8 + 972 * k by omega] at hc
  rw [show 9 * (1 + 144 * k) - 1 = 8 + 1296 * k by omega]
  exact (positiveCycle_label hp ha).trans
    (hc.trans ((positiveCycle_label hp hh).trans (positiveCycle_label hp hb).symm))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem positiveCycle_longChart {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (hbelow : JointTriplingAgreementBelow P (1 + 9895604649984 * k)) :
    P (1 + 9895604649984 * k) ↔ P (9 * (1 + 9895604649984 * k) - 1) := by
  by_cases hk : k = 0
  · subst k
    exact (positiveCycle_label hp (j := 3) (a := 8) (b := 1) (by decide)).symm
  have hd32 : (172 + 8916100448256 * k) % 32 = 12 := by omega
  have hd81 : (172 + 8916100448256 * k) % 81 = 10 := by omega
  have hw : jointTriplingWeight (172 + 8916100448256 * k) = 172 + 8916100448256 * k := by
    apply positiveCycle_weight_eq (d := 32) (by decide) <;> try simp [hd32]
    · exact positiveCycle_avoid (d := 81) (by decide) (by rw [hd81]; decide)
    · exact positiveCycle_avoid (d := 81) (by decide) (by rw [hd81]; decide)
  have hc : P (172 + 8916100448256 * k) ↔ P (9 * (172 + 8916100448256 * k) - 1) := by
    apply hbelow _ (by omega) (by omega)
    rw [hw]
    exact lt_of_lt_of_le (by omega) (positiveCycle_weight_ge _)
  have h1 := positiveCycle_affine 38 1 36 1 41841412812 9895604649984 k
    (by decide) (by decide) (by decide)
  have h2 := positiveCycle_affine 40 8 81 2 94143178827 89060441849856 k
    (by decide) (by decide) (by decide)
  have h3 := positiveCycle_affine 22 172 2125764 1 41841412812 8916100448256 k
    (by decide) (by decide) (by decide)
  have h4 := positiveCycle_affine 22 1547 19131876 8 376572715308 80244904034304 k
    (by decide) (by decide) (by decide)
  have h5 := positiveCycle_affine 2 8 94143178827 2 94143178827 376572715308 k
    (by decide) (by decide) (by decide)
  rw [show 9 * (172 + 8916100448256 * k) - 1 = 1547 + 80244904034304 * k by omega] at hc
  rw [show 9 * (1 + 9895604649984 * k) - 1 = 8 + 89060441849856 * k by omega]
  exact (positiveCycle_label hp h1).trans ((positiveCycle_label hp h3).symm.trans
    (hc.trans ((positiveCycle_label hp h4).trans
      ((positiveCycle_label hp h5).trans (positiveCycle_label hp h2).symm))))

/-- The short positive-cycle return and the long return with the attached witness. -/
def TriplingPositiveCycleProgression (b : ℕ) : Prop :=
  (b % 144 = 1 ∧ b % 1594323 ≠ 1) ∨ b % 9895604649984 = 1

theorem triplingAgreement_of_positiveCycleProgression {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (h : TriplingPositiveCycleProgression b) (hbelow : JointTriplingAgreementBelow P b) :
    P b ↔ P (9 * b - 1) := by
  rcases h with ⟨h144, hternary⟩ | hlong
  · have he : 1 + 144 * (b / 144) = b := by
      rw [← h144]
      exact Nat.mod_add_div b 144
    have hr := positiveCycle_shortChart hp (b / 144)
    rw [he] at hr
    exact hr hternary hbelow
  · have he : 1 + 9895604649984 * (b / 9895604649984) = b := by
      rw [← hlong]
      exact Nat.mod_add_div b 9895604649984
    have hr := positiveCycle_longChart hp (b / 9895604649984)
    rw [he] at hr
    exact hr hbelow

/-- Exhausting the complement of the charged, reserved and positive-cycle cases suffices. -/
theorem collatz_of_jointTriplingPositiveCycleComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ JointTriplingCharged b →
      ¬ TriplingBudgetProgression b → ¬ TriplingPositiveCycleProgression b →
      JointTriplingAgreementBelow ReachesOne b → (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_jointTriplingBudgetComplement ?_ n hn
  intro b hb hb9 hcharged hreserve hbelow
  by_cases h : TriplingPositiveCycleProgression b
  · exact triplingAgreement_of_positiveCycleProgression hp h hbelow
  · exact hs b hb hb9 hcharged hreserve h hbelow

#print axioms triplingAgreement_of_positiveCycleProgression
#print axioms collatz_of_jointTriplingPositiveCycleComplement

/-- The two new returns and the earlier families share the same induction order. -/
theorem collatz_of_jointTriplingReturnComplement
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ JointTriplingCharged b →
      ¬ TriplingBudgetProgression b → ¬ TriplingPositiveCycleProgression b →
      b % 301989888 ≠ 20053990 → JointTriplingAgreementBelow ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9 * b - 1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply collatz_of_jointTriplingPositiveCycleComplement ?_ n hn
  intro b hb hb9 hcharged hreserve hcycle hbelow
  by_cases he : b % 301989888 = 20053990
  · exact triplingAgreement_of_jointMinusTwentySixExit hp he hbelow
  · exact hs b hb hb9 hcharged hreserve hcycle he hbelow

#print axioms collatz_of_jointTriplingReturnComplement

end CollatzConjecture
