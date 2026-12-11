import Collatz.Community.Ledger.OneFamilyReduction

/-! The 183-bit cofinal residual witness of n-4a0d260295 (k = 51147120279914329971540260786679882972526491008197653)
is paid on both arms at the original price K = 196609 at longer clocks: the upper arm at 804 shortcuts
(its forward clock is L = 183), the lower arm at 81. Hence its comparison follows from the comparisons
at all smaller parents. Findings n-4e1cf9e5f9 (part think-7ebf6c3edb32). -/

namespace CollatzConjecture.TriplingResidualWitness183

open CollatzConjecture

def B183 : ℕ := 10 + 144 * 51147120279914329971540260786679882972526491008197653

theorem upper_paid : 196609 * shortcutStep^[804] (9 * B183 - 1) ≤ B183 := by decide +kernel

theorem lower_paid : 196609 * shortcutStep^[81] B183 ≤ B183 := by decide +kernel

theorem upper_pos : 0 < shortcutStep^[804] (9 * B183 - 1) := by decide +kernel

theorem lower_pos : 0 < shortcutStep^[81] B183 := by decide +kernel

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (j x : ℕ), P x ↔ P (shortcutStep^[j] x)
  | 0, _ => Iff.rfl
  | j + 1, x => by
      rw [Function.iterate_succ_apply]
      exact (hp x).trans (iter_iff hp j _)

/-- A paid arm: if `K * T^j(x) ≤ B` with `T^j(x) > 0`, the comparisons at parents below `B` give `P x ↔ P 1`. -/
theorem paid_arm {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (B x j : ℕ)
    (hpos : 0 < shortcutStep^[j] x) (hpay : 196609 * shortcutStep^[j] x ≤ B)
    (hq : ∀ k, 10 + 144 * k < B → (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1))) :
    P x ↔ P 1 :=
  (iter_iff hp j x).trans
    (OneFamilyReduction.invariant_below_of_profile214 hp (shortcutStep^[j] x)
      (fun k hk => hq k (lt_of_lt_of_le hk hpay)) _ hpos le_rfl)

theorem comparison_of_below {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hq : ∀ k, 10 + 144 * k < B183 → (P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1))) :
    P B183 ↔ P (9 * B183 - 1) :=
  (paid_arm hp B183 B183 81 lower_pos lower_paid hq).trans
    (paid_arm hp B183 (9 * B183 - 1) 804 upper_pos upper_paid hq).symm

end CollatzConjecture.TriplingResidualWitness183
