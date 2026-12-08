import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Community.Ledger.TriplingInitialInterval38

/-! # The zero-class label pays at a charged parent budget

For odd `a`, put `B = 3 + 32a` and `C = 1 + 9a = 2^H u` (`u` odd). If the parent `B` carries
the full charge `W B = 2^20 B`, then `W C ≤ 2^20 C < W B` (compatibility clause 2), so the ranked
agreement below `B` gives `P C ↔ P (9C - 1)`. The `H` halvings give `P C ↔ P u`, and
`38 u ≤ 38 C < W B` lets `TriplingInitialInterval38.initial_interval` pay `u`. Hence
`P (9C - 1) ↔ P 1`, uniformly in the cofactor. -/

namespace CollatzConjecture.ZeroClassChargedLabel

private theorem step_even (x : ℕ) : shortcutStep (2 * x) = x := by
  unfold shortcutStep
  split_ifs with h <;> simp_all [Nat.even_iff] <;> omega

/-- `H` halvings: `P (2^H u) ↔ P u` for any shortcut-invariant `P`. -/
theorem halvings {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ (n u : ℕ), P (2 ^ n * u) ↔ P u := by
  intro n
  induction n with
  | zero => intro u; simp
  | succ n ih =>
    intro u
    rw [show 2 ^ (n + 1) * u = 2 * (2 ^ n * u) by ring, hp (2 * (2 ^ n * u)), step_even]
    exact ih u

theorem zeroClass_label_of_charged {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {a H u : ℕ} (ha : Odd a) (hC : 1 + 9 * a = 2 ^ H * u) (hH : 40 ≤ H) (hu : Odd u)
    (charged : W (3 + 32 * a) = 1048576 * (3 + 32 * a))
    (below : TriplingAgreementBelowWith W P (3 + 32 * a)) :
    P (9 * (1 + 9 * a) - 1) ↔ P 1 := by
  have hcap : W (1 + 9 * a) ≤ 1048576 * (1 + 9 * a) := hW.2.1 _
  have hlt : W (1 + 9 * a) < W (3 + 32 * a) := by rw [charged]; omega
  have hC9 : P (1 + 9 * a) ↔ P (9 * (1 + 9 * a) - 1) :=
    below (1 + 9 * a) (by omega) (by omega) hlt
  have hupos : 0 < u := hu.pos
  have hule : u ≤ 1 + 9 * a := by
    rw [hC]; exact Nat.le_mul_of_pos_left u (pow_pos (by norm_num) H)
  have hsmall : 38 * u < W (3 + 32 * a) := by rw [charged]; omega
  have hpay : P u ↔ P 1 :=
    TriplingInitialInterval38.initial_interval hp hW below hupos hsmall
  have hhalf : P (1 + 9 * a) ↔ P u := by rw [hC]; exact halvings hp H u
  exact hC9.symm.trans (hhalf.trans hpay)

end CollatzConjecture.ZeroClassChargedLabel

#print axioms CollatzConjecture.ZeroClassChargedLabel.zeroClass_label_of_charged
