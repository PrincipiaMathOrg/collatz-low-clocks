import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

open Function

private def clock41PrefixFamily : TriplingAffineCofactorFamily := ⟨81, 19, 2 ^ 26, 9, 1, 1, 0⟩

private theorem clock41PrefixChecked :
    (⟨0, 0, [⟨10962, 6, 0, 3, false, 0, 6, true⟩,
      ⟨87561, 9, 0, 4, false, 6, 9, true⟩], (9, 0)⟩ :
      TriplingAffineCofactorChart).checked clock41PrefixFamily = true := by decide

/-- The two affordable ancestors of the offsets (9y+1) and (27y+1)
compare (9y+1) with (y) over the whole ternary progression. -/
theorem triplingAgreement_of_ninePlusOne_at_residue19 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b y : ℕ} (hr : y % 81 = 19) (hprice : 2 ^ 26 * y ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (9 * y + 1) ↔ P y := by
  simpa only [clock41PrefixFamily, one_mul, add_zero] using
    triplingAgreement_of_affineCofactorChart hp hW clock41PrefixChecked hr (Nat.mod_one _).symm hprice hbelow

private theorem clock41PrefixLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (h : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingAgreement_of_clockFortyOnePrefixAtPrice {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (hprice : 2 ^ 8 * (6731089 + 28697814 * t) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((6731089 + 28697814 * t + 39863) / 19683) ↔ P (1216 + 5184 * t) := by
  let y := 19 + 81 * t
  have hr : y % 81 = 19 := by dsimp [y]; omega
  have hraw : 2 ^ 26 * y ≤ b := (show 2 ^ 26 * y ≤ 2 ^ 8 * (6731089 + 28697814 * t) by
    dsimp [y]
    omega).trans hprice
  have hleft : (6731089 + 28697814 * t + 39863) / 19683 = 2 ^ 1 * (9 * y + 1) := by
    dsimp [y]
    omega
  have hright : 1216 + 5184 * t = 2 ^ 6 * y := by dsimp [y]; omega
  rw [hleft, hright]
  exact (clock41PrefixLabel hp (shortcutFork_halvings 1 _)).trans
    ((triplingAgreement_of_ninePlusOne_at_residue19 hp hW hr hraw hbelow).trans
      (clock41PrefixLabel hp (shortcutFork_halvings 6 _)).symm)

theorem triplingAgreement_of_clockFortyOnePrefix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b t : ℕ} (hprice : 2 ^ 13 * (6731089 + 28697814 * t) ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P ((6731089 + 28697814 * t + 39863) / 19683) ↔ P (1216 + 5184 * t) :=
  triplingAgreement_of_clockFortyOnePrefixAtPrice hp hW
    ((Nat.mul_le_mul_right _ (by decide : (2 : ℕ) ^ 8 ≤ 2 ^ 13)).trans hprice) hbelow

#print axioms triplingAgreement_of_ninePlusOne_at_residue19
#print axioms triplingAgreement_of_clockFortyOnePrefix

end CollatzConjecture
