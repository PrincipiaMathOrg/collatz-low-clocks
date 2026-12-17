import Collatz.Community.Ledger.WalletPairedAll
import Collatz.Community.Ledger.ThreeLowPairRank
namespace CollatzConjecture.WalletNinefoldOwner
open ThreeLowPairRank (Q)
set_option maxHeartbeats 600000
local notation "T" =>shortcutStep

/-- The two original ports and both homogeneous ports have the SAME six
clocks of lag: no phase change between the two comparisons. -/
theorem clocks (t : ℕ) :
    T^[7] (50+128*t)=T (7+18*t) ∧
    T^[7] (9*(50+128*t)-1)=T (9*(7+18*t)) :=by
  have lo : T^[7] 50=11 ∧ shortcutSlope 7 50=27 :=by decide +kernel
  have hi : T^[7] 449=95 ∧ shortcutSlope 7 449=27 :=by decide +kernel
  have pair : 9*(50+128*t)-1=449+128*(9*t) :=by omega
  constructor
  · calc
      _=T^[7] 50+shortcutSlope 7 50*t :=shortcutIterate_add_pow 7 50 t
      _=T (7+18*t) :=by rw [lo.1,lo.2];unfold shortcutStep;simp only [Nat.even_iff];split_ifs <;> omega
  · rw [pair]
    calc
      _=T^[7] 449+shortcutSlope 7 449*(9*t) :=shortcutIterate_add_pow 7 449 (9*t)
      _=T (9*(7+18*t)) :=by rw [hi.1,hi.2];unfold shortcutStep;simp only [Nat.even_iff];split_ifs <;> omega

private theorem value {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (T x)) (j x : ℕ) : P x ↔ P (T^[j] x) :=by
  induction j with
  | zero => rfl
  | succ j ih => exact ih.trans (by rw [Function.iterate_succ_apply'];exact inv _)

theorem arms {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (T x)) (t : ℕ) :
    (P (50+128*t) ↔ P (7+18*t)) ∧ (P (9*(50+128*t)-1) ↔ P (9*(7+18*t))) :=by
  obtain ⟨lo,hi⟩:=clocks t
  exact ⟨(value inv 7 _).trans ((iff_of_eq (congrArg P lo)).trans (inv _).symm),
    (value inv 7 _).trans ((iff_of_eq (congrArg P hi)).trans (inv _).symm)⟩

theorem homogeneous {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (T x)) (t : ℕ) :
    Q P (50+128*t) ↔ (P (7+18*t) ↔ P (9*(7+18*t))) :=
  iff_congr (arms inv t).1 (arms inv t).2

theorem physical {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (T x)) (v : ℕ) :
    (P (2098+2304*v) ↔ P (295+324*v)) ∧
    (P (9*(2098+2304*v)-1) ↔ P (9*(295+324*v))) :=by
  have h:=arms inv (16+18*v)
  rwa [show 50+128*(16+18*v)=2098+2304*v by ring,show 7+18*(16+18*v)=295+324*v by ring] at h

/-- Finite original graph geometry gives this sharp bound on the *smaller*
homogeneous port. At native edges attaining 2O=9c+2 the bound is equality. -/
theorem bound {v c : ℕ} (edge : 2*(2098+2304*v)≤9*c+2) :
    128*(295+324*v)≤81*c+14 ∧ 295+324*v<c :=by omega

#print axioms clocks
#print axioms homogeneous
#print axioms physical
#print axioms bound
end CollatzConjecture.WalletNinefoldOwner
