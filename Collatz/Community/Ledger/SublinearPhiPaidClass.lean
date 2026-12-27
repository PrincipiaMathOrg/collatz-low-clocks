import Collatz.Community.Ledger.SublinearPhiGainDichotomy
import Collatz.Ledger.MixedResiduesMore

/-! A wholly paid H progression gives genuinely new larger helpers for the class
perturbation. The ordinary merger makes its comparison independent of any Below. -/
namespace CollatzConjecture.SublinearPhiPaidClass

open SublinearPhiGainDichotomy (H SRow VH)

def helper (t : ℕ) : ℕ := 20242 + 589824*t

theorem helper_in_H (t : ℕ) : H (helper t) := by
  change (20242+589824*t)%576=82
  rw [show 20242+589824*t=82+576*(35+1024*t) by ring]
  omega

theorem merger (t : ℕ) :
    shortcutStep^[16] (helper t) = 2027+59049*t ∧
    shortcutStep^[16] (9*helper t-1) = 2027+59049*t := by
  have left : helper t = 20242+2^16*(9*t) := by unfold helper; ring
  have right : 9*helper t-1 = 182177+2^16*(81*t) := by
    have value : 9*helper t = (182177+2^16*(81*t))+1 := by unfold helper; ring
    rw [value, Nat.add_sub_cancel]
  constructor
  · rw [left, shortcutIterate_add_pow,
      show shortcutStep^[16] 20242=2027 by decide +kernel,
      show shortcutSlope 16 20242=6561 by decide +kernel]
    ring
  · rw [right, shortcutIterate_add_pow,
      show shortcutStep^[16] 182177=2027 by decide +kernel,
      show shortcutSlope 16 182177=729 by decide +kernel]
    ring

private theorem lift_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv (shortcutStep^[k] n))

theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    P (helper t) ↔ P (9*helper t-1) := by
  have h := merger t
  have contact := h.1.trans h.2.symm
  have other := lift_label inv 16 (9*helper t-1)
  rw [← contact] at other
  exact (lift_label inv 16 _).trans other.symm

/-- Every sufficiently large buyer in the containing sparse row has a larger,
cheaper helper with a direct merger, and the prescribed minimum excess is arbitrary. -/
theorem paid_gain {B : ℕ} (row : SRow B) (N : ℕ)
    (large : (N+589824+1)^2 ≤ B) : ∃ t : ℕ,
      B < helper t ∧ N < helper t-B ∧ VH (helper t) < VH B ∧
      (∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → (P (helper t) ↔ P (9*helper t-1))) := by
  let offset := B+N-20242
  let remainder := offset%589824
  let q := offset/589824
  let t := q+1
  have reserve : N+589824+1 ≤ B := calc
    _ ≤ (N+589824+1)^2 := Nat.le_self_pow (by decide) _
    _ ≤ B := large
  have split : B+N = 20242 + (589824*q+remainder) := calc
    _ = offset + 20242 := (Nat.sub_add_cancel (show 20242 ≤ B+N by omega)).symm
    _ = (remainder+589824*q)+20242 :=
      congrArg (fun n => n+20242) (Nat.mod_add_div offset 589824).symm
    _ = _ := by
      rw [Nat.add_comm remainder (589824*q), Nat.add_comm (589824*q+remainder) 20242]
  have rem_lt : remainder < 589824 := Nat.mod_lt offset (by decide)
  have step : remainder + (589824-remainder) = 589824 := Nat.add_sub_of_le rem_lt.le
  have placed : helper t = B+N+(589824-remainder) := calc
    _ = 20242 + 589824*q + 589824 := by dsimp only [helper, t]; ring
    _ = (20242+(589824*q+remainder))+(589824-remainder) := by
      simp only [Nat.add_assoc, step]
    _ = _ := by rw [← split]
  have order : B < helper t := by rw [placed]; omega
  have gap : N < helper t-B := by rw [placed]; omega
  have upper : helper t-B ≤ N+589824 := by rw [placed]; omega
  have root : N+589824+1 ≤ Nat.sqrt (helper t) := Nat.le_sqrt'.mpr (large.trans order.le)
  exact ⟨t, order, gap, (SublinearPhiGainDichotomy.discount_gain_iff row (helper_in_H t) order.le).2
    (by omega), fun P inv => paid (P := P) inv t⟩

/-- A shorter direct meeting at another gained helper for the original sample buyer. -/
theorem paid_sample :
    let B := SublinearPhiGainDichotomy.exampleBuyer
    let c := 3892333330
    H c ∧ c-B = 19368 ∧ VH c < VH B ∧
      shortcutStep^[19] c = 146127314 ∧ shortcutStep^[19] (9*c-1) = 146127314 := by
  decide +kernel

#print axioms helper_in_H
#print axioms merger
#print axioms paid
#print axioms paid_gain
#print axioms paid_sample
end CollatzConjecture.SublinearPhiPaidClass
