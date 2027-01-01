import Collatz.Community.Ledger.Row314InverseTritWords
import Collatz.Community.Ledger.Row314InverseTritBudget

namespace CollatzConjecture.Row314OriginalInverseTrit3652
open Function
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option exponentiation.threshold 8192

private theorem pos {r t : ℕ} (pr : 2 ≤ r) (pt : 0 < t) : 0 < r*t-1 := by
  have h := Nat.mul_le_mul_left r (show 1 ≤ t from pt)
  rw [Nat.mul_one] at h
  omega

theorem parametric {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b t : ℕ} (n : ℕ) (pn : 1 ≤ n) (below : Below old P b)
    (eqn : 32*b=5+3^(n+2)*t) (fee : 32*(2^2131*2^(n+2)) ≤ 3^(n+2)) : Q P b := by
  have pt : 0 < t := by
    by_contra! bad
    rw [show t=0 by omega,Nat.mul_zero,Nat.add_zero] at eqn
    omega
  have a : 2 ≤ (2:ℕ)^n := calc
    2 = (2:ℕ)^1 := rfl
    _ ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) pn
  have slopes : (2:ℕ)^n ≤ 2^(n+2) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
  have rate := (Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left (2^2131) slopes)).trans fee
  obtain ⟨l,r⟩ := Row314InverseTritWords.paths n pt eqn
  exact Row314InverseTritBudget.from_predecessors inv below
    (pos a pt) (pos (a.trans slopes) pt)
    (Row314InverseTritBudget.cost rate eqn) (Row314InverseTritBudget.cost fee eqn) l r

theorem paths {b t : ℕ} (pt : 0 < t) (eqn : 32*b=5+3^3652*t) :
    shortcutStep^[3655] (2^3650*t-1)=b ∧
    shortcutStep^[3657] (2^3652*t-1)=9*b-1 :=
  Row314InverseTritWords.paths3652 pt eqn

private theorem group_fee (a k : ℕ) :
    32*((2:ℕ)^a*2^k) = 2^(5+(a+k)) :=
  (congrArg (fun z : ℕ => 32*z) (pow_add (2:ℕ) a k).symm).trans
    (pow_add (2:ℕ) 5 (a+k)).symm

private theorem lift_fee (a k n : ℕ) (add : 5+(a+k)=n) (fit : (2:ℕ)^n ≤ 3^k) :
    32*((2:ℕ)^a*2^k) ≤ 3^k :=
  (group_fee a k).le.trans ((congrArg (fun i : ℕ => (2:ℕ)^i) add).le.trans fit)

set_option maxRecDepth 16000 in
theorem price : 32*((2:ℕ)^2131*2^3652) ≤ 3^3652 :=
  lift_fee 2131 3652 5788 (by decide) Row314InverseTritWords.price

theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b t : ℕ} (below : Below old P b) (eqn : 32*b=5+3^3652*t) : Q P b :=
  parametric inv 3650 (by decide) below eqn price

theorem all_lifts {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b : ℕ} (bp : 0 < b) (below : Below old P b) (d : 3^3652 ∣ 32*b-5) : Q P b := by
  obtain ⟨t,ht⟩ := d
  exact original inv below ((show 32*b=5+(32*b-5) by omega).trans
    (congrArg (fun z : ℕ => 5+z) ht))

theorem raw {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (below : Below old P (82+576*u))
    (d : 3^3650 ∣ 291+2048*u) : Q P (82+576*u) := by
  obtain ⟨t,ht⟩ := d
  have scale : (9:ℕ)*3^3650=3^3652 := (pow_add (3:ℕ) 2 3650).symm
  have eqn : 32*(82+576*u)=5+3^3652*t := calc
    32*(82+576*u)=5+9*(291+2048*u) := by ring
    _ = 5+3^3652*t := congrArg (fun z : ℕ => 5+z)
      ((congrArg (fun z : ℕ => 9*z) ht).trans
        ((Nat.mul_assoc 9 (3^3650) t).symm.trans (congrArg (fun z : ℕ => z*t) scale)))
  exact original inv below eqn

#print axioms paths
#print axioms parametric
#print axioms price
#print axioms original
#print axioms all_lifts
#print axioms raw
end CollatzConjecture.Row314OriginalInverseTrit3652
