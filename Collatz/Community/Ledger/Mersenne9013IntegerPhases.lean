import Collatz.Community.Ledger.Mersenne9013SignedForest
import Collatz.Community.Ledger.Mersenne9013OriginalRequests

namespace CollatzConjecture.Mersenne9013Forest
open Mersenne9013Sources

def phaseT (a : ℕ) := if a=1 then 11 else 3
def phaseO (a : ℕ) := if a=1 then 7 else 2
def phaseX (a : ℕ) := if a=1 then 0 else 1
def phaseY (a : ℕ) := if a=1 then 3 else 1
def firstLap (a o : ℕ) := (o+phaseO a-1-phaseY a)/phaseO a
def denExp (a n o : ℕ) := phaseT a*firstLap a o-(phaseX a+n)
def numerator (a n o : ℕ) :=
  2^(phaseX a+n-phaseT a*firstLap a o)*3^(phaseY a+phaseO a*firstLap a o-o)

/-- Clears the binary denominator at a nonnegative number of laps after the
least integral ternary phase. The tie at slope 144 requires p>134. -/
theorem no_physical_integer (t l a n o j p : ℕ) (anchor : a=1 ∨ a=2)
    (trace : walk 700 p 0 0=some (a,n,o)) (cap : p ≤ 77*144) (binary : p%16=6)
    (phys : (p+(10+144*l))*2^(denExp a n o)*(2^(phaseT a))^j =
      X t*numerator a n o*(3^(phaseO a))^j)
    (price : numerator a n o*(3^(phaseO a))^j < 144*2^(denExp a n o)*(2^(phaseT a))^j ∨
      (numerator a n o*(3^(phaseO a))^j = 144*2^(denExp a n o)*(2^(phaseT a))^j ∧ 134<p)) : False := by
  let den := 2^(denExp a n o)
  let num := numerator a n o
  have cmp : 2^(phaseT a) < 3^(phaseO a) := by rcases anchor with rfl|rfl <;> decide
  have pos : 0 < num := by dsimp [num,numerator]; positivity
  have pass : (num < 144*den ∨ (num=144*den ∧ 134<p)) ∧
      ((3378688*num)%9=((p+1)*den)%9 ∨ p%9=8) := by
    cases j with
    | zero =>
      simp only [pow_zero,mul_one] at price phys
      refine ⟨price,Or.inl ?_⟩
      have xm := ((mod_X t).of_dvd (show 9 ∣ 3^14 by decide)).mul_right num
      have modp : Nat.ModEq 9 (p+1) (p+(10+144*l)) := by unfold Nat.ModEq; omega
      have step := (modp.mul_right den).symm
      change Nat.ModEq 9 ((p+(10+144*l))*2^(denExp a n o)) ((p+1)*den) at step
      rw [phys] at step
      exact xm.symm.trans step
    | succ j =>
      have lt : (2^(phaseT a))^(j+1) < (3^(phaseO a))^(j+1) :=
        Nat.pow_lt_pow_left (by omega) (by omega)
      have bound : num*(2^(phaseT a))^(j+1) < (144*den)*(2^(phaseT a))^(j+1) :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt pos) (by rcases price with h|⟨h,_⟩; exact h.le; exact h.le)
      refine ⟨Or.inl (Nat.lt_of_mul_lt_mul_right bound),Or.inr ?_⟩
      have nine : 9 ∣ (3^(phaseO a))^(j+1) := by
        have h : 9 ∣ 3^(phaseO a) := by rcases anchor with rfl|rfl <;> decide
        rw [pow_succ]; exact dvd_mul_of_dvd_right h _
      have dl : 9 ∣ (p+(10+144*l))*(den*(2^(phaseT a))^(j+1)) := by
        rw [←Nat.mul_assoc]; exact phys ▸ dvd_mul_of_dvd_right nine _
      have cop : Nat.Coprime 9 (den*(2^(phaseT a))^(j+1)) :=
        ((by decide : Nat.Coprime 9 2).pow_right _).mul_right
          (((by decide : Nat.Coprime 9 2).pow_right _).pow_right _)
      obtain ⟨z,hz⟩ := cop.dvd_of_dvd_mul_right dl
      omega
  have fail := no_integer_gate p cap binary
  rcases anchor with rfl|rfl <;> rw [integerPossible,trace] at fail <;>
    exact (Bool.noConfusion (show true=false from (decide_eq_true pass).symm.trans fail))

end CollatzConjecture.Mersenne9013Forest
