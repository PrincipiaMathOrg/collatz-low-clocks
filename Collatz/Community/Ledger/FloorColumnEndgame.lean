import Collatz.Community.Ledger.FloorCorePeriod
import Collatz.Community.Ledger.NegativeFloorKernelCriterion

namespace CollatzConjecture.FloorColumnEndgame

open FloorCorePeriod NegativeFloorBinarySection NegativeFloorKernelCriterion
open private clock_exists from Collatz.Community.Ledger.NegativeFloorKernelCriterion
open private period_iter from Collatz.Community.Ledger.FloorCorePeriod

theorem core_affine_sample {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G)
    (hG : 1 ≤ G) (L : ℕ) :
    ∃ a b : ℕ, 0 < a ∧ ∀ n : ℕ, coreLabel P G (n+1) ↔ column P G L (a*n+b) := by
  let q := 3^G
  have hq : 3 ≤ q := by simpa [q] using (Nat.pow_le_pow_right (by decide : 0 < 3) hG)
  obtain ⟨k, hk, hd⟩ := clock_exists G L (q-1)
  let d := 2^(k-L)
  have hpos : 0 < d := Nat.two_pow_pos _
  refine ⟨d*q, d*(q-1), Nat.mul_pos hpos (by omega), fun n => ?_⟩
  let x := q*n+(q-1)
  have hd' : 3*(q-1)+2 ≡ x [MOD q] := by
    rw [show 3*(q-1)+2 = 2*q+(q-1) by omega]
    simp [x, Nat.ModEq, Nat.add_mod]
  have hdiv : q ∣ 2^k*x+1 := Nat.modEq_zero_iff_dvd.mp (((hd'.mul_left (2^k)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have hx : q*(n+1)-1 = x := by dsimp [x]; rw [Nat.mul_add_one]; omega
  have label : coreLabel P G (n+1) ↔ P x := by simp [coreLabel, ← hx, q]
  have eqn : 2^(k-L)*x = d*q*n+d*(q-1) := by dsimp [x, d]; ring
  exact label.trans (eqn ▸ section_relay hp floor (x:=x) (by dsimp [x]; omega) hk hdiv)

def TailPeriod (a : ℕ → Prop) : Prop :=
  ∃ period : ℕ, 0 < period ∧ ∃ cutoff : ℕ, ∀ n : ℕ, cutoff ≤ n → (a (n+period) ↔ a n)
theorem column_period_iff_positive_constant {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) {G : ℕ} (floor : Floor P G)
    (hG : 1 ≤ G) (L : ℕ) :
    TailPeriod (column P G L) ↔ ∀ n : ℕ, 0 < n → (P n ↔ P 1) := by
  constructor
  rintro ⟨p, hp', cutoff, per⟩
  obtain ⟨a, b, ha, sample⟩ := core_affine_sample hp floor hG L
  apply positive_constant_of_eventually_periodic hp floor hG (cutoff := cutoff+1) hp'
  rintro (_|n) hn
  · omega
  have large : cutoff ≤ a*n+b := (by omega : cutoff ≤ n).trans ((Nat.le_mul_of_pos_left n ha).trans (Nat.le_add_right _ _))
  have step := period_iter per large a
  rw [show a*n+b+p*a = a*(n+p)+b by ring] at step
  simpa only [Nat.add_right_comm n 1 p] using ((sample (n+p)).trans (step.trans (sample n).symm))
  intro all
  refine ⟨1, by decide, 1, fun n hn => ?_⟩
  have pos (j : ℕ) (hj : 0 < j) : 0 < 2^(G+L)*j+(2^G-1) := Nat.add_pos_left (Nat.mul_pos (Nat.two_pow_pos _) hj) _
  exact (all _ (pos _ (by omega))).trans (all _ (pos n (by omega))).symm

end CollatzConjecture.FloorColumnEndgame

#print axioms CollatzConjecture.FloorColumnEndgame.column_period_iff_positive_constant
