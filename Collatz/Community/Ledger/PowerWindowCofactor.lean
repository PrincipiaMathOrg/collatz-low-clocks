import Collatz.Community.Ledger.PowerWindowPeriodTwoLift

/-!
Two subprogressions of level 15 control every comparison centered at 2
whose two powers of three have exponents at least 29 and a common multiplier.
The first subprogression alone suffices for every level from 85 onward.
These transfers concern invariant labels and do not assert a rank discount.
-/

namespace CollatzConjecture.PowerWindowCofactor
open Function PowerWindowPeriodTwoLift

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

abbrev Agree (P : ℕ → Prop) (x : ℕ) := P x ↔ P (9*x-1)
def Level (P : ℕ → Prop) (j : ℕ) := ∀ t, Agree P (d j t)

variable {P : ℕ → Prop} (hP : ∀ n, P n ↔ P (shortcutStep n))

include hP

theorem center {c k a b : ℕ} (hc : 0 < c)
    (x : shortcutStep^[k] c = 2) (y : shortcutStep^[k] (9*c-1) = 2)
    (ax : shortcutOddCount k c = a) (by' : shortcutOddCount k (9*c-1) = b) (u : ℕ) :
    Agree P (c + 2^k * (9*u)) ↔
    (P (2 + 3^(a+2)*u) ↔ P (2 + 3^(b+4)*u)) := by
  have e : 9*(c + 2^k * (9*u))-1 = 9*c-1 + 2^k * (81*u) := by
    rw [show 9*(c + 2^k * (9*u)) = 9*c + 2^k * (81*u) by ring]
    omega
  unfold Agree
  rw [e]
  apply iff_congr
  · refine (invariantLabel_iterate hP k _).trans ?_
    rw [shortcutIterate_add_two_pow_mul, x, ax, pow_add, mul_assoc]
    rfl
  · refine (invariantLabel_iterate hP k _).trans ?_
    rw [shortcutIterate_add_two_pow_mul, y, by', pow_add, mul_assoc]
    rfl

theorem first (u : ℕ) :
    Agree P (d 15 (6 + 2^51*u)) ↔ (P (2 + 3^29*u) ↔ P (2 + 3^31*u)) := by
  rw [show d 15 (6 + 2^51*u) = 3841426 + 2^67*(9*u) by unfold d; ring]
  exact center hP (a:=27) (b:=27) (by decide) (by decide) (by decide)
    (by decide) (by decide) u

theorem second (u : ℕ) :
    Agree P (d 15 (52 + 2^62*u)) ↔ (P (2 + 3^35*u) ↔ P (2 + 3^36*u)) := by
  rw [show d 15 (52 + 2^62*u) = 30973330 + 2^78*(9*u) by unfold d; ring]
  exact center hP (a:=33) (b:=32) (by decide) (by decide) (by decide)
    (by decide) (by decide) u

theorem tail (h : ∀ u, Agree P (d 15 (6 + 2^51*u))) (v : ℕ) :
    Agree P (7570 + 2^85*(9*v)) := by
  apply (center hP (c:=7570) (k:=85) (a:=46) (b:=40) (by decide)
    iterate85_7570 iterate85_68129 oddCount85_7570 oddCount85_68129 v).mpr
  have s := (first hP _).mp (h (3^15*v))
  have t := (first hP _).mp (h (3^17*v))
  rw [← mul_assoc, ← mul_assoc (3^31)] at s t
  exact (s.trans t).symm

theorem high (h : Level P 15) {j : ℕ} (hj : 85 ≤ j) : Level P j := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  intro t
  rw [d_eq, pow_add, mul_assoc, mul_left_comm (2^i)]
  exact tail hP (fun u => h _) _

/-- Exactly 70 level families remain on the line, each with an unbounded parameter. -/
theorem line_iff :
    (∀ n, Agree P (7570 + 294912*n)) ↔ ∀ j, 15 ≤ j → j < 85 → Level P j := by
  constructor
  · intro h j hj _ t
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show d (15+i) t = 7570+294912*(2^i*(2*t+1)) by unfold d; rw [pow_add]; ring]
    exact h _
  · intro h n
    have base := h 15 le_rfl (by decide)
    by_cases hn : n = 0
    · subst n
      simpa using tail hP (fun u => base _) 0
    obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
    obtain ⟨t, rfl⟩ := hm
    rw [show 7570+294912*(2^i*(2*t+1)) = d (15+i) t by unfold d; rw [pow_add]; ring]
    by_cases hj : 15+i < 85
    · exact h _ (by omega) hj t
    · exact high hP base (by omega : 85 ≤ 15+i) t

/-- A step of two at exponent 29 and a step of one at exponent 35
give a step of one already at exponent 29. -/
theorem unit (h : Level P 15) (u : ℕ) :
    P (2+3^29*u) ↔ P (2+3^30*u) := by
  have e (v : ℕ) := (first hP v).mp (h _)
  have jump (v : ℕ) : P (2+3^29*v) ↔ P (2+3^35*v) := by
    have a := e (3^2*v)
    have b := e (3^4*v)
    simp only [← mul_assoc] at a b
    exact ((e v).trans a).trans b
  have j := jump (3*u)
  simp only [← mul_assoc] at j
  exact ((jump u).trans ((second hP u).mp (h _))).trans j.symm

theorem collapse (h : Level P 15) (i u : ℕ) :
    P (2+3^(29+i)*u) ↔ P (2+3^29*u) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have step := unit hP h (3^i*u)
    rw [show 29 + (i+1) = 30+i by omega, pow_add]
    rw [pow_add] at ih
    simp only [← mul_assoc] at step
    exact step.symm.trans ih

theorem completed (h : Level P 15) {c k : ℕ} (hc : 0 < c)
    (x : shortcutStep^[k] c = 2) (y : shortcutStep^[k] (9*c-1) = 2)
    (ax : 27 ≤ shortcutOddCount k c) (ay : 25 ≤ shortcutOddCount k (9*c-1)) (u : ℕ) :
    Agree P (c + 2^k*(9*u)) := by
  apply (center hP hc x y rfl rfl u).mpr
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 29 ≤ shortcutOddCount k c + 2 by omega)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show 29 ≤ shortcutOddCount k (9*c-1) + 4 by omega)
  rw [hi, hj]
  exact (collapse hP h i u).trans (collapse hP h j u).symm

end CollatzConjecture.PowerWindowCofactor
