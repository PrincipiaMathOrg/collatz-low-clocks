import Collatz.Community.Ledger.Ray40OffRowTariff

/-!
# Exact original tariff on the eligible early `q₁ = 129` arms

On the normalized post-return phase `q₁ = 129+2048*s` with `s ≡ 3 (mod 9)`, the early
affine arms through clock 11 are `left i s` (from `130+2048*s`) and `right i s`
(from `389+6144*s`) (`early_left`, `early_right`, as in n-0efa349a5f).
* `unit_left`, `unit_right`: the unit (`≡ 1 mod 9`) arms are exactly left clocks 0, 5, 7 and
  right clocks 4, 6.
* All five are off `TriplingNineStackedThree.Bottom`.
* All are charged (`¬Free`), except the left clock-7 endpoint `28+432*s` when `s % 4 = 1`:
  then it is `460 mod 576`, `Free`, tier 1.
* Exact old cost: charged arms pay `K*152*A*n` (`Ray40OffRowTariff.charged_formula`, weight 5);
  the free clock-7 arm pays `old n` with `24583*2308*3073*3641 * old n = K*A*n` (weight 1).
-/

namespace CollatzConjecture.Ray40Q1EarlyTariff

open Function
open Ray40IntervalCorePrice (old A)
open Row314CostedPointed (K)
open TriplingNineStackedThree (Bottom Free rank weight tier)
open private old_off coefficient from Collatz.Community.Ledger.Ray40OffRowTariff
open private free_mod from Collatz.Community.Ledger.TriplingNineStackedThree

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000

def leftForms : Fin 12 → ℕ × ℕ :=
  ![(130,2048),(65,1024),(98,1536),(49,768),(74,1152),(37,576),
    (56,864),(28,432),(14,216),(7,108),(11,162),(17,243)]

def rightForms : Fin 12 → ℕ × ℕ :=
  ![(389,6144),(584,9216),(292,4608),(146,2304),(73,1152),(110,1728),
    (55,864),(83,1296),(125,1944),(188,2916),(94,1458),(47,729)]

def left (i : Fin 12) (s : ℕ) : ℕ := (leftForms i).1 + (leftForms i).2*s
def right (i : Fin 12) (s : ℕ) : ℕ := (rightForms i).1 + (rightForms i).2*s

private theorem affine_replay {clock x stride image slope cofactor : ℕ}
    (b : shortcutStep^[clock] x = image)
    (m : shortcutSlope clock x * cofactor = slope)
    (a : 2^clock * cofactor = stride) (s : ℕ) :
    shortcutStep^[clock] (x+stride*s) = image+slope*s := by
  rw [← a, Nat.mul_assoc, shortcutIterate_add_pow, b, ← Nat.mul_assoc, m]

theorem early_left (i : Fin 12) (s : ℕ) : shortcutStep^[i.val] (130+2048*s) = left i s := by
  have base : ∀ j : Fin 12, shortcutStep^[j.val] 130 = (leftForms j).1 ∧
      shortcutSlope j.val 130 * (2048/2^j.val) = (leftForms j).2 ∧
      2^j.val * (2048/2^j.val) = 2048 := by decide +kernel
  exact affine_replay (base i).1 (base i).2.1 (base i).2.2 s

theorem early_right (i : Fin 12) (s : ℕ) : shortcutStep^[i.val] (389+6144*s) = right i s := by
  have base : ∀ j : Fin 12, shortcutStep^[j.val] 389 = (rightForms j).1 ∧
      shortcutSlope j.val 389 * (6144/2^j.val) = (rightForms j).2 ∧
      2^j.val * (6144/2^j.val) = 6144 := by decide +kernel
  exact affine_replay (base i).1 (base i).2.1 (base i).2.2 s

private theorem mod9 (f : ℕ × ℕ) (s : ℕ) (hs : s % 9 = 3) :
    (f.1 + f.2*s) % 9 = (f.1 % 9 + 3*(f.2 % 9)) % 9 := by
  rw [Nat.add_mod, Nat.mul_mod, hs]
  omega

/-- The unit left arms are exactly clocks 0, 5, 7. -/
theorem unit_left (i : Fin 12) (s : ℕ) (hs : s % 9 = 3) :
    left i s % 9 = 1 ↔ (i.val = 0 ∨ i.val = 5 ∨ i.val = 7) := by
  have tab : ∀ j : Fin 12, ((leftForms j).1 % 9 + 3*((leftForms j).2 % 9)) % 9 = 1 ↔
      (j.val = 0 ∨ j.val = 5 ∨ j.val = 7) := by decide
  unfold left
  rw [mod9 _ s hs]
  exact tab i

/-- The unit right arms are exactly clocks 4, 6. -/
theorem unit_right (i : Fin 12) (s : ℕ) (hs : s % 9 = 3) :
    right i s % 9 = 1 ↔ (i.val = 4 ∨ i.val = 6) := by
  have tab : ∀ j : Fin 12, ((rightForms j).1 % 9 + 3*((rightForms j).2 % 9)) % 9 = 1 ↔
      (j.val = 4 ∨ j.val = 6) := by decide
  unfold right
  rw [mod9 _ s hs]
  exact tab i

theorem off_L0 (s : ℕ) (hs : s % 9 = 3) : ¬Bottom (130+2048*s) := by
  rintro (h|h|h) <;> omega
theorem off_L5 (s : ℕ) : ¬Bottom (37+576*s) := by
  rintro (h|h|h) <;> omega
theorem off_L7 (s : ℕ) : ¬Bottom (28+432*s) := by
  rintro (h|h|h) <;> omega
theorem off_R4 (s : ℕ) : ¬Bottom (73+1152*s) := by
  rintro (h|h|h) <;> omega
theorem off_R6 (s : ℕ) : ¬Bottom (55+864*s) := by
  rintro (h|h|h) <;> omega

private theorem mod576 (a b s : ℕ) : (a+b*s) % 576 = (a+b*(s%576)) % 576 := by
  conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
  conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

/-- Charged from a finite table over `s mod 576`. -/
theorem charged_arm (a b : ℕ) (cond : ℕ → Prop)
    (tab : ∀ r < 576, cond r → ¬Free ((a+b*r) % 576))
    (s : ℕ) (hs : cond (s % 576)) : ¬Free (a+b*s) := by
  intro h
  have h' := (free_mod (a+b*s)).mpr h
  rw [mod576] at h'
  exact tab (s % 576) (Nat.mod_lt _ (by decide)) hs h'

theorem charged_L0 (s : ℕ) (hs : s % 9 = 3) : ¬Free (130+2048*s) :=
  charged_arm 130 2048 (fun r => r % 9 = 3) (by decide +kernel) s (by show s % 576 % 9 = 3; omega)
theorem charged_L5 (s : ℕ) : ¬Free (37+576*s) :=
  charged_arm 37 576 (fun _ => True) (by decide +kernel) s trivial
theorem charged_R4 (s : ℕ) : ¬Free (73+1152*s) :=
  charged_arm 73 1152 (fun _ => True) (by decide +kernel) s trivial
theorem charged_R6 (s : ℕ) : ¬Free (55+864*s) :=
  charged_arm 55 864 (fun _ => True) (by decide +kernel) s trivial
theorem charged_L7 (s : ℕ) (h4 : s % 4 ≠ 1) : ¬Free (28+432*s) :=
  charged_arm 28 432 (fun r => r % 4 ≠ 1) (by decide +kernel) s (by show s % 576 % 4 ≠ 1; omega)

theorem free_L7 (s : ℕ) (h4 : s % 4 = 1) :
    (28+432*s) % 576 = 460 ∧ Free (28+432*s) ∧ tier (28+432*s) = 1 := by
  have phase : (28+432*s) % 576 = 460 := by omega
  refine ⟨phase, ?_, ?_⟩
  · apply (free_mod _).mp
    rw [phase]
    decide
  · unfold tier
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos phase]

/-- Exact old cost of the charged unit arms (weight 5). -/
theorem cost_L0 (s : ℕ) (hs : s % 9 = 3) : old (130+2048*s) = K*152*A*(130+2048*s) :=
  Ray40OffRowTariff.charged_formula (off_L0 s hs) (charged_L0 s hs)
theorem cost_L5 (s : ℕ) : old (37+576*s) = K*152*A*(37+576*s) :=
  Ray40OffRowTariff.charged_formula (off_L5 s) (charged_L5 s)
theorem cost_R4 (s : ℕ) : old (73+1152*s) = K*152*A*(73+1152*s) :=
  Ray40OffRowTariff.charged_formula (off_R4 s) (charged_R4 s)
theorem cost_R6 (s : ℕ) : old (55+864*s) = K*152*A*(55+864*s) :=
  Ray40OffRowTariff.charged_formula (off_R6 s) (charged_R6 s)
theorem cost_L7_charged (s : ℕ) (h4 : s % 4 ≠ 1) : old (28+432*s) = K*152*A*(28+432*s) :=
  Ray40OffRowTariff.charged_formula (off_L7 s) (charged_L7 s h4)

/-- Exact old cost of the free clock-7 arm at `s ≡ 1 mod 4` (weight 1 = 3641). -/
theorem cost_L7_free (s : ℕ) (h4 : s % 4 = 1) :
    (24583*2308*3073*3641)*old (28+432*s) = K*A*(28+432*s) := by
  classical
  obtain ⟨-, free, grade⟩ := free_L7 s h4
  have scaleWeight : (24583*2308*3073*3641)*weight 1 = weight 5 := by decide +kernel
  rw [old_off (off_L7 s), coefficient, TriplingNineStackedThree.rank, if_pos free, grade,
    ← scaleWeight]
  ring

#print axioms early_left
#print axioms unit_left
#print axioms unit_right
#print axioms cost_L0
#print axioms cost_L7_charged
#print axioms cost_L7_free

end CollatzConjecture.Ray40Q1EarlyTariff
