import Collatz.Community.Ledger.Row314MiddleCell15TwoHelper
import Collatz.Community.Ledger.Row314HeightOneMissingShield

/-!
# The c15c best contact and its Shield obstruction

Formalizes the best single-helper contact for the surviving cell-15
`c15c` Kept class recorded in `n-3db5f68523`, together with the exact
reason that contact does not by itself pay: the helper progression
misses every companion-book gate at the residue level, hence is not
`Foot`, hence is not `Shield`.

This is an obstruction/contact certificate only. It does not pay the
c15c class and does not discharge either row-314 callback.
-/

namespace CollatzConjecture.Row314MiddleCell15C15cContact

open ThreeHeightSixGateCertificates (Gate)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook

set_option maxRecDepth 400000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

/-- The surviving cell-15 c15c caller progression. -/
def B (k : ℕ) : ℕ :=
  12178088662421887282 + 33695156183620386816 * k

/-- The best single own-one helper progression found for c15c. -/
def D (k : ℕ) : ℕ :=
  2706241924982641618 + 7487812485248974848 * k

theorem B_eq (k : ℕ) :
    B k = Original54Crossed.B 15 (322609177229 + 892616806656 * k) := by
  show _ = 27154738 + 37748736 * (322609177229 + 892616806656 * k)
  dsimp only [B]; ring

theorem nine_D (k : ℕ) : 9 * D k = 2 * B k - 2 := by
  dsimp only [B, D]; omega

theorem D_mod_576 (k : ℕ) : D k % 576 = 82 := by
  dsimp only [D]; omega

theorem D_mod_9 (k : ℕ) : D k % 9 = 1 := by
  dsimp only [D]; omega

theorem D_pos (k : ℕ) : 0 < D k := by
  dsimp only [D]; omega

theorem size_bound (k : ℕ) : 2 ^ 30 * D k < 2 ^ 65 * B k := by
  dsimp only [B, D]; omega

private theorem pair_left :
    pair 16 17 12178088662421887282 2706241924982641618
      33695156183620386816 7487812485248974848 := by
  decide +kernel

private theorem pair_right :
    pair 10 11 (9 * 12178088662421887282 - 1)
      (9 * 2706241924982641618 - 1)
      (9 * 33695156183620386816) (9 * 7487812485248974848) := by
  decide +kernel

/-- The two parallel-clock contacts, for every parameter `k`. -/
theorem contacts (k : ℕ) :
    shortcutStep^[16] (B k) = shortcutStep^[17] (D k) ∧
    shortcutStep^[10] (9 * B k - 1) =
      shortcutStep^[11] (9 * D k - 1) := by
  have lin (a c : ℕ) (non : 0 < a) :
      9 * (a + c * k) - 1 = (9 * a - 1) + (9 * c) * k := by
    rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  dsimp only [B, D]
  rw [lin 12178088662421887282 33695156183620386816 (by norm_num),
    lin 2706241924982641618 7487812485248974848 (by norm_num)]
  exact ⟨lift pair_left k, lift pair_right k⟩

/-- The helper progression has constant residue modulo
`429981696 = 2^16 * 3^8`, since its slope is divisible by that modulus. -/
theorem D_mod_chart (k : ℕ) : D k % 429981696 = 132322258 := by
  dsimp only [D]; omega

/-- At `k = 0` the helper value avoids every companion-book gate at the
exact slope-congruence level required by `LegacyH1`. -/
private theorem companion_avoids_zero {gs : List Gate}
    (h : Row314FootRank.CompanionBook gs) :
    gs.all (fun g => decide
      (2706241924982641618 % g.form.slope ≠
        g.form.constant % g.form.slope)) = true := by
  cases h <;> decide +kernel

/-- At `k = 0` the helper value avoids every CarrySix gate, so no
`Edge` can land on it. -/
private theorem carry_avoids_zero
    {f : ThreeHeightSixGateCertificates.Form} {gs : List Gate}
    (h : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide
      (2706241924982641618 % g.form.slope ≠
        g.form.constant % g.form.slope)) = true := by
  cases h <;> decide +kernel

/-- At `k = 0` the helper value avoids every registered interior
receipt gate, so no `Transition` can land on it. -/
private theorem transition_avoids_zero
    {f : ThreeHeightSixGateCertificates.Form}
    {rs : List Row314FootInterior.Receipt}
    (h : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => decide
      (2706241924982641618 % r.gate.form.slope ≠
        r.gate.form.constant % r.gate.form.slope)) = true := by
  cases h <;> decide +kernel

theorem D_zero_not_direct :
    ¬Row314RepriceLower.DirectImages (D 0) := by
  have general : ∀ b, Row314RepriceLower.DirectImages b →
      b ≠ 2706241924982641618 := by
    intro b h
    cases h <;> omega
  exact fun h => general _ h rfl

theorem D_zero_not_legacy :
    ¬Row314RebookCompSix.LegacyH1 (D 0) := by
  rintro ⟨-, gs, book, -, g, mem, eq⟩
  have hall := List.all_eq_true.1 (companion_avoids_zero book) g mem
  rw [decide_eq_true_eq] at hall
  exact hall eq

theorem D_zero_no_edge : ¬∃ b, Row314CarrySix.Edge b (D 0) := by
  rintro ⟨b, f, gs, book, g, mem, t, -, hit⟩
  have hall := List.all_eq_true.1 (carry_avoids_zero book) g mem
  rw [decide_eq_true_eq] at hall
  apply hall
  have hit' : 2706241924982641618 =
      ThreeHeightSixGateCertificates.value g.form t := hit
  rw [hit']
  simp [ThreeHeightSixGateCertificates.value, Nat.add_mod]

theorem D_zero_no_transition :
    ¬∃ a, Row314ConditionalInterior.Transition a (D 0) := by
  rintro ⟨a, -, f, rs, reg, r, mem, t, -, hit⟩
  have hall := List.all_eq_true.1 (transition_avoids_zero reg) r mem
  rw [decide_eq_true_eq] at hall
  apply hall
  have hit' : 2706241924982641618 =
      ThreeHeightSixGateCertificates.value r.gate.form t := hit
  rw [hit']
  simp [ThreeHeightSixGateCertificates.value, Nat.add_mod]

/-- Exact Shield obstruction at the first parameter: `D 0` is not
Shield. A CarrySixShield derivation would need either a seed step
landing through `DirectImages` or a CheapSix `Edge`, or a final
interior `Transition`; all three catalogue routes avoid `D 0` at the
exact gate-slope congruence level. Hence there is no uniform Shield
route for the whole helper progression, matching `n-3db5f68523`.
This does not claim `¬Shield (D k)` for every `k`. -/
theorem D_zero_not_shield :
    ¬Row314TwoFamilyIndependentFootprints.Shield (D 0) := by
  intro h
  cases h with
  | seed _ route =>
      rcases route with direct | ⟨b, -, edge⟩
      · exact D_zero_not_direct direct
      · exact D_zero_no_edge ⟨b, edge⟩
  | next _ step =>
      exact D_zero_no_transition ⟨_, step⟩

theorem not_uniform_shield :
    ¬∀ k, Row314TwoFamilyIndependentFootprints.Shield (D k) :=
  fun h => D_zero_not_shield (h 0)

/-- Packaged exact statement: contacts, size, and address uniformly
in `k`, plus the exact non-uniformity obstruction at `k = 0`. -/
theorem contact_and_obstruction (k : ℕ) :
    9 * D k = 2 * B k - 2 ∧
    D k % 576 = 82 ∧
    2 ^ 30 * D k < 2 ^ 65 * B k ∧
    shortcutStep^[16] (B k) = shortcutStep^[17] (D k) ∧
    shortcutStep^[10] (9 * B k - 1) =
      shortcutStep^[11] (9 * D k - 1) ∧
    ¬Row314TwoFamilyIndependentFootprints.Shield (D 0) ∧
    ¬∀ j, Row314TwoFamilyIndependentFootprints.Shield (D j) :=
  ⟨nine_D k, D_mod_576 k, size_bound k,
    (contacts k).1, (contacts k).2, D_zero_not_shield,
    not_uniform_shield⟩

#print axioms contacts
#print axioms D_zero_not_shield
#print axioms contact_and_obstruction

end CollatzConjecture.Row314MiddleCell15C15cContact
