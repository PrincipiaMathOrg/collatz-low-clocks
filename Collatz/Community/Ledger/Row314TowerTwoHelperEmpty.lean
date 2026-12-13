import Collatz.Community.Ledger.Row314TowerTwoHelperFees

/-! # The two-helper tower rule removes nothing at the Middle rank

Formalizes @joshuaalsalihi's n-f559c3f05b. For the tower helpers of `Row314TowerTwoHelper`,
`c1 z = A1 + M1 z` (`M1 = 288·2^54`) and `c2 z = A2 + M2 z` (`M2 = 288·2^42`), Foot membership
(`Row314FootRank.Foot`: a congruence `c ≡ C (mod S)` for some gate of some `CompanionBook`)
forces `z` into one of 23 resp. 7 explicit classes modulo powers of 3 (`foot_c1`, `foot_c2`,
checked gate by gate over every `CompanionBook` constructor), and no class of the first list
meets one of the second (`disjoint`). Since `Shield ⊆ Foot`, `c1 z` and `c2 z` are never both
`Shield` (`never_both_shield`), so `Row314TowerTwoHelperFees.Cut` is empty (`cut_empty`).

Per gate (`check`): either `A ≢ C (mod gcd(S, M))` (no solution at all), or with `Q` the 3-part
of `S` and `N = Q / gcd(Q, M)`, an explicit `r` with `A + M r ≡ C (mod Q)` is verified, so every
solution has `z ≡ r (mod N)` (`Nat.ModEq.cancel_left_div_gcd`), and `r` lies in a listed class
`(ρ, k)` with `3^k ∣ N`.
-/

namespace CollatzConjecture.Row314TowerTwoHelperEmpty
open ThreeHeightSixGateCertificates (Gate)
open Row314TowerTwoHelper (hh BB c1 c2)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The 3-part of `s` (fuel `f`). -/
def p3 : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, s => if s % 3 = 0 then 3 * p3 f (s / 3) else 1

def Q3 (S : ℕ) : ℕ := p3 64 S
def NN (S M : ℕ) : ℕ := Q3 S / Nat.gcd (Q3 S) M
/-- A candidate solution modulo `NN S M`; it is verified, never trusted. -/
def sol (A M e S C : ℕ) : ℕ :=
  ((C % Q3 S + Q3 S - A % Q3 S) % Q3 S / 9 * (((NN S M + 1) / 2)^e % NN S M)) % NN S M

/-- The decidable per-gate test for the helper `A + M z`. -/
def check (A M e : ℕ) (L : List (ℕ × ℕ)) (g : Gate) : Bool :=
  decide (A % Nat.gcd g.form.slope M ≠ g.form.constant % Nat.gcd g.form.slope M) ||
    (decide (0 < Q3 g.form.slope ∧ g.form.slope % Q3 g.form.slope = 0 ∧
        (A + M * sol A M e g.form.slope g.form.constant) % Q3 g.form.slope =
          g.form.constant % Q3 g.form.slope) &&
      L.any (fun x => decide (NN g.form.slope M % 3^x.2 = 0 ∧
        sol A M e g.form.slope g.form.constant % 3^x.2 = x.1)))

def InClass (L : List (ℕ × ℕ)) (z : ℕ) : Prop := ∃ x ∈ L, z % 3^x.2 = x.1

theorem sound {A M e : ℕ} {L : List (ℕ × ℕ)} {g : Gate} (ok : check A M e L g = true) (z : ℕ)
    (eq : (A + M*z) % g.form.slope = g.form.constant % g.form.slope) : InClass L z := by
  unfold check at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with bad | ⟨⟨qpos, qdvd, hr⟩, hl⟩
  · exfalso
    apply bad
    have gS : Nat.gcd g.form.slope M ∣ g.form.slope := Nat.gcd_dvd_left _ _
    have gM : Nat.gcd g.form.slope M ∣ M := Nat.gcd_dvd_right _ _
    have h1 : (A + M*z) % Nat.gcd g.form.slope M = g.form.constant % Nat.gcd g.form.slope M := by
      rw [← Nat.mod_mod_of_dvd (A + M*z) gS, eq, Nat.mod_mod_of_dvd _ gS]
    obtain ⟨k, hk⟩ := gM
    have hm : M*z = Nat.gcd g.form.slope M * (k*z) := by rw [← Nat.mul_assoc, ← hk]
    have h2 : (A + M*z) % Nat.gcd g.form.slope M = A % Nat.gcd g.form.slope M := by
      rw [hm, Nat.add_mul_mod_self_left]
    rw [h2] at h1
    exact h1
  · obtain ⟨x, mem, hx⟩ := List.any_eq_true.mp hl
    simp only [decide_eq_true_eq] at hx
    obtain ⟨ndvd, hrx⟩ := hx
    refine ⟨x, mem, ?_⟩
    have dS : Q3 g.form.slope ∣ g.form.slope := Nat.dvd_of_mod_eq_zero qdvd
    have e1 : (A + M*z) % Q3 g.form.slope = g.form.constant % Q3 g.form.slope := by
      rw [← Nat.mod_mod_of_dvd (A + M*z) dS, eq, Nat.mod_mod_of_dvd _ dS]
    have e2 : A + M*z ≡ A + M*sol A M e g.form.slope g.form.constant [MOD Q3 g.form.slope] :=
      e1.trans hr.symm
    have e3 := Nat.ModEq.add_left_cancel' A e2
    have e4 := Nat.ModEq.cancel_left_div_gcd qpos e3
    have e5 : z ≡ sol A M e g.form.slope g.form.constant [MOD 3^x.2] :=
      Nat.ModEq.of_dvd (Nat.dvd_of_mod_eq_zero ndvd) e4
    unfold Nat.ModEq at e5
    rw [e5, hrx]

theorem foot_class {A M e : ℕ} {L : List (ℕ × ℕ)}
    (books : ∀ gs, Row314FootRank.CompanionBook gs → gs.all (check A M e L) = true) (z : ℕ)
    (hit : Row314FootRank.Foot (A + M*z)) : InClass L z := by
  obtain ⟨gs, book, g, mem, eq⟩ := hit
  exact sound (List.all_eq_true.mp (books gs book) g mem) z eq

/-- The 23 classes of `z = m - 1` for `c1` (n-f559c3f05b, shifted from `m` to `z`). -/
def L1 : List (ℕ × ℕ) := [(2857, 8), (4072, 8), (4234, 8), (5290, 8), (670, 9), (5044, 9),
  (5314, 9), (7231, 9), (18436, 9), (13183, 10), (15115, 10), (32866, 10), (50029, 10),
  (52549, 10), (53158, 10), (10150, 11), (151573, 11), (306274, 12), (46249, 13), (131890, 13),
  (269671, 13), (1155406, 13), (7682008, 15)]

/-- The 7 classes of `z = m - 1` for `c2`. -/
def L2 : List (ℕ × ℕ) := [(35824, 10), (198365, 12), (375512, 13), (4699053, 14), (3071686, 15),
  (9167184, 15), (23118532, 17)]

theorem books1 : ∀ gs, Row314FootRank.CompanionBook gs →
    gs.all (check 5188146770730731986 5188146770730811392 59 L1) = true := by
  intro gs b
  cases b <;> decide +kernel

theorem books2 : ∀ gs, Row314FootRank.CompanionBook gs →
    gs.all (check 1266637395196306 1266637395197952 47 L2) = true := by
  intro gs b
  cases b <;> decide +kernel

theorem foot_c1 (z : ℕ) (hit : Row314FootRank.Foot (c1 z)) : InClass L1 z :=
  foot_class books1 z hit

theorem foot_c2 (z : ℕ) (hit : Row314FootRank.Foot (c2 z)) : InClass L2 z :=
  foot_class books2 z hit

theorem disjoint (z : ℕ) (h1 : InClass L1 z) (h2 : InClass L2 z) : False := by
  obtain ⟨x, m1, e1⟩ := h1
  obtain ⟨y, m2, e2⟩ := h2
  have sep : ∀ x ∈ L1, ∀ y ∈ L2, x.1 % 3^(min x.2 y.2) ≠ y.1 % 3^(min x.2 y.2) := by
    decide +kernel
  apply sep x m1 y m2
  rw [← e1, ← e2, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (min_le_left _ _)),
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (min_le_right _ _))]

/-- `c1 z` and `c2 z` are never both in Foot. -/
theorem never_both_foot (z : ℕ) : ¬ (Row314FootRank.Foot (c1 z) ∧ Row314FootRank.Foot (c2 z)) :=
  fun ⟨f1, f2⟩ => disjoint z (foot_c1 z f1) (foot_c2 z f2)

/-- `c1 z` and `c2 z` are never both in Shield. -/
theorem never_both_shield (z : ℕ) :
    ¬ (Row314TwoFamilyIndependentFootprints.Shield (c1 z) ∧
      Row314TwoFamilyIndependentFootprints.Shield (c2 z)) := fun ⟨s1, s2⟩ =>
  never_both_foot z ⟨Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset s1),
    Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset s2)⟩

/-- The two-helper tower rule removes no caller at the Middle rank. -/
theorem cut_empty (h : ℕ) : ¬ Row314TowerTwoHelperFees.Cut h := by
  rintro ⟨z, _, _, s1, s2⟩
  exact never_both_shield z ⟨s1, s2⟩

#print axioms sound
#print axioms books1
#print axioms books2
#print axioms never_both_shield
#print axioms cut_empty
end CollatzConjecture.Row314TowerTwoHelperEmpty
