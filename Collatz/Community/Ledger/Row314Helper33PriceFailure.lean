import Mathlib.Tactic

namespace CollatzConjecture.Row314Helper33PriceFailure

/-- The 33-clock helper on the refined class, `E = helper (2278 + 8192*w)`
    with `helper v = 8938342108 + 31381059609*v` (n-ea5a0814a6). -/
def E (w : Nat) : Nat := 71494992131410 + 257073640316928 * w

theorem E_eq_helper (w : Nat) :
    E w = 8938342108 + 31381059609 * (2278 + 8192 * w) := by
  unfold E; ring

/-- The 14 possible primitive-terminal phases from n-ea5a0814a6:
    `(z residue, modulus)`. -/
def phases : List (Nat × Nat) :=
  [(932166, 1048576), (148728, 262144), (11635164, 16777216),
   (7670614, 8388608), (272, 4096), (2320, 4096), (283792, 1048576),
   (169160, 262144), (703720, 1048576), (234256, 262144),
   (24174, 32768), (114844, 131072), (6683, 8192), (3402120, 16777216)]

/-- Every listed phase has modulus divisible by 4 and residue ≠ 1 mod 4,
    so `z = 1 + 4*w` hits none of them. -/
theorem phase_miss {r m w : Nat} (hm : m % 4 = 0) (hr : r % 4 ≠ 1)
    (h : (1 + 4 * w) % m = r) : False := by
  have h1 : (1 + 4 * w) % 4 = 1 := by omega
  have h2 : r % 4 = 1 := by
    have := Nat.mod_mod_of_dvd (1 + 4 * w) (by omega : 4 ∣ m)
    omega
  exact hr h2

theorem no_phase_hit (w : Nat) {r m : Nat} (hmem : (r, m) ∈ phases) :
    (1 + 4 * w) % m ≠ r := by
  intro h
  have hall : ∀ p ∈ phases, p.2 % 4 = 0 ∧ p.1 % 4 ≠ 1 := by decide
  exact phase_miss (by simpa using (hall (r, m) hmem).1) (by simpa using (hall (r, m) hmem).2) h

/-- Interface: if Shield (resp. Mark) at this helper forces a listed
    terminal phase at `z = 1 + 4*w` (the graph-replay conclusion of
    n-ea5a0814a6, kept explicit), then neither holds. -/
theorem no_shield_no_mark {Shield Mark : Nat → Prop} {w : Nat}
    (hS : Shield w → ∃ r m, (r, m) ∈ phases ∧ (1 + 4 * w) % m = r)
    (hM : Mark w → ∃ r m, (r, m) ∈ phases ∧ (1 + 4 * w) % m = r) :
    ¬ Shield w ∧ ¬ Mark w := by
  constructor
  · intro hs; obtain ⟨r, m, hmem, h⟩ := hS hs; exact no_phase_hit w hmem h
  · intro hm; obtain ⟨r, m, hmem, h⟩ := hM hm; exact no_phase_hit w hmem h

/-- Tariff comparison: unmarked coefficient at least `2^96` on `E`, while
    the buyer cost is at most `5389 * E` (buyer `< 5389 * E` at unit
    coefficient), so the strict original comparison through `E` fails. -/
theorem cost_failure {costE costBuyer e : Nat}
    (hE : 2 ^ 96 * e ≤ costE) (hB : costBuyer ≤ 5389 * e) (he : 0 < e) :
    ¬ costE < costBuyer := by
  intro h
  have : 5389 * e < 2 ^ 96 * e := by
    apply Nat.mul_lt_mul_of_pos_right _ he
    decide
  omega

theorem cost_failure_E {costE costBuyer w : Nat}
    (hE : 2 ^ 96 * E w ≤ costE) (hB : costBuyer ≤ 5389 * E w) :
    ¬ costE < costBuyer :=
  cost_failure hE hB (by unfold E; omega)

#print axioms E_eq_helper
#print axioms no_phase_hit
#print axioms no_shield_no_mark
#print axioms cost_failure_E

end CollatzConjecture.Row314Helper33PriceFailure
