import Collatz.Community.Ledger.TriplingProfile214MersennePurchase
import Collatz.Community.Ledger.OneFamilyBoundedRank
import Collatz.Ledger.GapTwoDyadicAdaptive

/-! # A variable-clock comparison for every favorable odd cofactor

This extends the accepted MersennePurchase chart from cofactor one to arbitrary
positive cofactors. The ordinary tower and crest-companion arguments are the
existing CompensatedReceiver lemmas. Credit the earlier-gate construction to
c-delort and its accepted formalization to the ChristianKudeba low-five team.
The helper-price assumption remains explicit for a sparse caller rank.

OneFamilyBoundedRank.Step uses ALL smaller physical family parents. Its client
below requires no sparse membership or additional interval. The complementary
crest phase is reduced exactly to P(s) iff P(9*s+2), and stays open here.
-/

namespace CollatzConjecture.TriplingProfile214UniformCofactor

open Function TriplingProfile214CompensatedReceiver
open TriplingProfile214MersennePurchase

variable {P : Nat → Prop}

private theorem step_def (n : Nat) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem step_even (k : Nat) : shortcutStep (2 * k) = k := by
  rw [step_def, if_pos (by rw [Nat.even_iff]; omega)]
  omega

private theorem step_odd (k : Nat) : shortcutStep (2 * k + 1) = 3 * k + 2 := by
  rw [step_def, if_neg (by rw [Nat.even_iff]; omega)]
  omega

theorem crest_meeting (x : Nat) (phase : x % 4 = 2) :
    shortcutStep^[2] x = shortcutStep^[2] (3 * x + 2) := by
  have hx : x = 4 * (x / 4) + 2 := by omega
  rw [hx]
  have left : shortcutStep^[2] (4 * (x / 4) + 2) = 3 * (x / 4) + 2 := by
    change shortcutStep (shortcutStep _) = _
    rw [show 4 * (x / 4) + 2 = 2 * (2 * (x / 4) + 1) by ring, step_even, step_odd]
  have right : shortcutStep^[2] (12 * (x / 4) + 8) = 3 * (x / 4) + 2 := by
    change shortcutStep (shortcutStep _) = _
    rw [show 12 * (x / 4) + 8 = 2 * (6 * (x / 4) + 4) by ring, step_even,
      show 6 * (x / 4) + 4 = 2 * (3 * (x / 4) + 2) by ring, step_even]
  rw [left, show 3 * (4 * (x / 4) + 2) + 2 = 12 * (x / 4) + 8 by ring, right]

/-- The clocks are explicit and grow linearly with the tower height. -/
theorem cofactor_merges (n u : Nat) (hu : 0 < u) (phase : (3 ^ n * u) % 4 = 3) :
    shortcutStep^[n + 2] (2 ^ n * u - 1) =
      shortcutStep^[n + 3] (2 ^ (n + 1) * u - 1) := by
  have pos : 0 < 3 ^ n * u := Nat.mul_pos (pow_pos (by decide) _) hu
  have mod : (3 ^ n * u - 1) % 4 = 2 := by omega
  have next : 3 ^ (n + 1) * u - 1 = 3 * (3 ^ n * u - 1) + 2 := by
    have e : 3 ^ (n + 1) * u = 3 * (3 ^ n * u) := by rw [pow_succ]; ring
    rw [e]
    omega
  rw [show n + 2 = 2 + n by omega, show n + 3 = 2 + (n + 1) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply,
    adaptive_odd_shift n u hu, adaptive_odd_shift (n + 1) u hu, next]
  exact crest_meeting _ mod

/-- A full odd run, a four-step crest companion, and the reverse full odd run.
The positive cofactor is unrestricted. The clocks grow with n. -/
theorem cofactor_successor (L : OrdinaryLaws P) (n u : Nat) (hu : 0 < u)
    (phase : (3 ^ n * u) % 4 = 3) :
    P (2 ^ n * u - 1) ↔ P (2 ^ (n + 1) * u - 1) := by
  have hpos : 0 < 3 ^ n * u := Nat.mul_pos (pow_pos (by decide) _) hu
  have hm : (3 ^ n * u - 1) % 4 = 2 := by omega
  have hend : 3 * (3 ^ n * u - 1) + 2 = 3 ^ (n + 1) * u - 1 := by
    have he : 3 ^ (n + 1) * u = 3 * (3 ^ n * u) := by rw [pow_succ]; ring
    rw [he]
    omega
  have comp : P (3 ^ n * u - 1) ↔ P (3 ^ (n + 1) * u - 1) := by
    rw [← hend]
    exact crest_companion L _ hm
  exact (odd_tower L n u hu).trans (comp.trans (odd_tower L (n + 1) u hu).symm)

/-- In the other crest phase the entire unresolved relation is this pair.
No coalescence of that pair is asserted. -/
theorem complementary_pair (L : OrdinaryLaws P) (n u s : Nat) (hu : 0 < u)
    (crest : 3 ^ n * u - 1 = 4 * s) :
    (P (2 ^ n * u - 1) ↔ P (2 ^ (n + 1) * u - 1)) ↔
      (P s ↔ P (9 * s + 2)) := by
  have hpos : 0 < 3 ^ n * u := Nat.mul_pos (pow_pos (by decide) _) hu
  have next : 3 ^ (n + 1) * u - 1 = 12 * s + 2 := by
    have he : 3 ^ (n + 1) * u = 3 * (3 ^ n * u) := by rw [pow_succ]; ring
    rw [he]
    omega
  have a : P (2 ^ n * u - 1) ↔ P s := by
    refine (odd_tower L n u hu).trans ?_
    rw [crest]
    exact halving_tower L 2 s
  have b : P (2 ^ (n + 1) * u - 1) ↔ P (9 * s + 2) := by
    refine (odd_tower L (n + 1) u hu).trans ?_
    rw [next, show 12 * s + 2 = 2 * (6 * s + 1) by ring]
    exact (L.even _).trans (by convert L.odd (3 * s) using 1 <;> ring)
  exact ⟨fun h => a.symm.trans (h.trans b), fun h => a.trans (h.trans b.symm)⟩

theorem cofactor_coordinates (J u z : Nat) (large : 4 ≤ J) (hu : 0 < u)
    (power : 2 ^ J * u - 1 = 745471 + 53747712 * z) :
    2 ^ (J - 4) * u - 1 = 46591 + 3359232 * z ∧
      2 ^ (J - 3) * u - 1 = 93183 + 6718464 * z := by
  have pos : 0 < 2 ^ J * u := Nat.mul_pos (pow_pos (by decide) _) hu
  have h4 : 2 ^ J * u = 16 * (2 ^ (J - 4) * u) := by
    calc
      2 ^ J * u = 2 ^ ((J - 4) + 4) * u := by congr 2; omega
      _ = 16 * (2 ^ (J - 4) * u) := by rw [pow_add]; ring
  have h3 : 2 ^ J * u = 8 * (2 ^ (J - 3) * u) := by
    calc
      2 ^ J * u = 2 ^ ((J - 3) + 3) * u := by congr 2; omega
      _ = 8 * (2 ^ (J - 3) * u) := by rw [pow_add]; ring
  constructor <;> omega

/-- With the one smaller comparison paid, the exact remaining obligation is
the consecutive-tower cofactor relation. All six fixed prefixes are imported
from the accepted chart without changing their source or conclusion. -/
theorem chart_iff_cofactor (hp : ∀ n, P n ↔ P (shortcutStep n))
    (J u z : Nat) (large : 4 ≤ J) (hu : 0 < u)
    (power : 2 ^ J * u - 1 = 745471 + 53747712 * z)
    (gate : P (helper z) ↔ P (9 * helper z - 1)) :
    (P (parent z) ↔ P (9 * parent z - 1)) ↔
      (P (2 ^ (J - 4) * u - 1) ↔ P (2 ^ (J - 3) * u - 1)) := by
  obtain ⟨hm4, hm3⟩ := cofactor_coordinates J u z large hu power
  have a : P (parent z) ↔ P (2 ^ J * u - 1) := by
    rw [power]
    exact iterate_label hp 5 _ _ (parent_orbit z)
  have b : P (helper z) ↔ P (2 ^ J * u - 1) := by
    rw [power]
    exact iterate_label hp 12 _ _ (helper_orbit z)
  have c : P (9 * helper z - 1) ↔ P (2 ^ (J - 4) * u - 1) := by
    rw [hm4]
    exact (iterate_label hp 21 _ _ (helper_right_orbit z)).trans
      (iterate_label hp 5 _ _ (lower_mersenne_orbit z)).symm
  have d : P (9 * parent z - 1) ↔ P (2 ^ (J - 3) * u - 1) := by
    rw [hm3]
    exact (iterate_label hp 13 _ _ (parent_right_orbit z)).trans
      (iterate_label hp 5 _ _ (upper_mersenne_orbit z)).symm
  have lower : P (parent z) ↔ P (2 ^ (J - 4) * u - 1) :=
    a.trans (b.symm.trans (gate.trans c))
  exact ⟨fun h => lower.symm.trans (h.trans d),
    fun h => lower.trans (h.trans d.symm)⟩

theorem chart_all_cofactors (hp : ∀ n, P n ↔ P (shortcutStep n))
    (J u z : Nat) (large : 4 ≤ J) (hu : 0 < u)
    (power : 2 ^ J * u - 1 = 745471 + 53747712 * z)
    (phase : (3 ^ (J - 4) * u) % 4 = 3)
    (gate : P (helper z) ↔ P (9 * helper z - 1)) :
    P (parent z) ↔ P (9 * parent z - 1) := by
  apply (chart_iff_cofactor hp J u z large hu power gate).mpr
  have exponent : (J - 4) + 1 = J - 3 := by omega
  rw [← exponent]
  exact cofactor_successor (TriplingProfile214LowFive.ordinary_of_hp hp) (J - 4) u hu phase

def seed (z : Nat) : Nat := 91 + 6561 * z

def phaseDigit (h : Nat) : Nat := if h % 2 = 0 then 1 else 3

theorem phaseDigit_properties (h : Nat) :
    0 < phaseDigit h ∧ phaseDigit h < 4 ∧ phaseDigit h % 2 = 1 := by
  unfold phaseDigit
  split_ifs <;> decide

theorem factor_to_power (h u z : Nat) (factor : seed z = 2 ^ h * u) :
    2 ^ (13 + h) * u - 1 = 745471 + 53747712 * z := by
  have he : 2 ^ (13 + h) * u = 8192 * seed z := by
    rw [pow_add, show (2 : Nat) ^ 13 = 8192 by decide, mul_assoc, ← factor]
  rw [he]
  unfold seed
  omega

theorem digit_phase (h u : Nat) (digit : u % 4 = phaseDigit h) :
    (3 ^ ((13 + h) - 4) * u) % 4 = 3 := by
  have square : 3 ^ (2 * (h / 2)) % 4 = 1 := by
    rw [pow_mul, Nat.pow_mod (3 ^ 2) (h / 2) 4]
    norm_num
  have even_or_odd : h % 2 = 0 ∨ h % 2 = 1 := by omega
  have base : 3 ^ ((13 + h) - 4) % 4 = if h % 2 = 0 then 3 else 1 := by
    rcases even_or_odd with he | ho
    · have e : (13 + h) - 4 = 2 * (h / 2) + 9 := by omega
      rw [e, pow_add, Nat.mul_mod, square]
      norm_num [he]
    · have e : (13 + h) - 4 = 2 * (h / 2) + 10 := by omega
      rw [e, pow_add, Nat.mul_mod, square]
      norm_num [ho]
  rw [Nat.mul_mod, base, digit]
  unfold phaseDigit
  split_ifs <;> norm_num

/-- One rule for every height and all positive odd cofactors in that phase. -/
theorem factored_step (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h u z : Nat) (factor : seed z = 2 ^ h * u)
    (digit : u % 4 = phaseDigit h) :
    OneFamilyBoundedRank.Step P (55220 + 3981312 * z) := by
  intro earlier _labels
  obtain ⟨hc, hB⟩ := affine_prices z
  have gate := earlier (29087 + 2097152 * z) (by omega)
  have hu : 0 < u := by have := phaseDigit_properties h; omega
  change P (10 + 144 * (55220 + 3981312 * z)) ↔
    P (9 * (10 + 144 * (55220 + 3981312 * z)) - 1)
  rw [← hB]
  apply chart_all_cofactors hp (13 + h) u z (by omega) hu
    (factor_to_power h u z factor) (digit_phase h u digit)
  rw [hc]
  exact gate

/-- A tiny residue certificate dispatches the entire cofactor class. -/
theorem residue_step (hp : ∀ n, P n ↔ P (shortcutStep n)) (h z : Nat)
    (residue : seed z % 2 ^ (h + 2) = 2 ^ h * phaseDigit h) :
    OneFamilyBoundedRank.Step P (55220 + 3981312 * z) := by
  let q := seed z / 2 ^ (h + 2)
  let u := phaseDigit h + 4 * q
  have reconstruct := Nat.mod_add_div (seed z) (2 ^ (h + 2))
  rw [residue] at reconstruct
  have pow : 2 ^ (h + 2) = 4 * 2 ^ h := by rw [pow_add]; ring
  have factor : seed z = 2 ^ h * u := by
    calc
      seed z = 2 ^ h * phaseDigit h + 2 ^ (h + 2) * q := by
        dsimp [q]
        exact reconstruct.symm
      _ = 2 ^ h * u := by dsimp [u]; rw [pow]; ring
  apply factored_step hp h u z factor
  dsimp [u]
  have hd := phaseDigit_properties h
  omega

/-- Check one residue once, and obtain EVERY member of the infinite AP. -/
theorem whole_progression_step (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h r : Nat) (check : seed r % 2 ^ (h + 2) = 2 ^ h * phaseDigit h) :
    ∀ t, OneFamilyBoundedRank.Step P
      (55220 + 3981312 * (r + 2 ^ (h + 2) * t)) := by
  intro t
  apply residue_step hp h
  rw [show seed (r + 2 ^ (h + 2) * t) =
      seed r + 2 ^ (h + 2) * (6561 * t) by unfold seed; ring]
  simpa using check

/-- Standard binary lifting, retained here to make existence of every height's
residue independent of any external search or table. -/
private theorem odd_root (D A m : Nat) (odd : D % 2 = 1) :
    ∃ r, r < 2 ^ m ∧ 2 ^ m ∣ D * r + A := by
  induction m with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ m ih =>
    obtain ⟨r, small, q, eq⟩ := ih
    have pp : 0 < 2 ^ m := pow_pos (by decide) _
    by_cases even : q % 2 = 0
    · refine ⟨r, ?_, q / 2, ?_⟩
      · rw [pow_succ]; omega
      · have he : 2 * (q / 2) = q := by omega
        calc
          D * r + A = 2 ^ m * q := eq
          _ = 2 ^ m * (2 * (q / 2)) := by rw [he]
          _ = 2 ^ (m + 1) * (q / 2) := by rw [pow_succ]; ring
    · refine ⟨r + 2 ^ m, ?_, (q + D) / 2, ?_⟩
      · rw [pow_succ]; omega
      · have he : 2 * ((q + D) / 2) = q + D := by omega
        calc
          D * (r + 2 ^ m) + A = (D * r + A) + D * 2 ^ m := by ring
          _ = 2 ^ m * (q + D) := by rw [eq]; ring
          _ = 2 ^ m * (2 * ((q + D) / 2)) := by rw [he]
          _ = 2 ^ (m + 1) * ((q + D) / 2) := by rw [pow_succ]; ring

theorem residue_at_every_height (h : Nat) :
    ∃ r, r < 2 ^ (h + 2) ∧ seed r % 2 ^ (h + 2) = 2 ^ h * phaseDigit h := by
  let p := 2 ^ (h + 2)
  let t := 2 ^ h * phaseDigit h
  have pp : 0 < p := pow_pos (by decide) _
  have target_small : t < p := by
    have hd := phaseDigit_properties h
    have pos : 0 < 2 ^ h := pow_pos (by decide) _
    dsimp [t, p]
    rw [pow_add]
    norm_num
    nlinarith only [hd.2.1, pos]
  obtain ⟨r, small, q, eq⟩ := odd_root 6561 (91 + (p - 1) * t) (h + 2) (by decide)
  refine ⟨r, small, ?_⟩
  change 6561 * r + (91 + (p - 1) * t) = p * q at eq
  have pe : p - 1 + 1 = p := by omega
  have pair : (p - 1) * t + t = p * t := by
    calc
      (p - 1) * t + t = (p - 1 + 1) * t := by ring
      _ = p * t := by rw [pe]
  have total : seed r + p * t = p * q + t := by
    have he := congrArg (fun v : Nat => v + t) eq
    change (6561 * r + (91 + (p - 1) * t)) + t = p * q + t at he
    calc
      seed r + p * t = (6561 * r + (91 + (p - 1) * t)) + t := by
        unfold seed
        rw [← pair]
        ring
      _ = p * q + t := he
  have mod := congrArg (fun v : Nat => v % p) total
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, zero_mul, Nat.zero_mod,
    Nat.add_zero, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt target_small] using mod

theorem whole_family_at_every_height (hp : ∀ n, P n ↔ P (shortcutStep n)) (h : Nat) :
    ∃ r, r < 2 ^ (h + 2) ∧ ∀ t, OneFamilyBoundedRank.Step P
      (55220 + 3981312 * (r + 2 ^ (h + 2) * t)) := by
  obtain ⟨r, small, check⟩ := residue_at_every_height h
  exact ⟨r, small, whole_progression_step hp h r check⟩

theorem first_four_progressions (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ t, OneFamilyBoundedRank.Step P (55220 + 3981312 * (2 + 4 * t))) ∧
    (∀ t, OneFamilyBoundedRank.Step P (55220 + 3981312 * (3 + 8 * t))) ∧
    (∀ t, OneFamilyBoundedRank.Step P (55220 + 3981312 * (9 + 16 * t))) ∧
    (∀ t, OneFamilyBoundedRank.Step P (55220 + 3981312 * (29 + 32 * t))) := by
  exact ⟨whole_progression_step hp 0 2 (by decide),
    whole_progression_step hp 1 3 (by decide),
    whole_progression_step hp 2 9 (by decide),
    whole_progression_step hp 3 29 (by decide)⟩

/-- The sparse caller must establish this ACTUAL strict price. Physical
admission alone is deliberately insufficient. -/
theorem at_original_price (hp : ∀ n, P n ↔ P (shortcutStep n))
    (V : Nat → Nat) (J u z : Nat) (large : 4 ≤ J) (hu : 0 < u)
    (power : 2 ^ J * u - 1 = 745471 + 53747712 * z)
    (phase : (3 ^ (J - 4) * u) % 4 = 3)
    (below : ∀ c, 0 < c → c % 9 = 1 → V c < V (parent z) →
      (P c ↔ P (9 * c - 1)))
    (price : V (helper z) < V (parent z)) :
    P (parent z) ↔ P (9 * parent z - 1) := by
  have h := helper_physical_and_smaller z
  apply chart_all_cofactors hp J u z large hu power phase
  exact below (helper z) h.1 (by omega) price

#print axioms cofactor_successor
#print axioms cofactor_merges
#print axioms complementary_pair
#print axioms chart_iff_cofactor
#print axioms chart_all_cofactors
#print axioms factored_step
#print axioms residue_step
#print axioms whole_progression_step
#print axioms whole_family_at_every_height
#print axioms first_four_progressions
#print axioms at_original_price

end CollatzConjecture.TriplingProfile214UniformCofactor
