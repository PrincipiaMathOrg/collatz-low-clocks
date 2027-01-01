import Mathlib
import Collatz.Community.Ledger.TriplingClockThreeJointFourthReduction
import Collatz.Community.Ledger.ClockThreeTwoFiveRow

/-!
# Tied shallow valuations at the 36-class rank

The eight rows of n-2fc3fddad2 describe the arithmetic data of the tied
shallow branch. The separate exclusion `¬ TriplingShallowAdaptiveCovered B`
and the historical `TriplingJointReturnRemaining B` guards are outside the
valuation classification. They are the earlier named coverage exclusions and
`B % 663552 ≠ 558181`, the direct and even-helper thresholds, the early shared
and early shared charge exclusions, the depth-11 phase-13 exclusion for
`20 ≤ g`, the clock-24 and clock-25 conditions, the early signed cutoff, and
the bounds `g < 26` and `s < 150`. The live comparisons use the landed
JointFourth rank and its 38-interval.
-/

namespace CollatzConjecture.TriplingShallowTiedProfiles

set_option maxHeartbeats 1000000

open TriplingClockThreeJointFourthTree (banned Free rank)
open TriplingClockThreeJointFourthReduction (Profile Remaining)
open private finiteUpper_phase_cases finiteUpper_phase_mod finiteUpper_phase_forced
  from Collatz.Ledger.TriplingFiniteUpperComplement

structure TiedData (d D g u v : ℕ) : Prop where
  depth_pos : 1 ≤ d
  depth_le : d ≤ 4
  phase : D = triplingFiniteUpperPhase d u
  clock_ge : 2 ≤ g
  odd_u : Odd u
  odd_v : Odd v
  admitted : (2 ^ d * u) % 9 = 1
  upper_eq : 3 ^ D * u = 1 + 2 ^ g * v
  reference : ∃ z : ℕ, Odd z ∧ 3 ^ D * (u % 4) = 1 + 2 ^ g * z
  width : ∃ s t : ℕ, g < s ∧ Odd t ∧ u = u % 4 + 2 ^ s * t

/-- The arithmetic fields of the historical tied shallow branch. -/
theorem of_branch_values {B d u g v s t a z : ℕ}
    (p : TriplingFiniteUpperParameters B d u g v) (adm : B % 9 = 1)
    (depth : 1 ≤ d ∧ d ≤ 4) (lower : u = u % 4 + 2 ^ s * t) (ot : Odd t)
    (ref : 3 ^ (triplingFiniteUpperPhase d u) * (u % 4) = 1 + 2 ^ a * z)
    (oz : Odd z) (tie : g = a ∧ a < s) :
    TiedData d (triplingFiniteUpperPhase d u) g u v := by
  obtain ⟨rfl, hs⟩ := tie
  exact ⟨depth.1, depth.2, rfl, p.halving_ge, p.odd_u, p.odd_v,
    by simpa only [p.base] using adm, p.upper, ⟨z, oz, ref⟩, ⟨s, t, hs, ot, lower⟩⟩

structure Row where
  d : ℕ
  D : ℕ
  g : ℕ
  z : ℕ
  u0 : ℕ
  period : ℕ
  mask : Option (ℕ × ℕ)
  deriving DecidableEq, Inhabited

def rows : List Row :=
  [⟨1, 3, 4, 3, 131, 288, some (32, 6)⟩,
   ⟨1, 4, 4, 1, 257, 288, some (32, 2)⟩,
   ⟨2, 4, 4, 1, 97, 288, some (64, 4)⟩,
   ⟨2, 5, 3, 3, 115, 144, none⟩,
   ⟨3, 5, 3, 3, 35, 144, none⟩,
   ⟨3, 6, 3, 1, 17, 144, some (128, 8)⟩,
   ⟨4, 6, 3, 1, 49, 144, some (256, 16)⟩,
   ⟨4, 7, 5, 3, 67, 576, some (256, 48)⟩]

def Row.lower (r : Row) (k : ℕ) : ℕ := r.u0 + r.period * k

def Row.upper (r : Row) (k : ℕ) : ℕ :=
  (3 ^ r.D * r.u0 - 1) / 2 ^ r.g + ((3 ^ r.D * r.period) / 2 ^ r.g) * k

private theorem select_row : ∀ (d : Fin 5) (j : Fin 2),
    1 ≤ d.val → ∃ r ∈ rows, d.val = r.d ∧ d.val + 2 + j.val = r.D := by
  decide +kernel

private theorem reference_table : ∀ r ∈ rows,
    3 ^ r.D * r.z = 1 + 2 ^ r.g * ((3 ^ r.D * r.z - 1) / 2 ^ r.g) ∧
      Odd ((3 ^ r.D * r.z - 1) / 2 ^ r.g) := by
  decide +kernel

private theorem width_of_dvd {g u : ℕ} (hu : u % 4 < u)
    (h : 2 ^ (g + 1) ∣ u - u % 4) :
    ∃ s t : ℕ, g < s ∧ Odd t ∧ u = u % 4 + 2 ^ s * t := by
  obtain ⟨q, hq⟩ := h
  have pq : 0 < q := by
    by_contra! hn
    have : q = 0 := by omega
    simp [this] at hq
    omega
  obtain ⟨s, t, ht, ot⟩ := adaptive_exists_odd_part q pq
  rw [ht, ← Nat.mul_assoc, ← pow_add] at hq
  exact ⟨g + 1 + s, t, by omega, ot, by omega⟩

private theorem row_data (r : Row) (hr : r ∈ rows) (k : ℕ) :
    TiedData r.d r.D r.g (r.lower k) (r.upper k) := by
  have zMod : r.lower k % 4 = r.z := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Row.lower] <;> omega
  have ref : ∃ z : ℕ, Odd z ∧ 3 ^ r.D * (r.lower k % 4) = 1 + 2 ^ r.g * z := by
    rw [zMod]
    exact ⟨_, (reference_table r hr).2, (reference_table r hr).1⟩
  have phase : r.D = triplingFiniteUpperPhase r.d (r.lower k) := by
    symm
    apply finiteUpper_phase_forced
    · simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rw [Nat.mul_mod, zMod]
      simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨?_, ?_, phase, ?_, ?_, ?_, ?_, ?_, ref, width_of_dvd ?_ ?_⟩
  all_goals
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Row.lower, Row.upper, Nat.odd_iff, Nat.dvd_iff_mod_eq_zero] <;> omega

private theorem recover {r : Row} (hr : r ∈ rows) {g u v : ℕ}
    (h : TiedData r.d r.D g u v) :
    g = r.g ∧ ∃ k, u = r.lower k ∧ v = r.upper k := by
  have phaseMod := finiteUpper_phase_mod (d := r.d) h.odd_u
  rw [← h.phase, Nat.mul_mod] at phaseMod
  have odd := Nat.odd_iff.mp h.odd_u
  have zMod : u % 4 = r.z := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num at phaseMod ⊢ <;> omega
  obtain ⟨z, oz, href⟩ := h.reference
  rw [zMod] at href
  have table := reference_table r hr
  have clock : g = r.g :=
    (Erdos1135.Tao.two_pow_mul_odd_cancel oz table.2
      (Nat.add_left_cancel (href.symm.trans table.1))).1
  subst g
  obtain ⟨s, t, hs, _, hw⟩ := h.width
  obtain ⟨q, hq⟩ : 2 ^ (r.g + 1) ∣ 2 ^ s * t :=
    (Nat.pow_dvd_pow 2 (show r.g + 1 ≤ s by omega)).trans (dvd_mul_right _ _)
  have binary : u = r.z + 2 ^ (r.g + 1) * q := by rw [hw, hq, zMod]
  have adm := h.admitted
  have lower : u = r.lower (u / r.period) := by
    clear h phaseMod odd zMod oz href table hs hw hq
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Row.lower] at binary adm ⊢ <;> omega
  refine ⟨rfl, u / r.period, lower, ?_⟩
  have shape := (row_data r hr (u / r.period)).upper_eq
  rw [← lower] at shape
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    (Nat.add_left_cancel (h.upper_eq.symm.trans shape))

/-- Exactly the eight physical rows, before applying the historical coverage guards. -/
theorem classify {d D g u v : ℕ} :
    TiedData d D g u v ↔
      ∃ r ∈ rows, d = r.d ∧ D = r.D ∧ g = r.g ∧ ∃ k : ℕ, u = r.lower k ∧ v = r.upper k := by
  constructor
  · intro h
    let i : Fin 5 := ⟨d, by have := h.depth_le; omega⟩
    have hd : 1 ≤ i.val := h.depth_pos
    have phases := finiteUpper_phase_cases d u
    rw [← h.phase] at phases
    obtain ⟨r, hr, hd', hD'⟩ : ∃ r ∈ rows, d = r.d ∧ D = r.D := by
      rcases phases with hp | hp
      · obtain ⟨r, hr, hd', hD'⟩ := select_row i 0 hd
        exact ⟨r, hr, hd', hp.trans hD'⟩
      · obtain ⟨r, hr, hd', hD'⟩ := select_row i 1 hd
        exact ⟨r, hr, hd', hp.trans hD'⟩
    refine ⟨r, hr, hd', hD', recover hr ?_⟩
    simpa only [← hd', ← hD'] using h
  · rintro ⟨r, hr, rfl, rfl, rfl, k, rfl, rfl⟩
    exact row_data r hr k

/-- The whole parent progression of each marked row meets a literal class of the adopted rank. -/
theorem charge_masks (r : Row) (hr : r ∈ rows) (k : ℕ) {c : ℕ × ℕ}
    (hc : r.mask = some c) : c ∈ banned ∧ (2 ^ r.d * r.lower k) % c.1 = c.2 := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hc
  all_goals
    subst c
    refine ⟨by decide +kernel, ?_⟩
    norm_num [Row.lower] <;> omega

/-- These are the two live profiles, written in the rank's (clock, depth, phase) order. -/
def IsTiedProfile (g d D : ℕ) : Prop := g = 3 ∧ D = 5 ∧ (d = 2 ∨ d = 3)

theorem free_profile {d D g u v : ℕ} (data : TiedData d D g u v)
    (free : Free (2 ^ d * u)) : IsTiedProfile g d D := by
  obtain ⟨r, hr, rfl, rfl, rfl, k, rfl, rfl⟩ := classify.mp data
  have unmarked : r.mask = none := by
    cases hm : r.mask with
    | none => rfl
    | some c =>
      obtain ⟨mem, eq⟩ := charge_masks r hr k hm
      exact (free c mem eq).elim
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at unmarked <;> norm_num [IsTiedProfile]

/-- Each live profile has a physical Free parent at this same rank. -/
theorem free_examples :
    (TiedData 2 5 3 115 3493 ∧ Free 460) ∧ (TiedData 3 5 3 35 1063 ∧ Free 280) := by
  refine ⟨⟨row_data (rows[3]!) (by decide +kernel) 0, by decide +kernel⟩,
    ⟨row_data (rows[4]!) (by decide +kernel) 0, by decide +kernel⟩⟩

private theorem two_five_coordinates {d u v : ℕ} (hd : d = 2 ∨ d = 3) (ov : Odd v)
    (adm : (2 ^ d * u) % 9 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 3 * v) :
    (d = 2 ∧ ∃ k, u = 115 + 144 * k ∧ v = 3493 + 4374 * k) ∨
    (d = 3 ∧ ∃ k, u = 35 + 144 * k ∧ v = 1063 + 4374 * k) := by
  norm_num at shape
  have h16 : u % 16 = 3 := by
    clear hd adm
    have odd := Nat.odd_iff.mp ov
    omega
  rcases hd with rfl | rfl
  · norm_num at adm
    have lower : u = 115 + 144 * (u / 144) := by clear ov shape; omega
    exact Or.inl ⟨rfl, u / 144, lower, by rw [lower] at shape; omega⟩
  · norm_num at adm
    have lower : u = 35 + 144 * (u / 144) := by clear ov shape; omega
    exact Or.inr ⟨rfl, u / 144, lower, by rw [lower] at shape; omega⟩

/-- Every physical input on either live profile has the tied arithmetic data. -/
theorem two_free_data {d u v : ℕ} (hd : d = 2 ∨ d = 3) (ov : Odd v)
    (adm : (2 ^ d * u) % 9 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 3 * v) :
    TiedData d 5 3 u v := by
  rcases two_five_coordinates hd ov adm shape with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩
  · exact row_data (rows[3]!) (by decide +kernel) k
  · exact row_data (rows[4]!) (by decide +kernel) k

/-- The common four-step landing and the two strict receivers at their own original parents. -/
theorem receivers {d u v : ℕ} (hd : d = 2 ∨ d = 3) (ov : Odd v)
    (adm : (2 ^ d * u) % 9 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 3 * v) :
    ∃ x w : ℕ, u = 3 + 16 * w ∧ x = 2 + 9 * w ∧
      shortcutStep^[4] u = x ∧ v + 17 = 54 * x ∧
      9 * (2 ^ d * u) = 2 ^ d * (16 * x - 5) ∧
      (d = 2 → 8 ∣ x → 38 * (x / 8) < 2 ^ d * u) ∧
      (d = 3 → 4 ∣ x → 38 * (x / 4) < 2 ^ d * u) := by
  rcases two_five_coordinates hd ov adm shape with ⟨rfl, k, rfl, rfl⟩ | ⟨rfl, k, rfl, rfl⟩
  · refine ⟨65 + 81 * k, 7 + 9 * k, by omega, (ClockThreeTwoFiveRow.x_two_mod_nine k).1,
      ClockThreeTwoFiveRow.lower_arm k, (ClockThreeTwoFiveRow.coords k).2.2.2.2.2, ?_, ?_, by omega⟩
    · omega
    · intro _ h
      change 38 * ((65 + 81 * k) / 8) < 4 * (115 + 144 * k)
      rw [← (ClockThreeTwoFiveRow.coords k).1]
      exact ClockThreeTwoFiveRow.lower_paid k (Nat.mod_eq_zero_of_dvd h)
  · refine ⟨20 + 81 * k, 2 + 9 * k, by omega, (ClockThreeTwoFiveRow.x_two_mod_nine k).2,
      ClockThreeThreeFiveLimit.lower_arm k, (ClockThreeThreeFiveLimit.coords k).2.2.2.2.2,
      ?_, by omega, ?_⟩
    · omega
    · intro _ h
      change 38 * ((20 + 81 * k) / 4) < 8 * (35 + 144 * k)
      rw [← (ClockThreeThreeFiveLimit.coords k).1]
      exact ClockThreeThreeFiveLimit.lower_paid k (Nat.mod_eq_zero_of_dvd h)

/-- The six marked rows compare using the existing 38-interval at their original parents. -/
theorem charged_comparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d D g u v : ℕ} (data : TiedData d D g u v) (marked : ¬ IsTiedProfile g d D)
    (below : TriplingAgreementBelowWith rank P (2 ^ d * u)) : P u ↔ P v := by
  have charged : ¬ Free (2 ^ d * u) := fun free => marked (free_profile data free)
  have par : TriplingFiniteUpperParameters (2 ^ d * u) d u g v :=
    ⟨by have := data.depth_le; omega, rfl, data.odd_u, data.clock_ge, data.odd_v,
      by rw [← data.phase]; exact data.upper_eq⟩
  apply (triplingFiniteUpper_comparison hp par).mp
  exact TriplingLowClockRank.charged hp (Nat.mul_pos (by positivity) data.odd_u.pos)
    (TriplingChargedClassRank.rank_charged charged).symm.le
    (fun _ pos fee => TriplingClockThreeJointFourthTree.interval hp
      (TriplingChargedClassRank.prices banned) below pos fee)

def TiedRemaining (P : ℕ → Prop) : Prop :=
  ∀ d u v : ℕ, (d = 2 ∨ d = 3) → Free (2 ^ d * u) → TiedData d 5 3 u v →
    TriplingAgreementBelowWith rank P (2 ^ d * u) → (P u ↔ P v)

def RemainingExceptTied (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → ¬ IsTiedProfile g d D → Free (2 ^ d * u) →
    (2 ^ d * u) % 9 = 1 → Odd u → Odd v → 3 ^ D * u = 1 + 2 ^ g * v →
    TriplingAgreementBelowWith rank P (2 ^ d * u) → (P u ↔ P v)

/-- Separate the two tied callbacks from the other twelve at the identical rank. -/
theorem remaining_iff (P : ℕ → Prop) : Remaining P ↔ (RemainingExceptTied P ∧ TiedRemaining P) := by
  constructor
  · intro low
    refine ⟨fun d D g u v h _ => low d D g u v h, ?_⟩
    intro d u v hd free data below
    have profile : Profile 3 d 5 := by
      rcases hd with rfl | rfl <;>
        norm_num [Profile, TriplingLowClockFreeProfiles.Profile]
    exact low d 5 3 u v profile free data.admitted data.odd_u data.odd_v data.upper_eq below
  · rintro ⟨other, tied⟩ d D g u v profile free adm ou ov shape below
    by_cases ht : IsTiedProfile g d D
    · obtain ⟨rfl, rfl, hd⟩ := ht
      exact tied d u v hd free (two_free_data hd ov adm shape) below
    · exact other d D g u v profile ht free adm ou ov shape below

/-- Slot j of OOOOHOOOHHH, with 1 for an odd step. -/
def minus17Bit (j : Fin 11) : ℕ :=
  if j.val ≤ 3 ∨ (5 ≤ j.val ∧ j.val ≤ 7) then 1 else 0

def Minus17Word (n : ℕ) : Prop :=
  ∀ j : Fin 11, (shortcutStep^[j.val] n) % 2 = minus17Bit j

def Minus17Laps (n : ℕ) : ℕ → Prop
  | 0 => True
  | r + 1 => Minus17Word n ∧ Minus17Laps (shortcutStep^[11] n) r

private theorem twice_step {n : ℕ} (bit : Fin 2) (h : n % 2 = bit.val) :
    2 * shortcutStep n = if bit.val = 1 then 3 * n + 1 else n := by
  split_ifs with hb
  · have ho : ¬ Even n := by rw [Nat.not_even_iff_odd, Nat.odd_iff, h, hb]
    rw [shortcutStep, ite_eq_right ho]
    omega
  · have hz : bit.val = 0 := by have := bit.isLt; omega
    have he : Even n := Nat.even_iff.mpr (h.trans hz)
    rw [shortcutStep, ite_eq_left he]
    omega

private theorem word_linear (a : ℕ → ℕ) (n : ℕ) (zero : a 0 = n)
    (step : ∀ j : Fin 11, 2 * a (j.val + 1) =
      if minus17Bit j = 1 then 3 * a j.val + 1 else a j.val) :
    2 ^ 11 * (a 11 + 17) = 3 ^ 7 * (n + 17) := by
  have h0 := step ⟨0, by decide⟩
  have h1 := step ⟨1, by decide⟩
  have h2 := step ⟨2, by decide⟩
  have h3 := step ⟨3, by decide⟩
  have h4 := step ⟨4, by decide⟩
  have h5 := step ⟨5, by decide⟩
  have h6 := step ⟨6, by decide⟩
  have h7 := step ⟨7, by decide⟩
  have h8 := step ⟨8, by decide⟩
  have h9 := step ⟨9, by decide⟩
  have h10 := step ⟨10, by decide⟩
  clear step
  norm_num [minus17Bit] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  calc
    _ = 1024 * (2 * a 11) + 34816 := by ring
    _ = 512 * (2 * a 10) + 34816 := by rw [h10]; ring
    _ = 256 * (2 * a 9) + 34816 := by rw [h9]; ring
    _ = 128 * (2 * a 8) + 34816 := by rw [h8]; ring
    _ = 192 * (2 * a 7) + 34944 := by rw [h7]; ring
    _ = 288 * (2 * a 6) + 35136 := by rw [h6]; ring
    _ = 432 * (2 * a 5) + 35424 := by rw [h5]; ring
    _ = 216 * (2 * a 4) + 35424 := by rw [h4]; ring
    _ = 324 * (2 * a 3) + 35640 := by rw [h3]; ring
    _ = 486 * (2 * a 2) + 35964 := by rw [h2]; ring
    _ = 729 * (2 * a 1) + 36450 := by rw [h1]; ring
    _ = _ := by rw [h0, zero]; ring

/-- The exact affine effect for every input whose actual iterates match the word. -/
theorem minus17_affine {n : ℕ} (word : Minus17Word n) :
    2 ^ 11 * (shortcutStep^[11] n + 17) = 3 ^ 7 * (n + 17) := by
  apply word_linear (fun j => shortcutStep^[j] n) n rfl
  intro j
  change 2 * shortcutStep^[j.val + 1] n =
    if minus17Bit j = 1 then 3 * shortcutStep^[j.val] n + 1 else shortcutStep^[j.val] n
  rw [Function.iterate_succ_apply']
  have small : minus17Bit j < 2 := by unfold minus17Bit; split <;> decide
  exact twice_step ⟨minus17Bit j, small⟩ (word j)

theorem lap_effect {n r : ℕ} (trace : Minus17Laps n r) :
    2 ^ (11 * r) * (shortcutStep^[11 * r] n + 17) = 3 ^ (7 * r) * (n + 17) := by
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    obtain ⟨word, tail⟩ := trace
    rw [show 11 * (r + 1) = 11 * r + 11 by ring, Function.iterate_add_apply, pow_add,
      show 7 * (r + 1) = 7 * r + 7 by ring, pow_add]
    calc
      _ = 2 ^ 11 * (2 ^ (11 * r) * (shortcutStep^[11 * r] (shortcutStep^[11] n) + 17)) := by ring
      _ = 3 ^ (7 * r) * (2 ^ 11 * (shortcutStep^[11] n + 17)) := by rw [ih tail]; ring
      _ = _ := by rw [minus17_affine word]; ring

private theorem laps_not_lt {x y r s : ℕ} (hx : x % 9 = 2)
    (h : 3 ^ (7 * r) * (2 ^ (11 * s) * x) = 3 ^ (7 * s) * (2 ^ (11 * r) * y)) :
    ¬ r < s := by
  intro lt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt lt)
  have hpow : (3 : ℕ) ^ (7 * s) = 3 ^ (7 * r) * 3 ^ (7 * (k + 1)) := by
    rw [hk, show 7 * (r + 1 + k) = 7 * r + 7 * (k + 1) by ring, pow_add]
  rw [hpow, Nat.mul_assoc] at h
  have eq : 2 ^ (11 * s) * x = 3 ^ (7 * (k + 1)) * (2 ^ (11 * r) * y) :=
    Nat.eq_of_mul_eq_mul_left (by positivity) h
  have div : 3 ∣ 2 ^ (11 * s) * x := by
    rw [eq]
    exact ((Nat.pow_dvd_pow 3 (show 1 ≤ 7 * (k + 1) by omega)).trans (dvd_mul_right _ _) :
      3 ^ 1 ∣ _)
  rcases Nat.prime_three.dvd_mul.mp div with powDiv | xDiv
  · have := Nat.prime_three.dvd_of_dvd_pow powDiv
    norm_num at this
  · obtain ⟨k, eq⟩ := xDiv
    clear lt hk hpow h div
    omega

private theorem physical_offset {x : ℕ} (h : x % 9 = 2) :
    54 * x - 17 + 17 = 54 * x := by omega

/-- Equal signed-cycle endpoints at complete laps force equal lap counts and the same physical x. -/
theorem cycle_meeting {x y r s : ℕ} (hx : x % 9 = 2) (hy : y % 9 = 2)
    (hr : Minus17Laps (54 * x - 17) r) (hs : Minus17Laps (54 * y - 17) s)
    (h : shortcutStep^[11 * r] (54 * x - 17) = shortcutStep^[11 * s] (54 * y - 17)) :
    r = s ∧ x = y := by
  have er := lap_effect hr
  have es := lap_effect hs
  rw [physical_offset hx, h] at er
  rw [physical_offset hy] at es
  have cross :
      3 ^ (7 * r) * (2 ^ (11 * s) * x) = 3 ^ (7 * s) * (2 ^ (11 * r) * y) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 54)
    calc
      _ = 2 ^ (11 * s) * (3 ^ (7 * r) * (54 * x)) := by ring
      _ = 2 ^ (11 * r) * (3 ^ (7 * s) * (54 * y)) := by rw [← er, ← es]; ring
      _ = _ := by ring
  have same : r = s := Nat.le_antisymm (Nat.le_of_not_gt (laps_not_lt hy cross.symm))
    (Nat.le_of_not_gt (laps_not_lt hx cross))
  subst s
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity)
    (Nat.eq_of_mul_eq_mul_left (by positivity) cross)⟩

theorem no_nonzero_lapse {x y r : ℕ} (hx : x % 9 = 2) (hy : y % 9 = 2) (hr : 0 < r)
    (trace : Minus17Laps (54 * x - 17) r) :
    shortcutStep^[11 * r] (54 * x - 17) ≠ 54 * y - 17 := by
  intro h
  have same := cycle_meeting hx hy trace (show Minus17Laps (54 * y - 17) 0 from trivial)
    (by simpa using h)
  exact (Nat.ne_of_gt hr) same.1

#print axioms classify
#print axioms charge_masks
#print axioms free_examples
#print axioms charged_comparison
#print axioms remaining_iff
#print axioms receivers
#print axioms cycle_meeting
#print axioms no_nonzero_lapse

end CollatzConjecture.TriplingShallowTiedProfiles
