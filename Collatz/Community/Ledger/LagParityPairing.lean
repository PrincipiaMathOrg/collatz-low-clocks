import Mathlib

/-!
# Lag-parity pairing: the combinatorial core of the shift-12 reduction

The reduction step of the lag-parity route (`notes/swarm/lag-parity.md` §reduction, Principia
note n-0b89c0d799 §4) is pure finite combinatorics. Setting: a finite set `P` of pairs, a gap
`A : ι → ℤ`, a parity rule `f : ℤ → Bool` with `χ p = f (A p)`, a shift `d` (= 12 in the note),
and `N a = #{p ∈ P : A p = a}`. Sums over `a` run over any finite `S` that contains `A p` and
`A p - d` for every `p ∈ P` (outside such an `S` every summand below is `0`, so these are the
sums over all of `ℤ`); `supp P A d` is the smallest such `S`.

Unconditional forms (no antiperiod hypothesis; the bad shifts are carried as error terms):
* `two_mul_card_ge_sum_min`: `Σ_{a ∈ S, f (a+d) ≠ f a} min (N a) (N (a+d)) ≤ 2·#{χ}`.
* `abs_four_mul_card_sub_le`:
  `|4·#{χ} - 2·#P| ≤ Σ_{a ∈ S} |N (a+d) - N a| + 2·Σ_{a ∈ S, f (a+d) = f a} N (a+d)`.

Antiperiodic forms (`f (a+d) = !f a` for all `a`), the note's statements:
* `card_ge_half_sum_min`: `#{χ} ≥ ½·Σ_a min (N a) (N (a+d))`.
* `abs_card_sub_half_le`: `|#{χ} - ½·#P| ≤ ¼·Σ_a |N (a+d) - N a|`.

The instance `f a = odd (nint (a·log₂3))`, `d = 12`:
* `twelve_log_bounds`: `19.01 < 12·log₂3 < 19.02` (from `2^1901 < 3^1200 < 2^1902`).
* `B_shift_iff`: for `B` with `|B a - a·log₂3| < ½`, `B (a+12) = B a + 19` iff
  `r a + (12·log₂3 - 19) < ½`, where `r a = a·log₂3 - B a`; otherwise `B (a+12) = B a + 20`
  (`B_shift_cases`). So the antiperiod is NOT global: it fails exactly when `r a ≥ ½ - 0.0196`
  (numerically first at `a = 47`, where `r = 0.4932`; density `≈ 0.0196`).
* `B_shift_of_lt`: `r a < 0.48` suffices (the note's restriction `ρ* ≤ 0.48`).
* `lag_parity_lower`: `Σ_{a ∈ S, r a < 0.48} min (N a) (N (a+12)) ≤ 2·#{p : Odd (B (A p))}`.
-/

namespace CollatzConjecture.Ceiling.LagParityPairing

open Finset

variable {ι : Type*}

/-- `N P A a = #{p ∈ P : A p = a}`. -/
def N (P : Finset ι) (A : ι → ℤ) (a : ℤ) : ℕ := (P.filter fun p => A p = a).card

/-- The canonical finite support: `A p` and `A p - d` for `p ∈ P`. -/
def supp (P : Finset ι) (A : ι → ℤ) (d : ℤ) : Finset ℤ :=
  P.image A ∪ P.image fun p => A p - d

lemma mem_supp (P : Finset ι) (A : ι → ℤ) (d : ℤ) {p : ι} (hp : p ∈ P) : A p ∈ supp P A d :=
  mem_union_left _ (mem_image_of_mem _ hp)

lemma mem_supp' (P : Finset ι) (A : ι → ℤ) (d : ℤ) {p : ι} (hp : p ∈ P) :
    A p - d ∈ supp P A d :=
  mem_union_right _ (mem_image_of_mem (fun p => A p - d) hp)

/-- Fiber decomposition. -/
lemma sum_eq_sum_N (P : Finset ι) (A : ι → ℤ) (S : Finset ℤ) (hS : ∀ p ∈ P, A p ∈ S)
    (g : ℤ → ℤ) : ∑ p ∈ P, g (A p) = ∑ a ∈ S, (N P A a : ℤ) * g a := by
  rw [← sum_fiberwise_of_maps_to hS]
  refine sum_congr rfl fun a _ => ?_
  rw [N, sum_congr rfl (g := fun _ => g a) (fun p hp => by rw [(mem_filter.mp hp).2])]
  simp

/-- Shifted fiber decomposition. -/
lemma sum_eq_sum_N_shift (P : Finset ι) (A : ι → ℤ) (d : ℤ) (S : Finset ℤ)
    (hS : ∀ p ∈ P, A p - d ∈ S) (g : ℤ → ℤ) :
    ∑ p ∈ P, g (A p) = ∑ a ∈ S, (N P A (a + d) : ℤ) * g (a + d) := by
  rw [← sum_fiberwise_of_maps_to hS]
  refine sum_congr rfl fun a _ => ?_
  have hfil : (P.filter fun p => A p - d = a) = P.filter fun p => A p = a + d := by
    ext p; simp [sub_eq_iff_eq_add]
  rw [hfil, N, sum_congr rfl (g := fun _ => g (a + d))
    (fun p hp => by rw [(mem_filter.mp hp).2])]
  simp

/-- The indicator count: `#{p ∈ P : f (A p)} = Σ_p [f (A p)]`. -/
lemma card_eq_sum (P : Finset ι) (A : ι → ℤ) (f : ℤ → Bool) :
    ((P.filter fun p => f (A p)).card : ℤ) = ∑ p ∈ P, (if f (A p) then 1 else 0 : ℤ) := by
  rw [card_filter]; push_cast; rfl

/-- `2·#{χ} = Σ_a (N a [f a] + N (a+d) [f (a+d)])`. -/
lemma two_mul_card_eq (P : Finset ι) (A : ι → ℤ) (f : ℤ → Bool) (d : ℤ) (S : Finset ℤ)
    (hS : ∀ p ∈ P, A p ∈ S) (hS' : ∀ p ∈ P, A p - d ∈ S) :
    2 * ((P.filter fun p => f (A p)).card : ℤ) =
      ∑ a ∈ S, ((N P A a : ℤ) * (if f a then 1 else 0) +
        (N P A (a + d) : ℤ) * (if f (a + d) then 1 else 0)) := by
  rw [sum_add_distrib, card_eq_sum,
    ← sum_eq_sum_N P A S hS (fun a => if f a then 1 else 0),
    ← sum_eq_sum_N_shift P A d S hS' (fun a => if f a then 1 else 0)]
  ring

/-- **(i), unconditional.** Every shift `a ↦ a+d` across which `f` flips contributes
`min (N a) (N (a+d))` to twice the count of `χ`. -/
theorem two_mul_card_ge_sum_min (P : Finset ι) (A : ι → ℤ) (f : ℤ → Bool) (d : ℤ)
    (S : Finset ℤ) (hS : ∀ p ∈ P, A p ∈ S) (hS' : ∀ p ∈ P, A p - d ∈ S) :
    ∑ a ∈ S.filter (fun a => f (a + d) ≠ f a), min (N P A a) (N P A (a + d)) ≤
      2 * (P.filter fun p => f (A p)).card := by
  have key := two_mul_card_eq P A f d S hS hS'
  zify
  rw [key]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_).trans' (sum_le_sum ?_)
  · intro a _ _
    split_ifs <;> positivity
  · intro a ha
    have hne := (mem_filter.mp ha).2
    cases hfa : f a <;> cases hfd : f (a + d) <;> simp_all

/-- The per-class bound behind (ii). -/
lemma term_bound (x y : ℤ) (_hx : 0 ≤ x) (hy : 0 ≤ y) (u v : Bool) :
    |x * (if u then 1 else -1) + y * (if v then 1 else -1)| ≤
      |y - x| + (if v = u then 2 * y else 0) := by
  have e1 := le_abs_self (y - x)
  have e2 := neg_abs_le (y - x)
  cases u <;> cases v
  · show |x * (-1) + y * (-1)| ≤ |y - x| + 2 * y
    rw [abs_le]; constructor <;> linarith
  · show |x * (-1) + y * 1| ≤ |y - x| + 0
    rw [abs_le]; constructor <;> linarith
  · show |x * 1 + y * (-1)| ≤ |y - x| + 0
    rw [abs_le]; constructor <;> linarith
  · show |x * 1 + y * 1| ≤ |y - x| + 2 * y
    rw [abs_le]; constructor <;> linarith

/-- **(ii), unconditional.** -/
theorem abs_four_mul_card_sub_le (P : Finset ι) (A : ι → ℤ) (f : ℤ → Bool) (d : ℤ)
    (S : Finset ℤ) (hS : ∀ p ∈ P, A p ∈ S) (hS' : ∀ p ∈ P, A p - d ∈ S) :
    |4 * ((P.filter fun p => f (A p)).card : ℤ) - 2 * P.card| ≤
      ∑ a ∈ S, |(N P A (a + d) : ℤ) - N P A a| +
        2 * ∑ a ∈ S.filter (fun a => f (a + d) = f a), (N P A (a + d) : ℤ) := by
  have key := two_mul_card_eq P A f d S hS hS'
  have hP : (P.card : ℤ) = ∑ a ∈ S, (N P A a : ℤ) := by
    have := sum_eq_sum_N P A S hS (fun _ => 1); simpa using this
  have hP' : (P.card : ℤ) = ∑ a ∈ S, (N P A (a + d) : ℤ) := by
    have := sum_eq_sum_N_shift P A d S hS' (fun _ => 1); simpa using this
  have hlhs : 4 * ((P.filter fun p => f (A p)).card : ℤ) - 2 * P.card =
      ∑ a ∈ S, ((N P A a : ℤ) * (if f a then 1 else -1) +
        (N P A (a + d) : ℤ) * (if f (a + d) then 1 else -1)) := by
    have e : ∀ a, ((N P A a : ℤ) * (if f a then 1 else -1) +
        (N P A (a + d) : ℤ) * (if f (a + d) then 1 else -1)) =
        2 * ((N P A a : ℤ) * (if f a then 1 else 0) +
          (N P A (a + d) : ℤ) * (if f (a + d) then 1 else 0)) -
          (N P A a : ℤ) - N P A (a + d) := by
      intro a; split_ifs <;> ring
    rw [sum_congr rfl fun a _ => e a, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← key,
      ← hP, ← hP']
    ring
  rw [hlhs, mul_sum, sum_filter, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  exact term_bound (N P A a) (N P A (a + d)) (by positivity) (by positivity) (f a) (f (a + d))

/-! ### Antiperiodic forms (the note's statements) -/

/-- **(i)** under the antiperiod `f (a+d) = !f a`: `#{χ} ≥ ½·Σ_a min (N a) (N (a+d))`. -/
theorem card_ge_half_sum_min (P : Finset ι) (A : ι → ℤ) (f : ℤ → Bool) (d : ℤ)
    (hf : ∀ a, f (a + d) = !f a) :
    (1 / 2 : ℚ) * ∑ a ∈ supp P A d, (min (N P A a) (N P A (a + d)) : ℚ) ≤
      (P.filter fun p => f (A p)).card := by
  have h := two_mul_card_ge_sum_min P A f d (supp P A d) (fun p hp => mem_supp P A d hp)
    (fun p hp => mem_supp' P A d hp)
  rw [filter_true_of_mem (fun a _ => by rw [hf]; cases f a <;> decide)] at h
  have h' : (∑ a ∈ supp P A d, (min (N P A a) (N P A (a + d)) : ℚ)) ≤
      2 * ((P.filter fun p => f (A p)).card : ℚ) := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast at this
    exact this
  linarith

/-- **(ii)** under the antiperiod `f (a+d) = !f a`:
`|#{χ} - ½·#P| ≤ ¼·Σ_a |N (a+d) - N a|`. -/
theorem abs_card_sub_half_le (P : Finset ι) (A : ι → ℤ) (f : ℤ → Bool) (d : ℤ)
    (hf : ∀ a, f (a + d) = !f a) :
    |((P.filter fun p => f (A p)).card : ℚ) - P.card / 2| ≤
      (1 / 4 : ℚ) * ∑ a ∈ supp P A d, |(N P A (a + d) : ℚ) - N P A a| := by
  have h := abs_four_mul_card_sub_le P A f d (supp P A d) (fun p hp => mem_supp P A d hp)
    (fun p hp => mem_supp' P A d hp)
  have hemp : (supp P A d).filter (fun a => f (a + d) = f a) = ∅ :=
    filter_false_of_mem (fun a _ => by rw [hf]; cases f a <;> decide)
  rw [hemp] at h
  simp only [sum_empty, mul_zero, add_zero] at h
  have h' := (Int.cast_le (R := ℚ)).mpr h
  push_cast at h'
  rw [abs_le] at h' ⊢
  constructor <;> linarith [h'.1, h'.2]

/-! ### The instance `f a = odd (nint (a·log₂3))`, `d = 12` -/

lemma lt_mul_logb {m n : ℕ} (h : 2 ^ m < 3 ^ n) : (m : ℝ) < n * Real.logb 2 3 := by
  have hR : (2 : ℝ) ^ m < (3 : ℝ) ^ n := by exact_mod_cast h
  have := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos (by norm_num) _) hR
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

lemma mul_logb_lt {m n : ℕ} (h : 3 ^ n < 2 ^ m) : (n : ℝ) * Real.logb 2 3 < m := by
  have hR : (3 : ℝ) ^ n < (2 : ℝ) ^ m := by exact_mod_cast h
  have := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos (by norm_num) _) hR
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this

/-- `19.01 < 12·log₂3 < 19.02`, from `2^1901 < 3^1200 < 2^1902` (checked by `decide +kernel`). -/
theorem twelve_log_bounds :
    (1901 / 100 : ℝ) < 12 * Real.logb 2 3 ∧ 12 * Real.logb 2 3 < 1902 / 100 := by
  have lo := lt_mul_logb (m := 1901) (n := 1200) (by decide +kernel)
  have hi := mul_logb_lt (m := 1902) (n := 1200) (by decide +kernel)
  push_cast at lo hi
  constructor <;> linarith

/-- Two integers within `½` of the same real are equal. -/
lemma int_eq_of_near {m n : ℤ} {x : ℝ} (hm : |(m : ℝ) - x| < 1 / 2) (hn : |(n : ℝ) - x| < 1 / 2) :
    m = n := by
  rw [abs_lt] at hm hn
  have h1 : ((m : ℝ) - n) < 1 := by linarith
  have h2 : -1 < ((m : ℝ) - n) := by linarith
  have h1' : m - n < 1 := by exact_mod_cast h1
  have h2' : -1 < m - n := by exact_mod_cast h2
  omega

/-- The shift law of a nearest-integer form `B` of `a·log₂3`: `B (a+12) = B a + 19` exactly
when `r a + (12·log₂3 - 19) < ½`, where `r a = a·log₂3 - B a`. -/
theorem B_shift_iff (B : ℤ → ℤ) (hB : ∀ a : ℤ, |(B a : ℝ) - a * Real.logb 2 3| < 1 / 2)
    (a : ℤ) :
    B (a + 12) = B a + 19 ↔
      (a : ℝ) * Real.logb 2 3 - B a + (12 * Real.logb 2 3 - 19) < 1 / 2 := by
  have ha := hB a
  have ha12 := hB (a + 12)
  have hb := twelve_log_bounds
  constructor
  · intro h
    rw [h] at ha12
    push_cast at ha12
    rw [abs_lt] at ha12
    linarith [ha12.1]
  · intro h
    refine int_eq_of_near (x := ((a + 12 : ℤ) : ℝ) * Real.logb 2 3) ha12 ?_
    push_cast
    rw [abs_lt] at ha ⊢
    constructor <;> linarith [ha.1, ha.2]

/-- Otherwise the shift is `+20`: `B (a+12) - B a ∈ {19, 20}` always. -/
theorem B_shift_cases (B : ℤ → ℤ) (hB : ∀ a : ℤ, |(B a : ℝ) - a * Real.logb 2 3| < 1 / 2)
    (a : ℤ) : B (a + 12) = B a + 19 ∨ B (a + 12) = B a + 20 := by
  have ha := hB a
  have ha12 := hB (a + 12)
  have hb := twelve_log_bounds
  push_cast at ha12
  rw [abs_lt] at ha ha12
  have h1 : ((2 * (B (a + 12) - B a) : ℤ) : ℝ) < 41 := by push_cast; linarith [ha.1, ha12.2]
  have h2 : (18 : ℝ) < ((B (a + 12) - B a : ℤ) : ℝ) := by push_cast; linarith [ha.2, ha12.1]
  have h1' : 2 * (B (a + 12) - B a) < 41 := by exact_mod_cast h1
  have h2' : 18 < B (a + 12) - B a := by exact_mod_cast h2
  omega

/-- The note's sufficient condition: `r a < 0.48` gives `B (a+12) = B a + 19`. -/
theorem B_shift_of_lt (B : ℤ → ℤ) (hB : ∀ a : ℤ, |(B a : ℝ) - a * Real.logb 2 3| < 1 / 2)
    (a : ℤ) (h : (a : ℝ) * Real.logb 2 3 - B a < 48 / 100) : B (a + 12) = B a + 19 :=
  (B_shift_iff B hB a).2 (by linarith [twelve_log_bounds.2])

/-- Parity flips across a `+19` shift. -/
lemma odd_flip {B : ℤ → ℤ} {a : ℤ} (h : B (a + 12) = B a + 19) :
    decide (Odd (B (a + 12))) ≠ decide (Odd (B a)) := by
  rw [h]
  rcases Int.even_or_odd (B a) with he | ho
  · have : Odd (B a + 19) := he.add_odd (by decide)
    simp [this, Int.not_odd_iff_even.mpr he]
  · have : ¬ Odd (B a + 19) := by
      rw [Int.not_odd_iff_even]; exact ho.add_odd (by decide)
    simp [this, ho]

/-- **(i) for the lag-parity table.** With `χ p = odd (B (A p))`, every class `a` whose rounding
residual is `< 0.48` pairs with `a+12`:
`Σ_{a ∈ S, r a < 0.48} min (N a) (N (a+12)) ≤ 2·#{p ∈ P : Odd (B (A p))}`. -/
theorem lag_parity_lower (P : Finset ι) (A : ι → ℤ) (B : ℤ → ℤ)
    (hB : ∀ a : ℤ, |(B a : ℝ) - a * Real.logb 2 3| < 1 / 2) :
    ∑ a ∈ (supp P A 12).filter (fun a : ℤ => (a : ℝ) * Real.logb 2 3 - B a < 48 / 100),
        min (N P A a) (N P A (a + 12)) ≤
      2 * (P.filter fun p => Odd (B (A p))).card := by
  classical
  have h := two_mul_card_ge_sum_min P A (fun a => decide (Odd (B a))) 12 (supp P A 12)
    (fun p hp => mem_supp P A 12 hp) (fun p hp => mem_supp' P A 12 hp)
  simp only [decide_eq_true_eq] at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)) h
  intro a ha
  rw [mem_filter] at ha ⊢
  exact ⟨ha.1, odd_flip (B_shift_of_lt B hB a ha.2)⟩

end CollatzConjecture.Ceiling.LagParityPairing
