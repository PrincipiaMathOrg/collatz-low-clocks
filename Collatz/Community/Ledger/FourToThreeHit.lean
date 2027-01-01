import Collatz.Ledger.ShortcutOddCountMoment

/-!
# Direct 4-to-3 mergers on a residue class

Lean statements for n-09bbd42714 §1 with its correction n-9c14caf184 (part lean-1f7ac16a0b5c).
For any `x`, put `A = x + 36 * u` and `B = x + 27 * u`. A direct merger at depth `k` on the
class `u ≡ r (mod 2 ^ k)` is `Hit x k r`: `T^(k+2) A = T^k B` for every `u` in the class,
where `T = shortcutStep`. Along the parity word of `n`,
`2 ^ t * T^t n = 3 ^ a * n + c` with `a = shortcutOddCount t n` and `c = offset t n`
(`affine`). Write `a_A, c_A` for `A` at `t = k + 2` and `a_B, c_B` for `B` at `t = k`.

* `hit_iff` (hit equation): `Hit x k r ↔ a_A = a_B + 1 ∧ c_A = 3 ^ a_B * x + 4 * c_B`.
* `hit_iff_value` (value form): `Hit x k r` iff `T^(k+2) A = T^k B` at the single
  representative `u = r` and `a_A = a_B + 1`; `hit_iff_alpha` is the rational form
  `α_k = β_k` of the note, with `α_k = (3 ^ a_A * x + c_A) / 2 ^ (k+2)` and
  `β_k = (3 ^ a_B * x + c_B) / 2 ^ k`.
* `Hit.succ`, `Hit.mono` (absorbing): a hit at depth `k` persists at every larger depth on
  every subclass. `hits x k` is the decidable set of covered residues below `2 ^ k`, so
  `D_k = (hits x k).card / 2 ^ k`; `card_hits_le` gives `2 * #hits x k ≤ #hits x (k+1)`.
* `offset_bound`: `2 ^ a * (c + 2 ^ t) ≤ 3 ^ a * 2 ^ t` for every parity word, so
  `γ = c / 3 ^ a < 2 ^ (t - a)` (`gamma_lt`). On a hit `γ_A = x / 3 + 4 / 3 * γ_B`
  (`gamma_eq`), whence `x * 2 ^ a_A < 3 * 2 ^ (k+2)` (`hit_bound`) and `x < 3 * 2 ^ (k+1)`
  (`hit_depth`): the first hit depth satisfies `k > log₂ (x / 3) - 1`.
* `survivor`: if `x` is not a power of two, the class `x + 27 * u ≡ 0 (mod 2 ^ f)` has no hit
  at any depth `k ≤ f`; `exists_survivor` and `card_hits_lt` give `D_f ≤ 1 - 2 ^ (-f)`.

Everything is exact and parametric in `x`, `k` and `r`; no census or numerical table is used.
The limit `D_∞` of the note is not formalized here.
-/

namespace CollatzConjecture.FourToThreeHit

open Function

/-! ## The parity-word intercept -/

/-- The intercept of `k` shortcut steps along the parity word of `n`, by the first-step
recursion `c_(k+1)(n) = [n odd] 3 ^ (a_k (T n)) + 2 c_k (T n)`. -/
def offset : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n =>
    (if Even n then 0 else 3 ^ shortcutOddCount k (shortcutStep n)) +
      2 * offset k (shortcutStep n)

theorem two_mul_step_of_even {n : ℕ} (h : Even n) : 2 * shortcutStep n = n := by
  show 2 * (if Even n then n / 2 else (3 * n + 1) / 2) = n
  rw [ite_eq_left h]
  obtain ⟨m, rfl⟩ := h
  omega

theorem two_mul_step_of_not_even {n : ℕ} (h : ¬Even n) : 2 * shortcutStep n = 3 * n + 1 := by
  show 2 * (if Even n then n / 2 else (3 * n + 1) / 2) = 3 * n + 1
  rw [ite_eq_right h]
  obtain ⟨m, rfl⟩ := Nat.not_even_iff_odd.1 h
  omega

/-- The affine form of `k` shortcut steps along the parity word of `n`. -/
theorem affine (k n : ℕ) :
    2 ^ k * shortcutStep^[k] n = 3 ^ shortcutOddCount k n * n + offset k n := by
  induction k generalizing n with
  | zero =>
    show 2 ^ 0 * n = 3 ^ 0 * n + 0
    rw [pow_zero, pow_zero, Nat.add_zero]
  | succ k ih =>
    have h := ih (shortcutStep n)
    rw [iterate_succ_apply, shortcutOddCount, offset]
    have e : 2 ^ (k + 1) * shortcutStep^[k] (shortcutStep n) =
        3 ^ shortcutOddCount k (shortcutStep n) * (2 * shortcutStep n) +
          2 * offset k (shortcutStep n) := by
      rw [pow_succ, show 2 ^ k * 2 * shortcutStep^[k] (shortcutStep n) =
        2 * (2 ^ k * shortcutStep^[k] (shortcutStep n)) by ring, h]
      ring
    rw [e]
    by_cases hn : Even n
    · rw [ite_eq_left hn, ite_eq_left hn, two_mul_step_of_even hn]
      ring
    · rw [ite_eq_right hn, ite_eq_right hn, two_mul_step_of_not_even hn]
      ring

/-- The parity-word bound: `c ≤ 2 ^ (t - a) * (3 ^ a - 2 ^ a)`, attained when the odd steps
come last. -/
theorem offset_bound (k n : ℕ) :
    2 ^ shortcutOddCount k n * (offset k n + 2 ^ k) ≤ 3 ^ shortcutOddCount k n * 2 ^ k := by
  induction k generalizing n with
  | zero =>
    show 2 ^ 0 * (0 + 2 ^ 0) ≤ 3 ^ 0 * 2 ^ 0
    norm_num
  | succ k ih =>
    have h := ih (shortcutStep n)
    have hP : 2 ^ shortcutOddCount k (shortcutStep n) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) (shortcutOddCount_le k (shortcutStep n))
    rw [shortcutOddCount, offset]
    by_cases hn : Even n
    · rw [ite_eq_left hn, ite_eq_left hn, Nat.add_zero, Nat.zero_add, pow_succ]
      nlinarith [h]
    · rw [ite_eq_right hn, ite_eq_right hn, pow_succ, pow_succ, pow_succ]
      nlinarith [h, Nat.mul_le_mul_left (3 ^ shortcutOddCount k (shortcutStep n)) hP]

/-- `γ = c / 3 ^ a < 2 ^ t / 2 ^ a`. -/
theorem gamma_lt (k n : ℕ) :
    (offset k n : ℚ) / 3 ^ shortcutOddCount k n < 2 ^ k / 2 ^ shortcutOddCount k n := by
  have hb := offset_bound k n
  have hlt : 2 ^ shortcutOddCount k n * offset k n < 3 ^ shortcutOddCount k n * 2 ^ k := by
    have : 0 < 2 ^ shortcutOddCount k n * 2 ^ k := by positivity
    nlinarith [hb]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h' : ((2 ^ shortcutOddCount k n * offset k n : ℕ) : ℚ) <
      ((3 ^ shortcutOddCount k n * 2 ^ k : ℕ) : ℚ) := by exact_mod_cast hlt
  push_cast at h'
  linarith

theorem oddCount_offset_of_dvd {k n : ℕ} (h : 2 ^ k ∣ n) :
    shortcutOddCount k n = 0 ∧ offset k n = 0 := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have he : Even n :=
      even_iff_two_dvd.2 (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero k)) h)
    have h2 := two_mul_step_of_even he
    have hd : 2 ^ k ∣ shortcutStep n := by
      rw [pow_succ, ← h2, Nat.mul_comm 2 (shortcutStep n)] at h
      exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h
    obtain ⟨h3, h4⟩ := ih hd
    rw [shortcutOddCount, offset, ite_eq_left he, ite_eq_left he, h3, h4]
    exact ⟨rfl, rfl⟩

theorem offset_eq_zero {k n : ℕ} (h : shortcutOddCount k n = 0) : offset k n = 0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [shortcutOddCount] at h
    rw [offset]
    by_cases hn : Even n
    · rw [ite_eq_left hn] at h ⊢
      rw [ih (n := shortcutStep n) (by omega)]
    · rw [ite_eq_right hn] at h
      omega

/-- One odd step: the intercept is a power of two. -/
theorem offset_pow_of_one {k n : ℕ} (h : shortcutOddCount k n = 1) : ∃ s, offset k n = 2 ^ s := by
  induction k generalizing n with
  | zero =>
    change (0 : ℕ) = 1 at h
    omega
  | succ k ih =>
    rw [shortcutOddCount] at h
    rw [offset]
    by_cases hn : Even n
    · rw [ite_eq_left hn] at h ⊢
      obtain ⟨s, hs⟩ := ih (n := shortcutStep n) (by omega)
      exact ⟨s + 1, by rw [hs]; ring⟩
    · rw [ite_eq_right hn] at h ⊢
      have h0 : shortcutOddCount k (shortcutStep n) = 0 := by omega
      exact ⟨0, by simp [h0, offset_eq_zero h0]⟩

/-! ## The hit equation -/

/-- A direct merger at depth `k` on the class `u ≡ r (mod 2 ^ k)`. -/
def Hit (x k r : ℕ) : Prop :=
  ∀ u, u ≡ r [MOD 2 ^ k] → shortcutStep^[k + 2] (x + 36 * u) = shortcutStep^[k] (x + 27 * u)

theorem iterA (x k r t : ℕ) :
    shortcutStep^[k + 2] (x + 36 * (r + 2 ^ k * t)) =
      shortcutStep^[k + 2] (x + 36 * r) + 3 ^ shortcutOddCount (k + 2) (x + 36 * r) * 9 * t := by
  rw [show x + 36 * (r + 2 ^ k * t) = (x + 36 * r) + 2 ^ (k + 2) * (9 * t) by ring,
    shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  ring

theorem iterB (x k r t : ℕ) :
    shortcutStep^[k] (x + 27 * (r + 2 ^ k * t)) =
      shortcutStep^[k] (x + 27 * r) + 3 ^ shortcutOddCount k (x + 27 * r) * 27 * t := by
  rw [show x + 27 * (r + 2 ^ k * t) = (x + 27 * r) + 2 ^ k * (27 * t) by ring,
    shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  ring

theorem oddA_shift (x k r t : ℕ) :
    shortcutOddCount (k + 2) (x + 36 * (r + 2 ^ k * t)) =
      shortcutOddCount (k + 2) (x + 36 * r) := by
  rw [show x + 36 * (r + 2 ^ k * t) = (x + 36 * r) + 2 ^ (k + 2) * (9 * t) by ring,
    shortcutOddCount_add_pow]

theorem oddB_shift (x k r t : ℕ) :
    shortcutOddCount k (x + 27 * (r + 2 ^ k * t)) = shortcutOddCount k (x + 27 * r) := by
  rw [show x + 27 * (r + 2 ^ k * t) = (x + 27 * r) + 2 ^ k * (27 * t) by ring,
    shortcutOddCount_add_pow]

theorem slope_iff (a b : ℕ) : 3 ^ a * 9 = 3 ^ b * 27 ↔ a = b + 1 := by
  constructor
  · intro h
    have h' : 3 ^ (a + 2) = 3 ^ (b + 3) := by
      rw [pow_add, pow_add, show (3 : ℕ) ^ 2 = 9 by norm_num, show (3 : ℕ) ^ 3 = 27 by norm_num]
      exact h
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 3) h'
    omega
  · rintro rfl
    ring

/-- The value form: one representative and the odd counts decide a hit on the whole class. -/
theorem hit_iff_value (x k r : ℕ) :
    Hit x k r ↔ shortcutStep^[k + 2] (x + 36 * r) = shortcutStep^[k] (x + 27 * r) ∧
      shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) + 1 := by
  constructor
  · intro h
    have h0 := h r Nat.ModEq.rfl
    have h1 := h (r + 2 ^ k * 1) (Nat.add_mul_mod_self_left r (2 ^ k) 1)
    rw [iterA, iterB, h0] at h1
    refine ⟨h0, (slope_iff _ _).1 ?_⟩
    have h2 := Nat.add_left_cancel h1
    rw [Nat.mul_one, Nat.mul_one] at h2
    exact h2
  · rintro ⟨hv, hs⟩ u hu
    -- reduce both `r` and `u` to the least representative `r % 2 ^ k`
    have hr : r % 2 ^ k + 2 ^ k * (r / 2 ^ k) = r := Nat.mod_add_div r (2 ^ k)
    have hu' : r % 2 ^ k + 2 ^ k * (u / 2 ^ k) = u := by
      rw [← (hu : u % 2 ^ k = r % 2 ^ k)]
      exact Nat.mod_add_div u (2 ^ k)
    generalize r % 2 ^ k = q at hr hu'
    rw [← hr, iterA, iterB] at hv
    rw [← hr, oddA_shift, oddB_shift] at hs
    have hslope := (slope_iff _ _).2 hs
    rw [hslope] at hv
    have hq := Nat.add_right_cancel hv
    rw [← hu', iterA, iterB, hq, hslope]

/-- The hit equation of n-09bbd42714 §1: `a_A = a_B + 1` and `c_A - 4 c_B = 3 ^ a_B x`. -/
theorem hit_iff (x k r : ℕ) :
    Hit x k r ↔ shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) + 1 ∧
      offset (k + 2) (x + 36 * r) =
        3 ^ shortcutOddCount k (x + 27 * r) * x + 4 * offset k (x + 27 * r) := by
  rw [hit_iff_value]
  have hA := affine (k + 2) (x + 36 * r)
  have hB := affine k (x + 27 * r)
  constructor
  · rintro ⟨hv, hs⟩
    refine ⟨hs, ?_⟩
    rw [hs] at hA
    rw [hv] at hA
    have hA' : ((2 : ℤ) ^ (k + 2) * (shortcutStep^[k] (x + 27 * r) : ℤ)) =
        3 ^ (shortcutOddCount k (x + 27 * r) + 1) * ((x : ℤ) + 36 * r) +
          (offset (k + 2) (x + 36 * r) : ℤ) := by exact_mod_cast hA
    have hB' : ((2 : ℤ) ^ k * (shortcutStep^[k] (x + 27 * r) : ℤ)) =
        3 ^ shortcutOddCount k (x + 27 * r) * ((x : ℤ) + 27 * r) +
          (offset k (x + 27 * r) : ℤ) := by exact_mod_cast hB
    have : (offset (k + 2) (x + 36 * r) : ℤ) =
        3 ^ shortcutOddCount k (x + 27 * r) * (x : ℤ) + 4 * (offset k (x + 27 * r) : ℤ) := by
      linear_combination -hA' + 4 * hB'
    exact_mod_cast this
  · rintro ⟨hs, hc⟩
    refine ⟨?_, hs⟩
    rw [hs] at hA
    have hA' : ((2 : ℤ) ^ (k + 2) * (shortcutStep^[k + 2] (x + 36 * r) : ℤ)) =
        3 ^ (shortcutOddCount k (x + 27 * r) + 1) * ((x : ℤ) + 36 * r) +
          (offset (k + 2) (x + 36 * r) : ℤ) := by exact_mod_cast hA
    have hB' : ((2 : ℤ) ^ k * (shortcutStep^[k] (x + 27 * r) : ℤ)) =
        3 ^ shortcutOddCount k (x + 27 * r) * ((x : ℤ) + 27 * r) +
          (offset k (x + 27 * r) : ℤ) := by exact_mod_cast hB
    have hc' : (offset (k + 2) (x + 36 * r) : ℤ) =
        3 ^ shortcutOddCount k (x + 27 * r) * (x : ℤ) + 4 * (offset k (x + 27 * r) : ℤ) := by
      exact_mod_cast hc
    have h0 : (2 : ℤ) ^ (k + 2) * ((shortcutStep^[k + 2] (x + 36 * r) : ℤ) -
        (shortcutStep^[k] (x + 27 * r) : ℤ)) = 0 := by
      linear_combination hA' - 4 * hB' + hc'
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact_mod_cast sub_eq_zero.1 h

/-- The rational form `α_k = β_k` with `a_A = a_B + 1`. -/
theorem hit_iff_alpha (x k r : ℕ) :
    Hit x k r ↔ shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) + 1 ∧
      ((3 ^ shortcutOddCount (k + 2) (x + 36 * r) * x + offset (k + 2) (x + 36 * r) : ℕ) : ℚ) /
          2 ^ (k + 2) =
        ((3 ^ shortcutOddCount k (x + 27 * r) * x + offset k (x + 27 * r) : ℕ) : ℚ) / 2 ^ k := by
  rw [hit_iff]
  apply and_congr_right
  intro hs
  rw [hs, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    rw [h]
    push_cast
    ring
  · intro h
    push_cast at h
    have h0 : ((3 : ℚ) ^ (shortcutOddCount k (x + 27 * r) + 1) * x +
        offset (k + 2) (x + 36 * r) -
        4 * (3 ^ shortcutOddCount k (x + 27 * r) * x + offset k (x + 27 * r))) * 2 ^ k = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h0 with h1 | h1
    · have : (offset (k + 2) (x + 36 * r) : ℚ) =
          3 ^ shortcutOddCount k (x + 27 * r) * x + 4 * offset k (x + 27 * r) := by
        linear_combination h1
      exact_mod_cast this
    · exact absurd h1 (pow_ne_zero _ (by norm_num))

/-! ## Absorption and the covered residues -/

/-- A hit is absorbing: it persists one level deeper on every subclass. -/
theorem Hit.succ {x k r : ℕ} (h : Hit x k r) {r' : ℕ} (hr : r' ≡ r [MOD 2 ^ k]) :
    Hit x (k + 1) r' := by
  intro u hu
  rw [pow_succ] at hu
  have hu' : u ≡ r [MOD 2 ^ k] := (Nat.ModEq.of_mul_right 2 hu).trans hr
  calc shortcutStep^[k + 1 + 2] (x + 36 * u)
        = shortcutStep (shortcutStep^[k + 2] (x + 36 * u)) :=
          iterate_succ_apply' shortcutStep (k + 2) _
    _ = shortcutStep (shortcutStep^[k] (x + 27 * u)) := by rw [h u hu']
    _ = shortcutStep^[k + 1] (x + 27 * u) := (iterate_succ_apply' shortcutStep k _).symm

theorem Hit.mono {x k r : ℕ} (h : Hit x k r) {K : ℕ} (hK : k ≤ K) : Hit x K r := by
  induction K, hK using Nat.le_induction with
  | base => exact h
  | succ K _ ih => exact ih.succ Nat.ModEq.rfl

theorem hit_mod (x k r : ℕ) : Hit x k (r % 2 ^ k) ↔ Hit x k r := by
  have e : r % 2 ^ k ≡ r [MOD 2 ^ k] := Nat.mod_modEq r (2 ^ k)
  exact ⟨fun h u hu => h u (hu.trans e.symm), fun h u hu => h u (hu.trans e)⟩

/-- Residues below `2 ^ k` covered at depth `k`; `D_k = (hits x k).card / 2 ^ k`. -/
def hits (x k : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ k)).filter fun r =>
    shortcutStep^[k + 2] (x + 36 * r) = shortcutStep^[k] (x + 27 * r) ∧
      shortcutOddCount (k + 2) (x + 36 * r) = shortcutOddCount k (x + 27 * r) + 1

theorem mem_hits {x k r : ℕ} : r ∈ hits x k ↔ r < 2 ^ k ∧ Hit x k r := by
  rw [hits, Finset.mem_filter, Finset.mem_range, hit_iff_value]

/-- `D_k` is nondecreasing: the covered residues at least double from depth `k` to `k + 1`. -/
theorem card_hits_le (x k : ℕ) : 2 * (hits x k).card ≤ (hits x (k + 1)).card := by
  have hinj : Injective fun r : ℕ => r + 2 ^ k := add_left_injective (2 ^ k)
  have hsub : hits x k ∪ (hits x k).image (fun r => r + 2 ^ k) ⊆ hits x (k + 1) := by
    intro r hr
    rw [Finset.mem_union, Finset.mem_image] at hr
    rw [mem_hits, pow_succ]
    rcases hr with h | ⟨s, hs, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_hits.1 h
      exact ⟨by omega, h2.succ Nat.ModEq.rfl⟩
    · obtain ⟨h1, h2⟩ := mem_hits.1 hs
      exact ⟨by omega, h2.succ (Nat.add_mod_right s (2 ^ k))⟩
  have hdisj : Disjoint (hits x k) ((hits x k).image fun r => r + 2 ^ k) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at hb
    obtain ⟨s, -, rfl⟩ := hb
    exact absurd (mem_hits.1 ha).1 (by omega)
  calc 2 * (hits x k).card = (hits x k ∪ (hits x k).image fun r => r + 2 ^ k).card := by
        rw [Finset.card_union_eq_card_add_card.2 hdisj, Finset.card_image_of_injective _ hinj]
        ring
    _ ≤ (hits x (k + 1)).card := Finset.card_le_card hsub

/-! ## The first-hit bound -/

/-- On a hit, `γ_A = x / 3 + 4 / 3 * γ_B` with `γ = c / 3 ^ a`; in particular `γ_A ≥ x / 3`. -/
theorem gamma_eq {x k r : ℕ} (h : Hit x k r) :
    (offset (k + 2) (x + 36 * r) : ℚ) / 3 ^ shortcutOddCount (k + 2) (x + 36 * r) =
      x / 3 + 4 / 3 * ((offset k (x + 27 * r) : ℚ) / 3 ^ shortcutOddCount k (x + 27 * r)) := by
  obtain ⟨hs, hc⟩ := (hit_iff x k r).1 h
  rw [hs, hc]
  push_cast
  rw [pow_succ]
  field_simp

theorem hit_bound {x k r : ℕ} (h : Hit x k r) :
    x * 2 ^ shortcutOddCount (k + 2) (x + 36 * r) < 3 * 2 ^ (k + 2) := by
  obtain ⟨hs, hc⟩ := (hit_iff x k r).1 h
  have hb := offset_bound (k + 2) (x + 36 * r)
  rw [hs, hc, pow_succ 3 (shortcutOddCount k (x + 27 * r))] at hb
  rw [hs]
  have hY : 0 < 3 ^ shortcutOddCount k (x + 27 * r) := by positivity
  have hP : 0 < 2 ^ (shortcutOddCount k (x + 27 * r) + 1) := by positivity
  have h4 : 0 < 2 ^ (k + 2) := by positivity
  refine Nat.lt_of_mul_lt_mul_left (a := 3 ^ shortcutOddCount k (x + 27 * r)) ?_
  nlinarith [hb, Nat.mul_pos hP h4,
    Nat.zero_le (2 ^ (shortcutOddCount k (x + 27 * r) + 1) * offset k (x + 27 * r))]

/-- The corrected first-hit depth bound of n-9c14caf184: `3 * 2 ^ (k + 1) > x`. -/
theorem hit_depth {x k r : ℕ} (h : Hit x k r) : x < 3 * 2 ^ (k + 1) := by
  have hb := hit_bound h
  rw [((hit_iff x k r).1 h).1, pow_succ 2 (shortcutOddCount k (x + 27 * r))] at hb
  have h1 : 1 ≤ 2 ^ shortcutOddCount k (x + 27 * r) := Nat.one_le_two_pow
  have h2 : x * 2 ≤ x * (2 ^ shortcutOddCount k (x + 27 * r) * 2) :=
    Nat.mul_le_mul_left x (by omega)
  rw [show 3 * 2 ^ (k + 2) = 2 * (3 * 2 ^ (k + 1)) by ring] at hb
  omega

/-! ## The survivor cylinder -/

/-- If `x` is not a power of two, the class `x + 27 * u ≡ 0 (mod 2 ^ f)` never hits at a depth
`k ≤ f`: there `a_B = c_B = 0`, so a hit would force `a_A = 1` and `x = c_A`, a power of two. -/
theorem survivor {x f k u : ℕ} (hx : ∀ s, x ≠ 2 ^ s) (hB : 2 ^ f ∣ x + 27 * u) (hk : k ≤ f) :
    ¬Hit x k u := by
  intro h
  obtain ⟨h1, h2⟩ := (hit_iff x k u).1 h
  obtain ⟨h3, h4⟩ := oddCount_offset_of_dvd (dvd_trans (pow_dvd_pow 2 hk) hB)
  rw [h3] at h1 h2
  rw [h4] at h2
  obtain ⟨s, hs⟩ := offset_pow_of_one h1
  exact hx s (by rw [← hs, h2]; ring)

theorem exists_survivor (x f : ℕ) : ∃ r < 2 ^ f, 2 ^ f ∣ x + 27 * r := by
  have : NeZero (2 ^ f) := ⟨by positivity⟩
  have hc : Nat.Coprime 27 (2 ^ f) := Nat.Coprime.pow_right f (by norm_num)
  refine ⟨((-(x : ZMod (2 ^ f))) * ((27 : ℕ) : ZMod (2 ^ f))⁻¹).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h27 := ZMod.coe_mul_inv_eq_one 27 hc
  linear_combination (-(x : ZMod (2 ^ f))) * h27

/-- `D_f ≤ 1 - 2 ^ (-f)`: no depth `f` covers every residue when `x` is not a power of two. -/
theorem card_hits_lt {x : ℕ} (hx : ∀ s, x ≠ 2 ^ s) (f : ℕ) : (hits x f).card < 2 ^ f := by
  obtain ⟨r, hr, hdvd⟩ := exists_survivor x f
  have hnot : r ∉ hits x f := fun h => survivor hx hdvd le_rfl (mem_hits.1 h).2
  have hsub : hits x f ⊆ (Finset.range (2 ^ f)).erase r := by
    intro s hs
    rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun e => hnot (e ▸ hs), (mem_hits.1 hs).1⟩
  calc (hits x f).card ≤ ((Finset.range (2 ^ f)).erase r).card := Finset.card_le_card hsub
    _ = 2 ^ f - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_range.2 hr), Finset.card_range]
    _ < 2 ^ f := Nat.sub_lt (by positivity) Nat.one_pos

end CollatzConjecture.FourToThreeHit

#print axioms CollatzConjecture.FourToThreeHit.affine
#print axioms CollatzConjecture.FourToThreeHit.offset_bound
#print axioms CollatzConjecture.FourToThreeHit.gamma_lt
#print axioms CollatzConjecture.FourToThreeHit.hit_iff_value
#print axioms CollatzConjecture.FourToThreeHit.hit_iff
#print axioms CollatzConjecture.FourToThreeHit.hit_iff_alpha
#print axioms CollatzConjecture.FourToThreeHit.Hit.succ
#print axioms CollatzConjecture.FourToThreeHit.Hit.mono
#print axioms CollatzConjecture.FourToThreeHit.card_hits_le
#print axioms CollatzConjecture.FourToThreeHit.gamma_eq
#print axioms CollatzConjecture.FourToThreeHit.hit_bound
#print axioms CollatzConjecture.FourToThreeHit.hit_depth
#print axioms CollatzConjecture.FourToThreeHit.survivor
#print axioms CollatzConjecture.FourToThreeHit.exists_survivor
#print axioms CollatzConjecture.FourToThreeHit.card_hits_lt
