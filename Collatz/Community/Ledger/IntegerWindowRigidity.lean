import Mathlib

/-!
# Integer window rigidity for affine `3x + G` systems

This file packages, as reusable statements, the ways in which **integrality** of the
states of a cycle is used in the two-level cycle notes (for example "the last `n` letters
determine the endpoint modulo `3 ^ n`, hence exactly", "equal difference records give the
same exact gap", and "pull back modulo three").  Everything is stated for an arbitrary
integer *system*
`2 ^ b i * V (i + 1) = 3 * V i + G i`
with arbitrary clocks `b : ℕ → ℕ` and arbitrary integer letters `G : ℕ → ℤ`, so that it
applies verbatim to single histories `(Y, F)`, to gaps between two histories, and to the
odd Collatz map itself (`G = 1`).

Main results.
* `window_formula`: closed form of `n` steps,
  `2 ^ clock b i n * V (i + n) = 3 ^ n * V i + force b G i n`, and `force_eq_sum`.
* `window_zmod`: the residue of `V (i + n)` modulo `3 ^ n` is a function of the window
  (`force`, `clock`) alone.
* `window_congr`: two systems with the same clocks and letters on a window of length `n`
  have endpoints congruent modulo `3 ^ n`; `window_eq`: if moreover the endpoints differ by
  less than `3 ^ n` they are equal ("words determine endpoints").
* `card_residues_le`: the number of residues `V (i + n) mod 3 ^ n` over any index set is at
  most the number of distinct windows (the sparse-residue count).
* `pullback_step`, `pullback_run`: equal values after a run of equal clocks, with letter
  differences of absolute value `< 3`, force equal letters and equal values all along the
  run ("pull back modulo three").
* `sub_system`, `shift_gap_system`: differences of two histories, and the gap between a
  history and its shift by `t` with carry `c`, are again systems.
* `odd_map_window_eq`: the special case of the odd Collatz map on `ℕ`.
* `level_system`: the multi-level shape `e i + h (i + 1) = b i + h i` of the cycle routes
  (e.g. `BandCountCycle.no_cycle_of_bandCount`) turns `2 ^ e i * x (i + 1) = 3 * x i + 1`
  into the system `Y i = 2 ^ (L - h i) * x i`, `G i = 2 ^ (L - h i)` on the clock `b`.

No positivity, periodicity or bound on the letters is assumed unless stated.
-/

open Finset

namespace IntegerWindowRigidity

/-- The clock sum `b i + b (i + 1) + … + b (i + k - 1)`. -/
def clock (b : ℕ → ℕ) (i k : ℕ) : ℕ := ∑ j ∈ range k, b (i + j)

/-- The forcing of a window, defined recursively:
`force 0 = 0`, `force (k + 1) = 3 * force k + 2 ^ clock b i k * G (i + k)`. -/
def force (b : ℕ → ℕ) (G : ℕ → ℤ) (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => 3 * force b G i k + 2 ^ clock b i k * G (i + k)

theorem clock_zero (b : ℕ → ℕ) (i : ℕ) : clock b i 0 = 0 := by
  simp [clock]

theorem clock_succ (b : ℕ → ℕ) (i k : ℕ) : clock b i (k + 1) = clock b i k + b (i + k) := by
  simp [clock, sum_range_succ]

theorem force_zero (b : ℕ → ℕ) (G : ℕ → ℤ) (i : ℕ) : force b G i 0 = 0 := rfl

theorem force_succ (b : ℕ → ℕ) (G : ℕ → ℤ) (i k : ℕ) :
    force b G i (k + 1) = 3 * force b G i k + 2 ^ clock b i k * G (i + k) := rfl

/-- The forcing as an explicit sum. -/
theorem force_eq_sum (b : ℕ → ℕ) (G : ℕ → ℤ) (i k : ℕ) :
    force b G i k = ∑ j ∈ range k, 3 ^ (k - 1 - j) * 2 ^ clock b i j * G (i + j) := by
  induction k with
  | zero => simp [force]
  | succ k ih =>
    rw [force_succ, ih, sum_range_succ, mul_sum]
    congr 1
    · refine sum_congr rfl (fun j hj => ?_)
      have hj' : j < k := mem_range.mp hj
      have : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [this, pow_succ]
      ring
    · simp

/-- Clocks and forcings only see the window. -/
theorem clock_congr {b b' : ℕ → ℕ} {i i' k : ℕ} (hb : ∀ j < k, b (i + j) = b' (i' + j)) :
    clock b i k = clock b' i' k :=
  sum_congr rfl (fun j hj => hb j (mem_range.mp hj))

theorem force_congr {b b' : ℕ → ℕ} {G G' : ℕ → ℤ} {i i' k : ℕ}
    (hb : ∀ j < k, b (i + j) = b' (i' + j)) (hG : ∀ j < k, G (i + j) = G' (i' + j)) :
    force b G i k = force b' G' i' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [force_succ, force_succ,
      ih (fun j hj => hb j (by omega)) (fun j hj => hG j (by omega)),
      clock_congr (fun j hj => hb j (by omega)), hG k (by omega)]

/-- **Closed form of a window.** If `2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j)`
for `j < k`, then `2 ^ clock b i k * V (i + k) = 3 ^ k * V i + force b G i k`. -/
theorem window_formula {b : ℕ → ℕ} {G V : ℕ → ℤ} {i k : ℕ}
    (hrec : ∀ j < k, 2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j)) :
    2 ^ clock b i k * V (i + k) = 3 ^ k * V i + force b G i k := by
  induction k with
  | zero => simp [clock, force]
  | succ k ih =>
    have h1 := ih (fun j hj => hrec j (by omega))
    have h2 := hrec k (by omega)
    rw [clock_succ, force_succ, pow_add, ← add_assoc i k 1, mul_assoc, h2]
    linear_combination 3 * h1

theorem isCoprime_three_two_pow (n B : ℕ) : IsCoprime ((3 : ℤ) ^ n) (2 ^ B) := by
  have h : IsCoprime (3 : ℤ) 2 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  exact h.pow

/-- **Residue of the endpoint.** Modulo `3 ^ n`, `2 ^ clock * V (i + n)` is the forcing of
the window; so the residue of `V (i + n)` is a function of the window. -/
theorem window_zmod {b : ℕ → ℕ} {G V : ℕ → ℤ} {i n : ℕ}
    (hrec : ∀ j < n, 2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j)) :
    ((2 : ZMod (3 ^ n)) ^ clock b i n) * (V (i + n) : ZMod (3 ^ n)) =
      (force b G i n : ZMod (3 ^ n)) := by
  have h := congrArg (fun z : ℤ => (z : ZMod (3 ^ n))) (window_formula hrec)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] at h
  have h3 : ((3 : ZMod (3 ^ n)) ^ n) = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ n)
  rw [h3, zero_mul, zero_add] at h
  exact h

/-- **Equal windows give congruent endpoints.** Two systems with the same clocks and the
same letters on windows of length `n` starting at `i` and `i'` have
`3 ^ n ∣ V (i + n) - V' (i' + n)`. -/
theorem window_congr {b b' : ℕ → ℕ} {G G' V V' : ℕ → ℤ} {i i' n : ℕ}
    (hrec : ∀ j < n, 2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j))
    (hrec' : ∀ j < n, 2 ^ b' (i' + j) * V' (i' + j + 1) = 3 * V' (i' + j) + G' (i' + j))
    (hb : ∀ j < n, b (i + j) = b' (i' + j)) (hG : ∀ j < n, G (i + j) = G' (i' + j)) :
    (3 : ℤ) ^ n ∣ V (i + n) - V' (i' + n) := by
  have h1 := window_formula hrec
  have h2 := window_formula hrec'
  rw [← clock_congr hb, ← force_congr hb hG] at h2
  have hd : (3 : ℤ) ^ n ∣ (V (i + n) - V' (i' + n)) * 2 ^ clock b i n :=
    ⟨V i - V' i', by linear_combination h1 - h2⟩
  exact (isCoprime_three_two_pow n (clock b i n)).dvd_of_dvd_mul_right hd

/-- **Words determine endpoints.** Under `window_congr`, endpoints that differ by less than
`3 ^ n` are equal. -/
theorem window_eq {b b' : ℕ → ℕ} {G G' V V' : ℕ → ℤ} {i i' n : ℕ}
    (hrec : ∀ j < n, 2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j))
    (hrec' : ∀ j < n, 2 ^ b' (i' + j) * V' (i' + j + 1) = 3 * V' (i' + j) + G' (i' + j))
    (hb : ∀ j < n, b (i + j) = b' (i' + j)) (hG : ∀ j < n, G (i + j) = G' (i' + j))
    (hsize : |V (i + n) - V' (i' + n)| < 3 ^ n) :
    V (i + n) = V' (i' + n) := by
  have h := Int.eq_zero_of_abs_lt_dvd (window_congr hrec hrec' hb hG) hsize
  linarith

/-- The same with both endpoints in `[0, 3 ^ n)`. -/
theorem window_eq_of_lt {b b' : ℕ → ℕ} {G G' V V' : ℕ → ℤ} {i i' n : ℕ}
    (hrec : ∀ j < n, 2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j))
    (hrec' : ∀ j < n, 2 ^ b' (i' + j) * V' (i' + j + 1) = 3 * V' (i' + j) + G' (i' + j))
    (hb : ∀ j < n, b (i + j) = b' (i' + j)) (hG : ∀ j < n, G (i + j) = G' (i' + j))
    (h0 : 0 ≤ V (i + n)) (h1 : V (i + n) < 3 ^ n)
    (h0' : 0 ≤ V' (i' + n)) (h1' : V' (i' + n) < 3 ^ n) :
    V (i + n) = V' (i' + n) :=
  window_eq hrec hrec' hb hG (by rw [abs_lt]; constructor <;> linarith)

/-- **Sparse residues.** For one system and any finite index set `I`, the number of residues
of `V (i + n)` modulo `3 ^ n`, `i ∈ I`, is at most the number of distinct windows
`j ↦ (b (i + j), G (i + j))`, `j < n`. -/
theorem card_residues_le {b : ℕ → ℕ} {G V : ℕ → ℤ} {n : ℕ}
    (hrec : ∀ i, 2 ^ b i * V (i + 1) = 3 * V i + G i) (I : Finset ℕ) :
    (I.image (fun i => (V (i + n) : ZMod (3 ^ n)))).card ≤
      (I.image (fun i => fun j : Fin n => (b (i + j), G (i + j)))).card := by
  classical
  set w : ℕ → (Fin n → ℕ × ℤ) := fun i => fun j : Fin n => (b (i + j), G (i + j)) with hw
  set r : ℕ → ZMod (3 ^ n) := fun i => (V (i + n) : ZMod (3 ^ n)) with hr
  let φ : (Fin n → ℕ × ℤ) → ZMod (3 ^ n) := fun u =>
    if h : ∃ i ∈ I, w i = u then r h.choose else 0
  have key : ∀ i ∈ I, r i = φ (w i) := by
    intro i hi
    have hex : ∃ k ∈ I, w k = w i := ⟨i, hi, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    obtain ⟨-, hk⟩ := hex.choose_spec
    set k := hex.choose
    have hb : ∀ j < n, b (i + j) = b (k + j) := fun j hj => by
      have := congrFun hk ⟨j, hj⟩
      simp only [hw, Prod.mk.injEq] at this
      exact this.1.symm
    have hG : ∀ j < n, G (i + j) = G (k + j) := fun j hj => by
      have := congrFun hk ⟨j, hj⟩
      simp only [hw, Prod.mk.injEq] at this
      exact this.2.symm
    have hd := window_congr (fun j _ => hrec (i + j)) (fun j _ => hrec (k + j)) hb hG
    simp only [hr]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (by
      have : (((3 ^ n : ℕ) : ℤ)) = (3 : ℤ) ^ n := by push_cast; ring
      rw [this, ← neg_sub, dvd_neg]; exact hd)
  calc (I.image r).card = ((I.image w).image φ).card := by
        congr 1
        ext x
        simp only [mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨w i, ⟨i, hi, rfl⟩, (key i hi).symm⟩
        · rintro ⟨u, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, key i hi⟩
    _ ≤ (I.image w).card := card_image_le

/-- **Pull back modulo three, one step.** If `2 ^ a * x' = 3 * x + g`,
`2 ^ a * y' = 3 * y + h`, `x' = y'` and `|g - h| < 3`, then `g = h` and `x = y`. -/
theorem pullback_step {a : ℕ} {x x' y y' g h : ℤ}
    (hx : 2 ^ a * x' = 3 * x + g) (hy : 2 ^ a * y' = 3 * y + h) (heq : x' = y')
    (hgh : |g - h| < 3) : g = h ∧ x = y := by
  have h3 : (3 : ℤ) ∣ g - h := ⟨y - x, by subst heq; linear_combination hy - hx⟩
  have hz := Int.eq_zero_of_abs_lt_dvd h3 hgh
  have hg : g = h := by linarith
  refine ⟨hg, ?_⟩
  subst heq hg
  have : 3 * x = 3 * y := by linarith
  linarith

/-- **Pull back modulo three along a run.** Two systems with the same clocks on a run of
length `k`, letter differences of absolute value `< 3`, and equal values at the end of the
run have equal values all along the run and equal letters on it. -/
theorem pullback_run {b b' : ℕ → ℕ} {G G' V V' : ℕ → ℤ} {i i' : ℕ} (k : ℕ)
    (hrec : ∀ j < k, 2 ^ b (i + j) * V (i + j + 1) = 3 * V (i + j) + G (i + j))
    (hrec' : ∀ j < k, 2 ^ b' (i' + j) * V' (i' + j + 1) = 3 * V' (i' + j) + G' (i' + j))
    (hb : ∀ j < k, b (i + j) = b' (i' + j)) (hG : ∀ j < k, |G (i + j) - G' (i' + j)| < 3)
    (hend : V (i + k) = V' (i' + k)) :
    (∀ j ≤ k, V (i + j) = V' (i' + j)) ∧ ∀ j < k, G (i + j) = G' (i' + j) := by
  induction k with
  | zero =>
    exact ⟨fun j hj => by
      have : j = 0 := by omega
      subst this; simpa using hend, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ k ih =>
    have hx := hrec k (by omega)
    have hy := hrec' k (by omega)
    rw [hb k (by omega)] at hx
    have hend' : V (i + k + 1) = V' (i' + k + 1) := by simpa [add_assoc] using hend
    obtain ⟨hgk, hvk⟩ := pullback_step hx hy hend' (hG k (by omega))
    obtain ⟨hv, hg⟩ := ih (fun j hj => hrec j (by omega)) (fun j hj => hrec' j (by omega))
      (fun j hj => hb j (by omega)) (fun j hj => hG j (by omega)) hvk
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rcases Nat.lt_or_ge j (k + 1) with h | h
      · exact hv j (by omega)
      · have : j = k + 1 := by omega
        subst this; exact hend
    · rcases Nat.lt_or_ge j k with h | h
      · exact hg j h
      · have : j = k := by omega
        subst this; exact hgk

/-- **Differences of systems.** Two systems on the same clock (at offsets `i` and `i'`)
differ by a system whose letters are the letter differences. -/
theorem sub_system {b : ℕ → ℕ} {G G' V V' : ℕ → ℤ} {t : ℕ}
    (hrec : ∀ i, 2 ^ b i * V (i + 1) = 3 * V i + G i)
    (hrec' : ∀ i, 2 ^ b i * V' (i + t + 1) = 3 * V' (i + t) + G' (i + t)) (i : ℕ) :
    2 ^ b i * (V' (i + 1 + t) - V (i + 1)) =
      3 * (V' (i + t) - V i) + (G' (i + t) - G i) := by
  have h1 := hrec i
  have h2 := hrec' i
  rw [show i + 1 + t = i + t + 1 by ring]
  linear_combination h2 - h1

/-- **Gaps between a history and its shift.** If `c (i + 1) + b i = c i + b (i + t)` (the
carry of a fixed rank separation), then `W i = 2 ^ c i * V (i + t) - V i` satisfies
`2 ^ b i * W (i + 1) = 3 * W i + (2 ^ c i * G (i + t) - G i)`. -/
theorem shift_gap_system {b c : ℕ → ℕ} {G V : ℕ → ℤ} {t : ℕ}
    (hrec : ∀ i, 2 ^ b i * V (i + 1) = 3 * V i + G i)
    (hc : ∀ i, c (i + 1) + b i = c i + b (i + t)) (i : ℕ) :
    2 ^ b i * (2 ^ c (i + 1) * V (i + 1 + t) - V (i + 1)) =
      3 * (2 ^ c i * V (i + t) - V i) + (2 ^ c i * G (i + t) - G i) := by
  have h1 := hrec i
  have h2 := hrec (i + t)
  have hp : (2 : ℤ) ^ b i * 2 ^ c (i + 1) = 2 ^ c i * 2 ^ b (i + t) := by
    rw [← pow_add, ← pow_add, add_comm (b i), hc i]
  rw [show i + 1 + t = i + t + 1 by ring]
  linear_combination (2 ^ c i) * h2 - h1 + V (i + t + 1) * hp

/-- **Multi-level cycles as systems.** With levels `h i ≤ L` and the level equation
`e i + h (i + 1) = b i + h i`, the odd-map steps `2 ^ e i * x (i + 1) = 3 * x i + 1` become
the system `Y i = 2 ^ (L - h i) * x i`, letters `2 ^ (L - h i)`, on the clock `b`. -/
theorem level_system {x : ℕ → ℕ} {e h b : ℕ → ℕ} {L : ℕ} (hhL : ∀ i, h i ≤ L)
    (he : ∀ i, e i + h (i + 1) = b i + h i)
    (hstep : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (i : ℕ) :
    (2 : ℤ) ^ b i * (2 ^ (L - h (i + 1)) * x (i + 1)) =
      3 * (2 ^ (L - h i) * x i) + 2 ^ (L - h i) := by
  have hs : ((2 : ℤ) ^ e i * x (i + 1)) = 3 * x i + 1 := by exact_mod_cast hstep i
  have hexp : b i + (L - h (i + 1)) = e i + (L - h i) := by
    have := he i; have := hhL i; have := hhL (i + 1); omega
  have hp : (2 : ℤ) ^ b i * 2 ^ (L - h (i + 1)) = 2 ^ e i * 2 ^ (L - h i) := by
    rw [← pow_add, ← pow_add, hexp]
  linear_combination (x (i + 1) : ℤ) * hp + 2 ^ (L - h i) * hs

/-- Words determine endpoints **inside one system**: two indices with the same window of
length `n` before them and values differing by less than `3 ^ n` have equal values. -/
theorem self_window_eq {b : ℕ → ℕ} {G V : ℕ → ℤ} {i i' n : ℕ}
    (hrec : ∀ i, 2 ^ b i * V (i + 1) = 3 * V i + G i)
    (hb : ∀ j < n, b (i + j) = b (i' + j)) (hG : ∀ j < n, G (i + j) = G (i' + j))
    (hsize : |V (i + n) - V (i' + n)| < 3 ^ n) : V (i + n) = V (i' + n) :=
  window_eq (fun j _ => hrec (i + j)) (fun j _ => hrec (i' + j)) hb hG hsize

/-- **The odd Collatz map.** For `2 ^ e i * x (i + 1) = 3 * x i + 1` on `ℕ`: two states
preceded by the same `n` valuations and both below `3 ^ n` are equal. -/
theorem odd_map_window_eq {x e : ℕ → ℕ} (hstep : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1)
    {i i' n : ℕ} (he : ∀ j < n, e (i + j) = e (i' + j))
    (hlt : x (i + n) < 3 ^ n) (hlt' : x (i' + n) < 3 ^ n) : x (i + n) = x (i' + n) := by
  have hrec : ∀ k, (2 : ℤ) ^ e k * (x (k + 1) : ℤ) = 3 * (x k : ℤ) + 1 :=
    fun k => by exact_mod_cast hstep k
  have h := window_eq_of_lt (G := fun _ => (1 : ℤ)) (G' := fun _ => (1 : ℤ))
    (V := fun k => (x k : ℤ)) (V' := fun k => (x k : ℤ))
    (fun j _ => hrec (i + j)) (fun j _ => hrec (i' + j)) he (fun _ _ => rfl)
    (by positivity) (by exact_mod_cast hlt) (by positivity) (by exact_mod_cast hlt')
  exact_mod_cast h

end IntegerWindowRigidity
