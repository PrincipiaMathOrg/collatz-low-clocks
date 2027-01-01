import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Community.Ledger.ThreeLowPairRank

/-!
# Simultaneous ternary reverse paths for finite affine gate books

Purely ternary counterpart of `Row314AllProgressions` using reverse `shortcutStep` paths only.
For any affine line `f(t) = a + s * t` with `0 < a`, `¬ 3 ∣ a`, and `0 < s`, and any cost ratio
`C`, there exist `m, r` with `3 ∣ r` such that for every `z` and `b = f(r + 3^m * z)` there is a
positive ancestor `x` reaching `b` under `shortcutStep` with `C * x < b`.

Iterating over any finite list of lines whose constants are nonzero mod 3 and positive slopes,
preserving `3 ∣ r` at each stage keeps every remaining constant coprime to 3, yielding one
simultaneous ternary progression `r + 3^m * z` that pays every line in the list and its
`9 * b - 1` partner within `C * max x y < b`.
-/

namespace CollatzConjecture.Row314TernaryReverseBook

open Function ThreeHeightSixGateCertificates ThreeLowPairRank

/-- Repeatedly dividing by two via `shortcutStep`. -/
theorem halve_run (t m : ℕ) : shortcutStep^[t] (2 ^ t * m) = m := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_assoc, iterate_succ_apply]
    have he : Even (2 * (2 ^ t * m)) := by simp
    have hstep : shortcutStep (2 * (2 ^ t * m)) = 2 ^ t * m := by
      simp [shortcutStep, he]
    rw [hstep]
    exact ih m

/-- Repeatedly taking `2 * n - 1 ↦ 3 * n - 1` odd steps via `shortcutStep`. -/
theorem odd_run (k m : ℕ) (hm : 0 < m) :
    shortcutStep^[k] (2 ^ k * m - 1) = 3 ^ k * m - 1 := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ']
    have h2pos : 1 ≤ 2 ^ k * m := by
      have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      nlinarith
    have hodd : ¬ Even (2 * (2 ^ k * m) - 1) := by
      rw [Nat.even_iff]
      omega
    have hstep : shortcutStep (2 * (2 ^ k * m) - 1) = 3 * (2 ^ k * m) - 1 := by
      simp only [shortcutStep, ite_eq_right hodd]
      omega
    rw [mul_assoc, hstep]
    rw [show 3 * (2 ^ k * m) = 2 ^ k * (3 * m) by ring]
    rw [ih (3 * m) (by omega)]
    rw [show 3 ^ k * (3 * m) = 3 ^ (k + 1) * m by rw [pow_succ']; ring]

/-- For every `j`, some power of 2 equals `1 + q * 3^(j+1)` with `¬ 3 ∣ q`. -/
private theorem two_pow_lift (j : ℕ) :
    ∃ e q : ℕ, 2 ^ e = 1 + q * 3 ^ (j + 1) ∧ ¬ 3 ∣ q := by
  induction j with
  | zero =>
    exact ⟨2, 1, by decide, by decide⟩
  | succ j ih =>
    obtain ⟨e, q, he, hq⟩ := ih
    let q' := q + 3 ^ (j + 1) * q ^ 2 + 3 ^ (2 * j + 1) * q ^ 3
    refine ⟨3 * e, q', ?_, ?_⟩
    · rw [mul_comm 3 e, pow_mul, he]
      dsimp [q']
      rw [show (3 : ℕ) ^ (j + 1 + 1) = 3 * 3 ^ (j + 1) by rw [pow_succ']]
      have hp3 : 3 ^ (2 * j + 1) * q ^ 3 * (3 * 3 ^ (j + 1)) = (q * 3 ^ (j + 1)) ^ 3 := by
        calc 3 ^ (2 * j + 1) * q ^ 3 * (3 * 3 ^ (j + 1))
            = q ^ 3 * (3 ^ (2 * j + 1) * 3 * 3 ^ (j + 1)) := by ring
          _ = q ^ 3 * 3 ^ ((2 * j + 1) + 1 + (j + 1)) := by rw [← pow_succ, ← pow_add]
          _ = q ^ 3 * 3 ^ ((j + 1) * 3) := by congr 2; omega
          _ = q ^ 3 * (3 ^ (j + 1)) ^ 3 := by rw [pow_mul]
          _ = (q * 3 ^ (j + 1)) ^ 3 := by ring
      calc (1 + q * 3 ^ (j + 1)) ^ 3
          = 1 + (q + 3 ^ (j + 1) * q ^ 2) * (3 * 3 ^ (j + 1)) + (q * 3 ^ (j + 1)) ^ 3 := by ring
        _ = 1 + (q + 3 ^ (j + 1) * q ^ 2) * (3 * 3 ^ (j + 1)) +
              3 ^ (2 * j + 1) * q ^ 3 * (3 * 3 ^ (j + 1)) := by rw [hp3]
        _ = 1 + (q + 3 ^ (j + 1) * q ^ 2 + 3 ^ (2 * j + 1) * q ^ 3) * (3 * 3 ^ (j + 1)) := by ring
    · intro hd
      have h1 : 3 ∣ 3 ^ (j + 1) * q ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h2 : 3 ∣ 3 ^ (2 * j + 1) * q ^ 3 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have hq' : 3 ∣ q + (3 ^ (j + 1) * q ^ 2 + 3 ^ (2 * j + 1) * q ^ 3) := by
        simpa [q', add_assoc] using hd
      exact hq ((Nat.dvd_add_left (dvd_add h1 h2)).mp hq')

/-- Any `a` not divisible by 3 can be shifted by `2^t` so `3^k ∣ 2^t * a + 1`. -/
theorem pow_two_surj_mod_three_pow (k a : ℕ) (ha : ¬ 3 ∣ a) :
    ∃ t : ℕ, 3 ^ k ∣ 2 ^ t * a + 1 := by
  induction k with
  | zero =>
    exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    rcases k with _ | k
    · by_cases hmod : a % 3 = 1
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    · obtain ⟨e, q, he, hq⟩ := two_pow_lift k
      obtain ⟨r, hr⟩ := ht
      let A := 2 ^ t * a
      have hA_ndvd : ¬ 3 ∣ A := by
        intro h
        rcases Nat.Prime.dvd_mul (by decide : Nat.Prime 3) |>.mp h with hp | ha'
        · exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide) hp) (by decide)
        · exact ha ha'
      have hpow_step : ∀ n : ℕ, 2 ^ (n + e) * a = 2 ^ n * a + q * 3 ^ (k + 1) * (2 ^ n * a) := by
        intro n
        rw [add_comm n e, pow_add, mul_assoc (2 ^ e), he]
        ring
      have hr0 : A + 1 = r * 3 ^ (k + 1) := by simpa [A, mul_comm r] using hr
      have hr1 : 2 ^ (t + e) * a + 1 = (r + q * A) * 3 ^ (k + 1) := by
        rw [hpow_step t]
        dsimp [A] at hr0 ⊢
        linarith
      have hr2 : 2 ^ (t + e + e) * a + 1 = (r + q * A + q * (2 ^ (t + e) * a)) * 3 ^ (k + 1) := by
        rw [hpow_step (t + e)]
        linarith [hr1]
      have hAe_mod : (2 ^ (t + e) * a) % 3 = A % 3 := by
        rw [hpow_step t]
        have hmul : q * 3 ^ (k + 1) * (2 ^ t * a) = 3 * (q * 3 ^ k * (2 ^ t * a)) := by
          rw [pow_succ']
          ring
        rw [hmul, Nat.add_mul_mod_self_left]
      have hqA_ndvd : (q * A) % 3 ≠ 0 := by
        intro hz
        have h3 : 3 ∣ q * A := Nat.dvd_of_mod_eq_zero hz
        rcases (by decide : Nat.Prime 3).dvd_mul.mp h3 with h1 | h2
        · exact hq h1
        · exact hA_ndvd h2
      have step_eq : (q * (2 ^ (t + e) * a)) % 3 = (q * A) % 3 := by
        rw [Nat.mul_mod, hAe_mod, ← Nat.mul_mod]
      by_cases c0 : r % 3 = 0
      · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c0
        refine ⟨t, ⟨u, ?_⟩⟩
        dsimp [A] at hr0
        rw [hr0, hu, pow_succ']
        ring
      · by_cases c1 : (r + q * A) % 3 = 0
        · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c1
          exact ⟨t + e, ⟨u, by rw [hr1, hu, pow_succ']; ring⟩⟩
        · have c2 : (r + q * A + q * (2 ^ (t + e) * a)) % 3 = 0 := by
            rw [Nat.add_mod (r + q * A), step_eq, Nat.add_mod r (q * A)]
            rw [Nat.add_mod r (q * A)] at c1
            rcases (by omega : r % 3 = 1 ∨ r % 3 = 2) with hrm | hrm <;>
            rcases (by omega : (q * A) % 3 = 1 ∨ (q * A) % 3 = 2) with hqm | hqm <;>
            simp_all
          obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero c2
          exact ⟨t + e + e, ⟨u, by rw [hr2, hu, pow_succ']; ring⟩⟩

/-- For any `M : ℕ`, there exists `d ≥ 1` such that `M * 2^d < 3^d`. -/
private theorem two_three_gap_aux (k : ℕ) (hk : 1 ≤ k) : 2 ^ (3 * k) < 3 ^ (2 * k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add, pow_add]
    calc 2 ^ (3 * k) * 2 ^ 3 < 3 ^ (2 * k) * 2 ^ 3 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ < 3 ^ (2 * k) * 3 ^ 2 := Nat.mul_lt_mul_of_pos_left (by decide) (pow_pos (by decide) _)

theorem exists_pow_three_gt_mul_pow_two (M : ℕ) : ∃ d : ℕ, 1 ≤ d ∧ M * 2 ^ d < 3 ^ d := by
  let k := M + 1
  have hk1 : 1 ≤ k := by omega
  have hMk : M < 2 ^ k := (Nat.lt_succ_self M).trans Nat.lt_two_pow_self
  refine ⟨2 * k, by omega, ?_⟩
  calc M * 2 ^ (2 * k) < 2 ^ k * 2 ^ (2 * k) := Nat.mul_lt_mul_of_pos_right hMk (pow_pos (by decide) _)
    _ = 2 ^ (3 * k) := by rw [← pow_add]; congr 1; omega
    _ < 3 ^ (2 * k) := two_three_gap_aux k hk1

/-- Extract the 3-adic valuation `s = 3^e * u` with `¬ 3 ∣ u` for positive `s`. -/
private theorem split_three_pow_bound : ∀ m s : ℕ, s ≤ m → 0 < s → ∃ e u : ℕ, s = 3 ^ e * u ∧ ¬ 3 ∣ u := by
  intro m
  induction m with
  | zero => intro s hsm hs; omega
  | succ m ih =>
    intro s hsm hs
    by_cases hd : 3 ∣ s
    · obtain ⟨s', rfl⟩ := hd
      have hs'pos : 0 < s' := by omega
      have hs'le : s' ≤ m := by omega
      obtain ⟨e, u, eq, nd⟩ := ih s' hs'le hs'pos
      refine ⟨e + 1, u, ?_, nd⟩
      rw [eq, pow_succ']
      ring
    · exact ⟨0, s, by simp, hd⟩

private theorem split_three_pow {s : ℕ} (hs : 0 < s) : ∃ e u : ℕ, s = 3 ^ e * u ∧ ¬ 3 ∣ u :=
  split_three_pow_bound s s le_rfl hs

/-- Linear congruences modulo `3^m` when the coefficient `B` is not divisible by 3. -/
private theorem solve_mod_three_pow (m A B : ℕ) (hB : ¬ 3 ∣ B) :
    ∃ r : ℕ, 3 ^ m ∣ A + B * r := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r0, q, hq⟩ := ih
    have hBmod : B % 3 = 1 ∨ B % 3 = 2 := by omega
    have hmod0 : ∃ c : ℕ, (q + B * c) % 3 = 0 := by
      rcases hBmod with h1 | h2
      · by_cases q0 : q % 3 = 0
        · exact ⟨0, by omega⟩
        · by_cases q1 : q % 3 = 1
          · exact ⟨2, by omega⟩
          · exact ⟨1, by omega⟩
      · by_cases q0 : q % 3 = 0
        · exact ⟨0, by omega⟩
        · by_cases q1 : q % 3 = 1
          · exact ⟨1, by omega⟩
          · exact ⟨2, by omega⟩
    obtain ⟨c, hc⟩ := hmod0
    obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hc
    refine ⟨r0 + c * 3 ^ m, ⟨w, ?_⟩⟩
    calc A + B * (r0 + c * 3 ^ m) = (A + B * r0) + B * c * 3 ^ m := by ring
      _ = 3 ^ m * q + B * c * 3 ^ m := by rw [hq]
      _ = (q + B * c) * 3 ^ m := by ring
      _ = 3 * w * 3 ^ m := by rw [hw]
      _ = 3 ^ (m + 1) * w := by rw [pow_succ']; ring

/-- A single line `f(t) = a + s * t` with `0 < a`, `¬ 3 ∣ a`, `0 < s` admits one ternary
subprogression `r + 3^m * z` with `3 ∣ r` and a cheaper positive ancestor on every instance. -/
theorem single_line_reverse (f : Form) (ha_pos : 0 < f.constant) (ha : ¬ 3 ∣ f.constant)
    (hs : 0 < f.slope) (C : ℕ) :
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      ∃ i x : ℕ, 0 < x ∧ shortcutStep^[i] x = b ∧ C * x < b := by
  obtain ⟨e, u, hsplit, hu⟩ := split_three_pow hs
  obtain ⟨t, ht⟩ := pow_two_surj_mod_three_pow (e + 1) f.constant ha
  obtain ⟨A1, hA1⟩ := ht
  obtain ⟨d, hd1, hgap⟩ := exists_pow_three_gt_mul_pow_two (C * 2 ^ (t + 1))
  let B := 2 ^ t * u
  have hB : ¬ 3 ∣ B := by
    intro h
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h with h2t | hu'
    · exact absurd (Nat.Prime.dvd_of_dvd_pow (by decide) h2t) (by decide)
    · exact hu hu'
  obtain ⟨r, k0, hk0⟩ := solve_mod_three_pow d (3 * A1) B hB
  have hr3 : 3 ∣ r := by
    have hd_pos : 1 ≤ d := hd1
    have h3dvd : 3 ∣ 3 ^ d := dvd_pow_self 3 (by omega)
    have hsum : 3 ∣ 3 * A1 + B * r := h3dvd.trans ⟨k0, hk0⟩
    have hBr : 3 ∣ B * r := (Nat.dvd_add_right ⟨A1, rfl⟩).mp hsum
    rcases (by decide : Nat.Prime 3).dvd_mul.mp hBr with hb' | hr'
    · exact absurd hb' hB
    · exact hr'
  refine ⟨d, r, hr3, fun z => ?_⟩
  let b := value f (r + 3 ^ d * z)
  have hb_pos : 1 ≤ b := by
    dsimp [b, value]
    omega
  let w := 3 ^ e * (k0 + 2 ^ t * u * z)
  have hw_eq : 3 ^ d * w = 2 ^ t * b + 1 := by
    dsimp [w, b, value]
    calc 3 ^ d * (3 ^ e * (k0 + 2 ^ t * u * z))
        = 3 ^ e * (3 ^ d * k0) + 2 ^ t * (3 ^ e * u) * (3 ^ d * z) := by ring
      _ = 3 ^ e * (3 * A1 + B * r) + 2 ^ t * (3 ^ e * u) * (3 ^ d * z) := by rw [← hk0]
      _ = 3 ^ (e + 1) * A1 + 2 ^ t * (3 ^ e * u) * r + 2 ^ t * (3 ^ e * u) * (3 ^ d * z) := by
            rw [pow_succ']
            dsimp [B]
            ring
      _ = (2 ^ t * f.constant + 1) + 2 ^ t * f.slope * r + 2 ^ t * f.slope * (3 ^ d * z) := by
            rw [← hA1, ← hsplit]
      _ = 2 ^ t * (f.constant + f.slope * (r + 3 ^ d * z)) + 1 := by ring
  have hw_pos : 0 < w := by
    by_contra h0
    have hz : w = 0 := by omega
    rw [hz, mul_zero] at hw_eq
    omega
  let x := 2 ^ d * w - 1
  have hx_pos : 0 < x := by
    have h2d : 2 ≤ 2 ^ d := by
      calc (2 : ℕ) = 2 ^ 1 := rfl
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd1
    have hprod : 2 ≤ 2 ^ d * w := by nlinarith
    dsimp [x]
    omega
  refine ⟨t + d, x, hx_pos, ?_, ?_⟩
  · rw [iterate_add_apply, show shortcutStep^[d] x = 3 ^ d * w - 1 from odd_run d w hw_pos,
      show 3 ^ d * w - 1 = 2 ^ t * b by omega, halve_run]
  · have h3x : 3 ^ d * x < 2 ^ d * (2 ^ (t + 1) * b) := by
      have hxlt : x < 2 ^ d * w := by dsimp [x]; omega
      calc 3 ^ d * x < 3 ^ d * (2 ^ d * w) := Nat.mul_lt_mul_of_pos_left hxlt (pow_pos (by decide) _)
        _ = 2 ^ d * (3 ^ d * w) := by ring
        _ = 2 ^ d * (2 ^ t * b + 1) := by rw [hw_eq]
        _ ≤ 2 ^ d * (2 ^ (t + 1) * b) := by
          apply Nat.mul_le_mul_left
          have h1 : 1 ≤ 2 ^ t * b := Nat.mul_pos (pow_pos (by decide) _) hb_pos
          rw [show 2 ^ (t + 1) * b = 2 * (2 ^ t * b) by rw [pow_succ]; ring]
          omega
    have hstrict : 3 ^ d * (C * x) < 3 ^ d * b := by
      rcases Nat.eq_zero_or_pos C with rfl | hCpos
      · simpa using Nat.mul_pos (pow_pos (by decide : 0 < 3) d) hb_pos
      · calc 3 ^ d * (C * x) = C * (3 ^ d * x) := by ring
          _ < C * (2 ^ d * (2 ^ (t + 1) * b)) := Nat.mul_lt_mul_of_pos_left h3x hCpos
          _ = (C * 2 ^ (t + 1) * 2 ^ d) * b := by ring
          _ < 3 ^ d * b := Nat.mul_lt_mul_of_pos_right hgap hb_pos
    exact Nat.lt_of_mul_lt_mul_left hstrict

/-- Shift a `Form` along the progression `r + 3^m * z`. -/
def shiftForm (f : Form) (m r : ℕ) : Form :=
  ⟨f.constant + f.slope * r, f.slope * 3 ^ m⟩

theorem value_shiftForm (f : Form) (m r z : ℕ) :
    value (shiftForm f m r) z = value f (r + 3 ^ m * z) := by
  dsimp [value, shiftForm]
  ring

/-- Auxiliary length-indexed proof for `list_reverse`. -/
private theorem list_reverse_len : ∀ (n : ℕ) (lines : List Form), lines.length = n →
    (∀ f ∈ lines, 0 < f.constant ∧ ¬ 3 ∣ f.constant ∧ 0 < f.slope) → ∀ C : ℕ,
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ f ∈ lines, ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      ∃ i x : ℕ, 0 < x ∧ shortcutStep^[i] x = b ∧ C * x < b := by
  intro n
  induction n with
  | zero =>
    intro lines hlen _ C
    rcases lines with _ | _
    · exact ⟨0, 0, by decide, fun f hf => by contradiction⟩
    · simp at hlen
  | succ n ih =>
    intro lines hlen hok C
    rcases lines with _ | ⟨g, rest⟩
    · simp at hlen
    · have hrest_len : rest.length = n := by simpa using hlen
      have hg := hok g (by simp)
      obtain ⟨m1, r1, hr1, hhead⟩ := single_line_reverse g hg.1 hg.2.1 hg.2.2 C
      let rest' := rest.map (fun f => shiftForm f m1 r1)
      have hrest'_len : rest'.length = n := by simp [rest', hrest_len]
      have hrest' : ∀ f' ∈ rest', 0 < f'.constant ∧ ¬ 3 ∣ f'.constant ∧ 0 < f'.slope := by
        intro f' hf'
        rw [List.mem_map] at hf'
        obtain ⟨f, hfmem, rfl⟩ := hf'
        have hfok := hok f (List.mem_cons_of_mem g hfmem)
        dsimp [shiftForm]
        refine ⟨by omega, ?_, Nat.mul_pos hfok.2.2 (pow_pos (by decide) _)⟩
        intro hdvd
        have hd_slope : 3 ∣ f.slope * r1 := dvd_mul_of_dvd_right hr1 f.slope
        exact hfok.2.1 ((Nat.dvd_add_left hd_slope).mp hdvd)
      obtain ⟨m2, r2, hr2, htail⟩ := ih rest' hrest'_len hrest' C
      refine ⟨m1 + m2, r1 + 3 ^ m1 * r2, ?_, fun f hf z => ?_⟩
      · exact dvd_add hr1 (dvd_mul_of_dvd_right hr2 _)
      · rcases List.mem_cons.mp hf with rfl | hmem
        · rw [show r1 + 3 ^ m1 * r2 + 3 ^ (m1 + m2) * z =
              r1 + 3 ^ m1 * (r2 + 3 ^ m2 * z) by rw [pow_add]; ring]
          exact hhead (r2 + 3 ^ m2 * z)
        · have hf'mem : shiftForm f m1 r1 ∈ rest' := List.mem_map.mpr ⟨f, hmem, rfl⟩
          have hspec := htail (shiftForm f m1 r1) hf'mem z
          rw [value_shiftForm] at hspec
          simpa only [show r1 + 3 ^ m1 * r2 + 3 ^ (m1 + m2) * z =
              r1 + 3 ^ m1 * (r2 + 3 ^ m2 * z) by rw [pow_add]; ring] using hspec

/-- A finite book of lines with `0 < f.constant`, `¬ 3 ∣ f.constant`, `0 < f.slope` admits
one simultaneous ternary progression `r + 3^m * z` with `3 ∣ r` paying every line under `C`. -/
theorem list_reverse (lines : List Form)
    (hok : ∀ f ∈ lines, 0 < f.constant ∧ ¬ 3 ∣ f.constant ∧ 0 < f.slope) (C : ℕ) :
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ f ∈ lines, ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      ∃ i x : ℕ, 0 < x ∧ shortcutStep^[i] x = b ∧ C * x < b :=
  list_reverse_len lines.length lines rfl hok C

/-- Paired ternary reverse progression covering both `f(t)` and `9 * f(t) - 1` strictly below
`b / C` on a ternary subprogression `r + 3^m * z`. -/
theorem paired_reverse (f : Form) (ha_pos : 0 < f.constant) (ha : ¬ 3 ∣ f.constant)
    (hs : 0 < f.slope) (C : ℕ) :
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      ∃ i x j y : ℕ, 0 < x ∧ 0 < y ∧
        shortcutStep^[i] x = b ∧ shortcutStep^[j] y = 9 * b - 1 ∧
        C * max x y < b := by
  let uf := ThreeHeightSixGateCertificates.upper f
  have huf_pos : 0 < uf.constant := by
    change 0 < 9 * f.constant - 1
    omega
  have huf_ndvd : ¬ 3 ∣ uf.constant := by
    change ¬ 3 ∣ (9 * f.constant - 1)
    omega
  have huf_slope : 0 < uf.slope := by
    change 0 < 9 * f.slope
    omega
  obtain ⟨m, r, hr, hlist⟩ := list_reverse [f, uf] (fun g hg => by
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨ha_pos, ha, hs⟩
    · rcases List.mem_cons.mp hg' with rfl | hg''
      · exact ⟨huf_pos, huf_ndvd, huf_slope⟩
      · contradiction) (9 * C)
  refine ⟨m, r, hr, fun z => ?_⟩
  let t := r + 3 ^ m * z
  let b := value f t
  obtain ⟨i, x, hx_pos, hxi, hx_lt⟩ := hlist f (by simp) z
  obtain ⟨j, y, hy_pos, hyj, hy_lt⟩ := hlist uf (by simp) z
  change ∃ i x j y, 0 < x ∧ 0 < y ∧
    shortcutStep^[i] x = b ∧ shortcutStep^[j] y = 9 * b - 1 ∧ C * max x y < b
  have hy_eq : value uf t = 9 * b - 1 := by
    dsimp [uf, ThreeHeightSixGateCertificates.upper, b, value]
    rw [show 9 * f.slope * t = 9 * (f.slope * t) by ring]
    omega
  rw [hy_eq] at hyj hy_lt
  refine ⟨i, x, j, y, hx_pos, hy_pos, hxi, hyj, ?_⟩
  have hCx : C * x < b := by
    have h9 : 9 * (C * x) < 9 * b := by
      rw [← mul_assoc]
      exact lt_of_lt_of_le hx_lt (Nat.le_mul_of_pos_left b (by decide))
    exact Nat.lt_of_mul_lt_mul_left h9
  have hCy : C * y < b := by
    have h9 : 9 * C * y < 9 * b := lt_of_lt_of_le hy_lt (by omega)
    rw [show 9 * C * y = 9 * (C * y) by ring] at h9
    exact Nat.lt_of_mul_lt_mul_left h9
  rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; exact hCx
  · rw [hmax]; exact hCy

/-- Helper lemma: any shortcut-invariant predicate closes `Q P b` along the paired
ternary progression whenever positives below `b / C` satisfy `P`. -/
theorem paired_reverse_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (f : Form) (ha_pos : 0 < f.constant) (ha : ¬ 3 ∣ f.constant) (hs : 0 < f.slope) (C : ℕ) :
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      (∀ u, 0 < u → C * u < b → P u) → Q P b := by
  obtain ⟨m, r, hr, hrev⟩ := paired_reverse f ha_pos ha hs C
  refine ⟨m, r, hr, fun z hbelow => ?_⟩
  obtain ⟨i, x, j, y, hx, hy, hxi, hyj, hmax⟩ := hrev z
  have label : ∀ k n, P n ↔ P (shortcutStep^[k] n) := by
    intro k n
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have hCx : C * x < value f (r + 3 ^ m * z) := by
    rcases max_cases x y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [← h]; exact hmax
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left C (le_max_left x y)) hmax
  have hCy : C * y < value f (r + 3 ^ m * z) := by
    rcases max_cases x y with ⟨h, _⟩ | ⟨h, _⟩
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left C (le_max_right x y)) hmax
    · rw [← h]; exact hmax
  have px : P (value f (r + 3 ^ m * z)) := by
    rw [← hxi]
    exact (label i x).mp (hbelow x hx hCx)
  have py : P (9 * value f (r + 3 ^ m * z) - 1) := by
    rw [← hyj]
    exact (label j y).mp (hbelow y hy hCy)
  exact ⟨fun _ => py, fun _ => px⟩

/-- Specialization to any row-314 affine subprogression `f` (`f.constant % 288 = 82`, `0 < f.slope`)
at the buyer interval scale `C = 2^4096 * 196609`. -/
theorem row314_paired_reverse (f : Form) (hrow : f.constant % 288 = 82) (hs : 0 < f.slope) :
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      ∃ i x j y : ℕ, 0 < x ∧ 0 < y ∧
        shortcutStep^[i] x = b ∧ shortcutStep^[j] y = 9 * b - 1 ∧
        (2 ^ 4096 * 196609) * max x y < b := by
  have ha_pos : 0 < f.constant := by omega
  have ha_ndvd : ¬ 3 ∣ f.constant := by omega
  exact paired_reverse f ha_pos ha_ndvd hs (2 ^ 4096 * 196609)

/-- Simultaneous paired ternary reverse progression covering every line in a finite book and its
`9 * b - 1` partner within `C * max x y < b`. -/
theorem book_paired_reverse (lines : List Form)
    (hok : ∀ f ∈ lines, 0 < f.constant ∧ ¬ 3 ∣ f.constant ∧ 0 < f.slope) (C : ℕ) :
    ∃ m r : ℕ, 3 ∣ r ∧ ∀ f ∈ lines, ∀ z : ℕ,
      let b := value f (r + 3 ^ m * z)
      ∃ i x j y : ℕ, 0 < x ∧ 0 < y ∧
        shortcutStep^[i] x = b ∧ shortcutStep^[j] y = 9 * b - 1 ∧
        C * max x y < b := by
  let pairs := lines ++ lines.map ThreeHeightSixGateCertificates.upper
  have hpairs : ∀ g ∈ pairs, 0 < g.constant ∧ ¬ 3 ∣ g.constant ∧ 0 < g.slope := by
    intro g hg
    rcases List.mem_append.mp hg with h | h
    · exact hok g h
    · rw [List.mem_map] at h
      obtain ⟨f, hf, rfl⟩ := h
      obtain ⟨ha, hand, hs⟩ := hok f hf
      change 0 < 9 * f.constant - 1 ∧ ¬ 3 ∣ (9 * f.constant - 1) ∧ 0 < 9 * f.slope
      refine ⟨by omega, by omega, by omega⟩
  obtain ⟨m, r, hr, hrev⟩ := list_reverse pairs hpairs (9 * C)
  refine ⟨m, r, hr, fun f hf z => ?_⟩
  obtain ⟨i, x, hx, hxi, hx_lt⟩ := hrev f (List.mem_append_left _ hf) z
  obtain ⟨j, y, hy, hyj, hy_lt⟩ :=
    hrev (ThreeHeightSixGateCertificates.upper f)
      (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩)) z
  let b := value f (r + 3 ^ m * z)
  have huf : value (ThreeHeightSixGateCertificates.upper f) (r + 3 ^ m * z) = 9 * b - 1 := by
    have hf_pos : 0 < f.constant := (hok f hf).1
    dsimp [ThreeHeightSixGateCertificates.upper, b, value]
    rw [show 9 * f.slope * (r + 3 ^ m * z) = 9 * (f.slope * (r + 3 ^ m * z)) by ring]
    omega
  rw [huf] at hyj hy_lt
  refine ⟨i, x, j, y, hx, hy, hxi, hyj, ?_⟩
  have hCx : C * x < b := by
    have h9 : 9 * (C * x) < 9 * b := by
      rw [← mul_assoc]
      exact lt_of_lt_of_le hx_lt (Nat.le_mul_of_pos_left b (by decide))
    exact Nat.lt_of_mul_lt_mul_left h9
  have hCy : C * y < b := by
    have h9 : 9 * C * y < 9 * b := lt_of_lt_of_le hy_lt (by omega)
    rw [show 9 * C * y = 9 * (C * y) by ring] at h9
    exact Nat.lt_of_mul_lt_mul_left h9
  rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩
  · rw [hmax]; exact hCx
  · rw [hmax]; exact hCy

#print axioms halve_run
#print axioms odd_run
#print axioms pow_two_surj_mod_three_pow
#print axioms single_line_reverse
#print axioms list_reverse
#print axioms paired_reverse
#print axioms row314_paired_reverse
#print axioms book_paired_reverse

end CollatzConjecture.Row314TernaryReverseBook
