import Collatz.Community.Ledger.TwoCrestSourceWindow

/-! # The negative upper tower (n-7098c4c163): sole requester and forward gate exclusion

Fix `h ≥ 23`, `N ≥ max(6h+12, 4m+11)` and a CRT parameter `w ≤ 2^N·3^(m+5)` with
`2^N ∣ 3^(h+2) w + 1` and `2^h w ≡ 17 + 243a (mod 3^(m+5))` (the least positive CRT solution is
one such `w`). Put `f = 2^h w = 17 + 243k`, `B = 10 + 144k`.

* `address`: `k ≡ a (mod 3^m)` and `k ≡ 1795093 (mod 2^23)`.
* `negative_tower`: directly, with no incidence hypothesis,
  - the row-13 source `n₁ = 4B − 1 = (64f − 35)/27` survives through `Nat.size n₁`;
  - the other two physical sources `n₂ = 2f − 1`, `n₃ = f/4 − 1` drop within their horizons;
  - `B` is in the genuine sparse set `OneFamilySparseS.S`;
  - the upper arm from `9B − 1` stays above `B` for every clock `j ≤ h + N + 4`, and at least
    `9B − 1` except at `j = 2`, where the value is `4f − 1 ≡ 4 (mod 9)`;
  - hence no face `c` or `9c − 1` of any smaller gate `c < B` occurs on that prefix.
* `unique_requester`: under the audited three-source screen (`TwoCrestSourceWindow.Screen`),
  `B ∈ S` holds exactly through `n₁`, and `n₂`, `n₃` do not survive.

Forward-only scope: inverse edges and variable-clock routes are not addressed. -/

namespace CollatzConjecture.NegativeTowerUpperArm

open Function TwoCrestSourceWindow
open TriplingOneFamilySparseRequests (drops)

/-- `k ≡ a (mod 3^m)` and `k ≡ 1795093 (mod 2^23)` from the CRT congruences. -/
theorem address {h m a w : ℕ} (h23 : 23 ≤ h)
    (hcong : (2^h * w) % 3^(m+5) = (17 + 243 * a) % 3^(m+5)) :
    ∃ k, 2^h * w = 17 + 243 * k ∧ k % 3^m = a % 3^m ∧ k % 2^23 = 1795093 := by
  have p243 : 3^(m+5) = 243 * 3^m := by ring
  have dv : 243 ∣ 3^(m+5) := by rw [p243]; exact dvd_mul_right _ _
  have f243 : (2^h * w) % 243 = 17 := by
    have := congrArg (· % 243) hcong
    simp only [Nat.mod_mod_of_dvd _ dv] at this
    omega
  obtain ⟨k, hk⟩ : ∃ k, 2^h * w = 17 + 243 * k := ⟨(2^h * w) / 243, by omega⟩
  refine ⟨k, hk, ?_, ?_⟩
  · have e : Nat.ModEq (243 * 3^m) (243 * k) (243 * a) := by
      rw [hk] at hcong
      unfold Nat.ModEq
      rw [← p243]
      exact Nat.ModEq.add_left_cancel' 17 hcong
    exact Nat.ModEq.mul_left_cancel' (by norm_num) e
  · have d : 2^23 ∣ 2^h * w := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 h23) w
    rw [hk] at d
    have : (2:ℕ)^23 = 8388608 := by norm_num
    rw [this] at d ⊢
    omega

/-- The tower hypotheses give a two-crest family with `N ≤ L + 1`. -/
theorem family_of_tower {h N w k : ℕ} (h23 : 23 ≤ h) (hN : 6 * h + 12 ≤ N)
    (dvd : 2^N ∣ 3^(h+2) * w + 1) (hf : 2^h * w = 17 + 243 * k) :
    ∃ L r, N ≤ L + 1 ∧ Family h L w r k := by
  have wodd : w % 2 = 1 := by
    by_contra hc
    obtain ⟨c, rfl⟩ : ∃ c, w = 2 * c := ⟨w / 2, by omega⟩
    have h2 : (2:ℕ) ∣ 3^(h+2) * (2 * c) + 1 := dvd_trans (dvd_pow_self 2 (by omega)) dvd
    rw [show 3^(h+2) * (2 * c) + 1 = 2 * (3^(h+2) * c) + 1 by ring] at h2
    omega
  obtain ⟨e, r, rodd, hr⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3^(h+2) * w + 1) (by omega)
  have r1 : r % 2 = 1 := Nat.odd_iff.mp rodd
  have eN : N ≤ e := by
    by_contra hc
    push Not at hc
    have d2 : 2^e * 2 ∣ 2^e * r := by
      rw [← pow_succ, ← hr]; exact dvd_trans (Nat.pow_dvd_pow 2 (by omega)) dvd
    have := Nat.dvd_of_mul_dvd_mul_left (by positivity) d2
    omega
  obtain ⟨L, rfl⟩ : ∃ L, e = L + 1 := ⟨e - 1, by omega⟩
  exact ⟨L, r, eN, h23, by omega, wodd, r1, hf, hr⟩

/-- The window inequality for the tower. -/
theorem tower_window {h N m L w r k : ℕ} (F : Family h L w r k) (hm : 4 * m + 11 ≤ N)
    (hNL : N ≤ L + 1) (hw : w ≤ 2^N * 3^(m+5)) :
    r ≤ 3^(2*h+L+5) / 2^(h+L+1) := by
  have h23 := F.h23
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have t := tower_ratio m (h + N) (by omega)
  have A : r * 2^(h+L+1) = 2^h * (3^(h+2) * w + 1) := by rw [F.hq]; ring
  have B1 : 3^(h+2) * w ≤ 3^(h+2) * (2^N * 3^(m+5)) := Nat.mul_le_mul_left _ hw
  have C1 : 3^(2*h+N+4) ≤ 3^(2*h+L+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have t2 : 3^(h+4) * (2 * 3^(m+3) * 2^(h+N)) ≤ 3^(h+4) * 3^(h+N) := Nat.mul_le_mul_left _ t
  have e1 : 3^(h+4) * 3^(h+N) = 3^(2*h+N+4) := by ring
  have e2 : 3^(h+4) * (2 * 3^(m+3) * 2^(h+N)) =
      2 * (2^h * (3^(h+2) * (2^N * 3^(m+5)))) := by ring
  have e3 : 2^h ≤ 2^h * (3^(h+2) * (2^N * 3^(m+5))) := Nat.le_mul_of_pos_right _ (by positivity)
  have e4 : 2^h * (3^(h+2) * w + 1) = 2^h * (3^(h+2) * w) + 2^h := by ring
  have e5 : 2^h * (3^(h+2) * w) ≤ 2^h * (3^(h+2) * (2^N * 3^(m+5))) := Nat.mul_le_mul_left _ B1
  rw [A]
  omega

theorem two_pow_le_three_pow : ∀ h, 2 ≤ h → 2 * 2^h ≤ 3^h := by
  intro h hh
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ h _ ih => rw [pow_succ, pow_succ]; omega

variable {h L w r k : ℕ}

theorem upper_start (k : ℕ) : 9 * B k - 1 = 89 + 1296 * k := by unfold B; omega

theorem arm_two (k : ℕ) : shortcutStep^[2] (89 + 1296 * k) = 67 + 972 * k := by
  have t1 : shortcutStep (89 + 1296 * k) = 134 + 1944 * k := by rw [step_odd (by omega)]; omega
  have t2 : shortcutStep (134 + 1944 * k) = 67 + 972 * k := by rw [step_even (by omega)]; omega
  simp only [iterate_succ_apply, iterate_zero_apply, t1, t2]

/-- The upper arm stays at least `9B − 1` through the crest, except at clock 2. -/
theorem arm_ge (F : Family h L w r k) :
    ∀ j ≤ h + L + 5, j ≠ 2 → 89 + 1296 * k ≤ shortcutStep^[j] (89 + 1296 * k) := by
  intro j hj j2
  have hf := F.hf
  have wp := w_pos F
  have h23 := F.h23
  have big : 89 + 1296 * k ≤ 2^L * r - 1 := by
    have hq := hq2 F
    have p := two_pow_le_three_pow h (by omega)
    have q1 : 2 * (2^h * w) ≤ 3^h * w := by
      calc 2 * (2^h * w) = (2 * 2^h) * w := by ring
        _ ≤ 3^h * w := Nat.mul_le_mul_right _ p
    have q2 : 3^(h+2) * w = 9 * (3^h * w) := by ring
    omega
  rcases Nat.lt_or_ge j 2 with jl | jg
  · interval_cases j
    · simp
    · rw [iterate_one, step_odd (by omega)]; omega
  obtain ⟨i, rfl⟩ : ∃ i, j = (i + 1) + 2 := ⟨j - 3, by omega⟩
  rw [iterate_add_apply, arm_two, four_f F, iterate_succ_apply]
  have e6 : shortcutStep (2^(h+2) * w - 1) = 2^(h+1) * (3 * w) - 1 := by
    have : 0 < 2^(h+1) * w := Nat.mul_pos (by positivity) wp
    rw [show 2^(h+2) * w = 2 * (2^(h+1) * w) by ring,
      show 2^(h+1) * (3 * w) = 3 * (2^(h+1) * w) by ring, step_odd (by omega)]
    omega
  rw [e6]
  have six : 89 + 1296 * k ≤ 2^(h+1) * (3 * w) - 1 := by
    have : 2^(h+1) * (3 * w) = 6 * (2^h * w) := by ring
    omega
  by_cases hi : i ≤ h + 1
  · exact le_trans six (odd_run_ge _ _ (by omega) i hi)
  obtain ⟨g, rfl⟩ : ∃ g, i = (g + 1) + (h + 1) := ⟨i - (h + 2), by omega⟩
  rw [iterate_add_apply, odd_run _ _ (by omega), show 3^(h+1) * (3 * w) = 3^(h+2) * w by ring,
    iterate_succ_apply, crest_half F]
  exact le_trans big (odd_run_ge _ _ (r_pos F) g (by omega))

theorem arm_gt (F : Family h L w r k) :
    ∀ j ≤ h + L + 5, B k < shortcutStep^[j] (9 * B k - 1) := by
  intro j hj
  rw [upper_start]
  by_cases j2 : j = 2
  · subst j2; rw [arm_two]; unfold B; omega
  · have := arm_ge F j hj j2; unfold B; omega

/-- No face of a smaller gate occurs on the upper prefix. -/
theorem gate_exclusion (F : Family h L w r k) :
    ∀ j ≤ h + L + 5, ∀ c < B k,
      shortcutStep^[j] (9 * B k - 1) ≠ c ∧ shortcutStep^[j] (9 * B k - 1) ≠ 9 * c - 1 := by
  intro j hj c hc
  rw [upper_start]
  have hB : B k = 10 + 144 * k := rfl
  by_cases j2 : j = 2
  · subst j2; rw [arm_two]; omega
  · have := arm_ge F j hj j2; omega

/-- **The negative upper tower**, with no incidence hypothesis. -/
theorem negative_tower {h N m w k : ℕ} (h23 : 23 ≤ h) (hN : 6 * h + 12 ≤ N)
    (hm : 4 * m + 11 ≤ N) (hw : w ≤ 2^N * 3^(m+5)) (dvd : 2^N ∣ 3^(h+2) * w + 1)
    (hf : 2^h * w = 17 + 243 * k) :
    Survives (n1 k) ∧
    drops (n2 h w) (Nat.size (n2 h w)) (n2 h w) = true ∧
    drops (n3 h w) (Nat.size (n3 h w)) (n3 h w) = true ∧
    OneFamilySparseS.S (B k) ∧
    (∀ j ≤ h + N + 4, B k < shortcutStep^[j] (9 * B k - 1) ∧
      (j ≠ 2 → 9 * B k - 1 ≤ shortcutStep^[j] (9 * B k - 1))) ∧
    shortcutStep^[2] (9 * B k - 1) = 4 * (2^h * w) - 1 ∧
    shortcutStep^[2] (9 * B k - 1) % 9 = 4 ∧
    (∀ j ≤ h + N + 4, ∀ c < B k,
      shortcutStep^[j] (9 * B k - 1) ≠ c ∧ shortcutStep^[j] (9 * B k - 1) ≠ 9 * c - 1) := by
  obtain ⟨L, r, hNL, F⟩ := family_of_tower h23 hN dvd hf
  have win := tower_window F hm hNL hw
  refine ⟨window_survives F win, n2_drops F, n3_drops F, window_S F win, fun j hj => ⟨arm_gt F j
    (by omega), fun j2 => ?_⟩, ?_, ?_, fun j hj => gate_exclusion F j (by omega)⟩
  · rw [upper_start]; exact arm_ge F j (by omega) j2
  · rw [upper_start, arm_two, hf]; omega
  · rw [upper_start, arm_two]; omega

/-- Under the audited three-source screen, `n₁` is the unique surviving requester. -/
theorem unique_requester {h N m w k : ℕ} (h23 : 23 ≤ h) (hN : 6 * h + 12 ≤ N)
    (hm : 4 * m + 11 ≤ N) (hw : w ≤ 2^N * 3^(m+5)) (dvd : 2^N ∣ 3^(h+2) * w + 1)
    (hf : 2^h * w = 17 + 243 * k) (screen : Screen h w k) :
    (OneFamilySparseS.S (B k) ↔ Survives (n1 k)) ∧ Survives (n1 k) ∧
    ¬ Survives (n2 h w) ∧ ¬ Survives (n3 h w) := by
  obtain ⟨L, r, hNL, F⟩ := family_of_tower h23 hN dvd hf
  have win := tower_window F hm hNL hw
  refine ⟨S_iff_n1 F screen, window_survives F win, fun hs => ?_, fun hs => ?_⟩
  · exact absurd ((n2_drops F).symm.trans hs) (by decide)
  · exact absurd ((n3_drops F).symm.trans hs) (by decide)

end CollatzConjecture.NegativeTowerUpperArm
