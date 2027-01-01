import Collatz.Community.Ledger.Row314ExternalArm

/-!
# Ray 29: effective-size equivalence, shadowing horizon, translation bound (n-bbefddb8f8)

For the shortcut map `T` (`shortcutStep`):
1. `affine_form`: `2^q · T^q u = 3^j · u + C` with `j` the odd count of the word and `C ≥ 0`,
   `C = 0 ↔ j = 0`; and `effective_size_iff`:
   `2^(1721+q) z ≤ 3^(42+j) B ↔ 2^q z / 3^j ≤ 3^42 B / 2^1721` over `ℚ`.
2. `shadow`: if `y = x + 2^k d` with `d` odd then `T^s x` and `T^s y` have equal parity for
   `s < k`, and at `s = k` the difference is `3^a d` (odd, so the parities split), where `a` is
   the odd count of the common prefix. Instantiated on the ray
   `B_t = 5004055690642 + 2972033482752 t` (`2972033482752 = 2^24 3^11`) with `m - t = 2^v d`:
   horizon `24 + v`, difference `3^(a+11) d` at the split.
3. `translation_bound`: `slope·t < B_t` and `3^42 B_t < 2^1721 y` give `t < 2^1697 y / 3^53`.
-/

namespace CollatzConjecture.Ray29EffectiveSizeShadow

open Function

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

theorem step_even (x : ℕ) (h : x % 2 = 0) : 2 * shortcutStep x = x := by
  rw [step_def, if_pos (Nat.even_iff.mpr h)]; omega

theorem step_odd (x : ℕ) (h : x % 2 = 1) : 2 * shortcutStep x = 3 * x + 1 := by
  rw [step_def, if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]; omega

/-- Odd inputs among `T^0 u, …, T^(q-1) u`. -/
def oddCount (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => oddCount u q + if shortcutStep^[q] u % 2 = 1 then 1 else 0

/-! ## 1. Affine predecessor form and effective size -/

theorem affine_form (u : ℕ) : ∀ q : ℕ, ∃ C : ℕ,
    2^q * shortcutStep^[q] u = 3^(oddCount u q) * u + C ∧ (C = 0 ↔ oddCount u q = 0)
  | 0 => ⟨0, by simp [oddCount]⟩
  | q+1 => by
    obtain ⟨C, hC, hz⟩ := affine_form u q
    rw [iterate_succ_apply']
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[q] u) with h | h
    · refine ⟨C, ?_, ?_⟩
      · have e := step_even _ h
        have hc : oddCount u (q+1) = oddCount u q := by simp [oddCount, h]
        rw [hc, pow_succ, Nat.mul_assoc, e, hC]
      · have hc : oddCount u (q+1) = oddCount u q := by simp [oddCount, h]
        rw [hc]; exact hz
    · refine ⟨3 * C + 2^q, ?_, ?_⟩
      · have e := step_odd _ h
        have hc : oddCount u (q+1) = oddCount u q + 1 := by simp [oddCount, h]
        rw [hc, pow_succ, Nat.mul_assoc, e, pow_succ]
        calc 2^q * (3 * shortcutStep^[q] u + 1) = 3 * (2^q * shortcutStep^[q] u) + 2^q := by ring
          _ = 3^(oddCount u q) * 3 * u + (3 * C + 2^q) := by rw [hC]; ring
      · have hc : oddCount u (q+1) = oddCount u q + 1 := by simp [oddCount, h]
        rw [hc]
        have : 0 < 2^q := by positivity
        constructor <;> intro h' <;> omega

/-- The gain inequality is exactly effective size at most `F = 3^42 B / 2^1721`. -/
theorem effective_size_iff (q j : ℕ) (z B : ℚ) :
    (2:ℚ)^(1721+q) * z ≤ 3^(42+j) * B ↔ 2^q * z / 3^j ≤ 3^42 * B / 2^1721 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, pow_add]
  constructor <;> intro h <;> linarith

/-- Effective size dominates the predecessor: `u ≤ 2^q z / 3^j` when `2^q z = 3^j u + C`. -/
theorem effective_ge (u : ℕ) (q : ℕ) :
    (u : ℚ) ≤ 2^q * (shortcutStep^[q] u : ℕ) / 3^(oddCount u q) := by
  obtain ⟨C, hC, -⟩ := affine_form u q
  have hQ : ((2^q * shortcutStep^[q] u : ℕ) : ℚ) = ((3^(oddCount u q) * u + C : ℕ) : ℚ) := by
    rw [hC]
  push_cast at hQ
  rw [le_div_iff₀ (by positivity), hQ]
  have : (0:ℚ) ≤ C := by positivity
  linarith

/-! ## 2. Shadowing horizon -/

theorem step_shift (x D : ℕ) :
    shortcutStep (x + 2 * D) = shortcutStep x + if x % 2 = 1 then 3 * D else D := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · have h1 := step_even x h
    have h2 := step_even (x + 2 * D) (by omega)
    rw [if_neg (by omega)]
    omega
  · have h1 := step_odd x h
    have h2 := step_odd (x + 2 * D) (by omega)
    rw [if_pos h]
    omega

/-- Common-word shadowing: `T^s y = T^s x + 2^(k-s) 3^(a_s) d` for `s ≤ k`. -/
theorem shadow_eq (x k d : ℕ) :
    ∀ s ≤ k, shortcutStep^[s] (x + 2^k * d) =
      shortcutStep^[s] x + 2^(k-s) * 3^(oddCount x s) * d
  | 0, _ => by simp [oddCount]
  | s+1, hs => by
    have ih := shadow_eq x k d s (by omega)
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    have hk : k - s = (k - (s+1)) + 1 := by omega
    rw [hk, pow_succ]
    have e : shortcutStep^[s] x + 2^(k-(s+1)) * 2 * 3^(oddCount x s) * d =
        shortcutStep^[s] x + 2 * (2^(k-(s+1)) * 3^(oddCount x s) * d) := by ring
    rw [e, step_shift]
    rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[s] x) with h | h
    · have hc : oddCount x (s+1) = oddCount x s := by simp [oddCount, h]
      rw [if_neg (by omega), hc]
    · have hc : oddCount x (s+1) = oddCount x s + 1 := by simp [oddCount, h]
      rw [if_pos h, hc, pow_succ]
      ring

theorem shadow_parity (x k d : ℕ) (s : ℕ) (hs : s < k) :
    shortcutStep^[s] (x + 2^k * d) % 2 = shortcutStep^[s] x % 2 := by
  rw [shadow_eq x k d s hs.le]
  have : 2^(k-s) = 2 * 2^(k-s-1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  have e : 2 * 2^(k-s-1) * 3^(oddCount x s) * d = 2 * (2^(k-s-1) * 3^(oddCount x s) * d) := by ring
  rw [e]
  generalize 2^(k-s-1) * 3^(oddCount x s) * d = M
  omega

theorem shadow_split (x k d : ℕ) (hd : d % 2 = 1) :
    shortcutStep^[k] (x + 2^k * d) = shortcutStep^[k] x + 3^(oddCount x k) * d ∧
    shortcutStep^[k] (x + 2^k * d) % 2 ≠ shortcutStep^[k] x % 2 := by
  have h := shadow_eq x k d k le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h
  refine ⟨h, ?_⟩
  have h3 : 3^(oddCount x k) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have hodd : 3^(oddCount x k) * d % 2 = 1 := by
    rw [Nat.mul_mod, h3, hd]
  rw [h]
  generalize 3^(oddCount x k) * d = M at hodd ⊢
  omega

/-- The ray `B_t = 5004055690642 + 2972033482752 t`. -/
def B (t : ℕ) : ℕ := 5004055690642 + 2972033482752 * t

theorem slope_eq : (2972033482752 : ℕ) = 2^24 * 3^11 := by norm_num

theorem ray_gap (t v d : ℕ) : B t + 2^(24+v) * (3^11 * d) = B (t + 2^v * d) := by
  unfold B; rw [pow_add]; ring

/-- Ray instance: with `m - t = 2^v d`, `d` odd, the words of `B_t` and `B_m` agree for
`s < 24 + v` and split at `24 + v` with difference `3^(a+11) d`. -/
theorem ray_shadow (t m v d : ℕ) (hm : m = t + 2^v * d) (hd : d % 2 = 1) :
    (∀ s < 24 + v, shortcutStep^[s] (B m) % 2 = shortcutStep^[s] (B t) % 2) ∧
    shortcutStep^[24+v] (B m) = shortcutStep^[24+v] (B t) + 3^(oddCount (B t) (24+v) + 11) * d ∧
    shortcutStep^[24+v] (B m) % 2 ≠ shortcutStep^[24+v] (B t) % 2 := by
  have hB : B m = B t + 2^(24+v) * (3^11 * d) := by rw [ray_gap, hm]
  have hd' : (3^11 * d) % 2 = 1 :=
    Nat.odd_iff.mp (Odd.mul (by decide) (Nat.odd_iff.mpr hd))
  obtain ⟨h1, h2⟩ := shadow_split (B t) (24+v) (3^11 * d) hd'
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · rw [hB]; exact shadow_parity (B t) (24+v) (3^11 * d) s hs
  · rw [hB, h1, pow_add]; ring
  · rw [hB]; exact h2

/-! ## 3. Translation bound -/

theorem translation_bound (t Bt y : ℚ) (hslope : 2972033482752 * t < Bt)
    (hsec : 3^42 * Bt < 2^1721 * y) : t * 3^53 < 2^1697 * y ∧ t < 2^1697 * y / 3^53 := by
  have h1 : (3:ℚ)^42 * (2972033482752 * t) < 3^42 * Bt :=
    mul_lt_mul_of_pos_left hslope (by positivity)
  have key : t * 3^53 < 2^1697 * y := by
    have e1 : (3:ℚ)^42 * (2972033482752 * t) = 2^24 * (t * 3^53) := by
      rw [show (2972033482752:ℚ) = 2^24 * 3^11 by norm_num]; ring
    have e2 : (2:ℚ)^1721 * y = 2^24 * (2^1697 * y) := by
      rw [← mul_assoc, ← pow_add]
    have h2 : (2:ℚ)^24 * (t * 3^53) < 2^24 * (2^1697 * y) := by
      rw [← e1, ← e2]; linarith
    exact lt_of_mul_lt_mul_left h2 (by positivity)
  exact ⟨key, by rw [lt_div_iff₀ (by positivity)]; exact key⟩

#print axioms affine_form
#print axioms effective_size_iff
#print axioms effective_ge
#print axioms ray_shadow
#print axioms translation_bound

end CollatzConjecture.Ray29EffectiveSizeShadow
