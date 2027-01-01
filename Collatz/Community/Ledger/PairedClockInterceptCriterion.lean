import Collatz.Ledger.MixedResiduesMore

/-! Exact two-word paired-clock intercept criterion (`lean-cd24c87a9622`, `n-7e8cf48b6a`,
`n-5e729b4026`).

A parity word is `w : ℕ → Bool` (`true` = odd input). Its intercept and odd count along the first
`j` letters are `K w 0 = 0`, `K w (j+1) = K w j` for an even letter and `3 K w j + 2^j` for an odd
one. `Follows w x j` says the first `j` shortcut inputs of `x` have the parities of `w`.
* `trace`: `Follows w x j → 2^j T^j x = 3^o x + K w j`.
* `class_iff`: `Follows w x j ↔ 2^j ∣ 3^o x + K w j`, i.e. the input class of every word is
  exactly `x ≡ -K(w)·3^(-o) mod 2^j`.
* `reach_iff`: `x` follows `w` and lands at `y` iff `3^o x + K w j = 2^j y`.
* `crossed_iff`: for `3^a c = 2^s C + b`, `2^p ∣ C`, the contacts `c → C/2^p` (word `wp`, length
  `s+p`, `a` odds) and `9c-1 → 9C-1` (word `wo`, length `s`, `a` odds) hold iff
  `b = -K(wp)` and `K(wo) - 9K(wp) = 3^a - 2^s`.
* `straight_iff`: `9c-1 → C/2^p` (`a-2` odds) and `c → 9C-1` (`a+2` odds) hold iff
  `b = 3^(a-2) - K(wp)` and `K(wo) - 9K(wp) = -3^a - 2^s` (stated with `a = a'+2`).
Both are exact pointwise. Pricing, unit eligibility and `3^a ∣ 2^s C + b` on a chart are not
treated here. -/

namespace CollatzConjecture.PairedClockInterceptCriterion
open Function

local notation "T" => shortcutStep

def K (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if w j then 3 * K w j + 2 ^ j else K w j

def odds (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if w j then odds w j + 1 else odds w j

def Follows (w : ℕ → Bool) (x j : ℕ) : Prop := ∀ i < j, (T^[i] x % 2 = 1 ↔ w i = true)

lemma two_mul_step (x : ℕ) : 2 * T x = if x % 2 = 1 then 3 * x + 1 else x := by
  show 2 * (if Even x then x / 2 else (3 * x + 1) / 2) = _
  by_cases hx : Even x
  · rw [if_pos hx, if_neg (by rw [← Nat.odd_iff, ← Nat.not_even_iff_odd]; exact not_not.mpr hx)]
    obtain ⟨r, hr⟩ := hx; omega
  · rw [if_neg hx, if_pos (Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hx))]
    have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hx); omega

lemma follows_succ {w x j} : Follows w x (j + 1) ↔ Follows w x j ∧ (T^[j] x % 2 = 1 ↔ w j = true) :=
  ⟨fun h => ⟨fun i hi => h i (by omega), h j (by omega)⟩,
   fun ⟨h, hj⟩ i hi => by rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl; exacts [h i hi, hj]⟩

theorem trace {w x j} (h : Follows w x j) : 2 ^ j * T^[j] x = 3 ^ odds w j * x + K w j := by
  induction j with
  | zero => simp [K, odds]
  | succ j ih =>
    obtain ⟨hf, hj⟩ := follows_succ.mp h
    have e := ih hf
    rw [iterate_succ_apply', pow_succ, mul_assoc, two_mul_step]
    simp only [K, odds]
    by_cases hw : w j = true
    · rw [if_pos (hj.mpr hw), if_pos hw, if_pos hw, pow_succ]
      calc 2 ^ j * (3 * T^[j] x + 1) = 3 * (2 ^ j * T^[j] x) + 2 ^ j := by ring
        _ = _ := by rw [e]; ring
    · rw [if_neg (fun h' => hw (hj.mp h')), if_neg hw, if_neg hw, e]

theorem class_iff {w x j} : Follows w x j ↔ 2 ^ j ∣ 3 ^ odds w j * x + K w j := by
  induction j with
  | zero => simp [Follows]
  | succ j ih =>
    rw [follows_succ, ih]
    have key : ∀ m, (2 ^ (j + 1) ∣ 2 ^ j * m ↔ 2 ∣ m) := fun m => by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    by_cases hw : w j = true
    · have hQ : 3 ^ odds w (j + 1) * x + K w (j + 1) = 3 * (3 ^ odds w j * x + K w j) + 2 ^ j := by
        simp only [K, odds, hw, ite_true]; ring
      rw [hQ]
      constructor
      · rintro ⟨hd, hj⟩
        rw [← trace (ih.mpr hd), show 3 * (2 ^ j * T^[j] x) + 2 ^ j = 2 ^ j * (3 * T^[j] x + 1) by ring,
          key]
        have := hj.mpr hw; omega
      · intro hd
        have hd' : 2 ^ j ∣ 3 ^ odds w j * x + K w j := by
          have h1 : 2 ^ j ∣ 3 * (3 ^ odds w j * x + K w j) + 2 ^ j :=
            dvd_trans (pow_dvd_pow 2 (Nat.le_succ j)) hd
          have h2 : 2 ^ j ∣ 3 * (3 ^ odds w j * x + K w j) := (Nat.dvd_add_left (dvd_refl _)).mp h1
          exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_left _ (by norm_num)) h2
        refine ⟨hd', ?_⟩
        rw [← trace (ih.mpr hd'), show 3 * (2 ^ j * T^[j] x) + 2 ^ j = 2 ^ j * (3 * T^[j] x + 1) by ring,
          key] at hd
        simp only [hw, iff_true]; omega
    · have hQ : 3 ^ odds w (j + 1) * x + K w (j + 1) = 3 ^ odds w j * x + K w j := by
        simp only [K, odds, hw, Bool.false_eq_true, ite_false]
      rw [hQ]
      constructor
      · rintro ⟨hd, hj⟩
        rw [← trace (ih.mpr hd), key]
        have : T^[j] x % 2 ≠ 1 := fun h' => hw (hj.mp h'); omega
      · intro hd
        have hd' : 2 ^ j ∣ 3 ^ odds w j * x + K w j := dvd_trans (pow_dvd_pow 2 (Nat.le_succ j)) hd
        refine ⟨hd', ?_⟩
        rw [← trace (ih.mpr hd'), key] at hd
        have hd2 : 2 ∣ T^[j] x := hd
        exact ⟨fun h' => by omega, fun h' => absurd h' hw⟩

theorem reach_iff {w x j y} : (Follows w x j ∧ T^[j] x = y) ↔ 3 ^ odds w j * x + K w j = 2 ^ j * y := by
  constructor
  · rintro ⟨h, rfl⟩; exact (trace h).symm
  · intro e
    have h : Follows w x j := class_iff.mpr ⟨y, e⟩
    have t := trace h
    rw [e] at t
    exact ⟨h, Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ j by positivity) t⟩

/-- Crossed orientation: `c → C/2^p` and `9c-1 → 9C-1`, both with `a` odd inputs. -/
theorem crossed_iff {wp wo : ℕ → Bool} {a s p c C : ℕ} {b : ℤ} (hc : 0 < c) (hC : 0 < C)
    (hp : 2 ^ p ∣ C) (hap : odds wp (s + p) = a) (hao : odds wo s = a)
    (hb : (3 : ℤ) ^ a * c = 2 ^ s * C + b) :
    ((Follows wp c (s + p) ∧ T^[s + p] c = C / 2 ^ p) ∧
        (Follows wo (9 * c - 1) s ∧ T^[s] (9 * c - 1) = 9 * C - 1)) ↔
      (b = -(K wp (s + p) : ℤ) ∧ (K wo s : ℤ) - 9 * K wp (s + p) = 3 ^ a - 2 ^ s) := by
  rw [reach_iff, reach_iff, hap, hao]
  obtain ⟨D, rfl⟩ := hp
  rw [Nat.mul_div_cancel_left D (by positivity)]
  have hN : 9 * c - 1 + 1 = 9 * c := by omega
  have hM : 9 * (2 ^ p * D) - 1 + 1 = 9 * (2 ^ p * D) := by omega
  generalize 9 * c - 1 = N at hN ⊢
  generalize 9 * (2 ^ p * D) - 1 = M at hM ⊢
  have hN' : (N : ℤ) + 1 = 9 * c := by exact_mod_cast hN
  have hM' : (M : ℤ) + 1 = 9 * (2 ^ p * D) := by exact_mod_cast hM
  push_cast at hb
  constructor
  · rintro ⟨e1, e2⟩
    have e1' : (3 : ℤ) ^ a * c + K wp (s + p) = 2 ^ (s + p) * D := by exact_mod_cast e1
    have e2' : (3 : ℤ) ^ a * N + K wo s = 2 ^ s * M := by exact_mod_cast e2
    exact ⟨by linear_combination e1' - hb,
      by linear_combination e2' - 3 ^ a * hN' + 2 ^ s * hM' - 9 * e1'⟩
  · rintro ⟨hb1, hk⟩
    constructor
    · exact_mod_cast (show (3 : ℤ) ^ a * c + K wp (s + p) = 2 ^ (s + p) * D by
        linear_combination hb + hb1)
    · exact_mod_cast (show (3 : ℤ) ^ a * N + K wo s = 2 ^ s * M by
        linear_combination 3 ^ a * hN' - 2 ^ s * hM' + 9 * hb + 9 * hb1 + hk)

/-- Straight orientation (`a = a' + 2`): `9c-1 → C/2^p` with `a'` odds and `c → 9C-1` with
`a' + 4` odds. -/
theorem straight_iff {wp wo : ℕ → Bool} {a' s p c C : ℕ} {b : ℤ} (hc : 0 < c) (hC : 0 < C)
    (hp : 2 ^ p ∣ C) (hap : odds wp (s + p) = a') (hao : odds wo s = a' + 4)
    (hb : (3 : ℤ) ^ (a' + 2) * c = 2 ^ s * C + b) :
    ((Follows wp (9 * c - 1) (s + p) ∧ T^[s + p] (9 * c - 1) = C / 2 ^ p) ∧
        (Follows wo c s ∧ T^[s] c = 9 * C - 1)) ↔
      (b = 3 ^ a' - (K wp (s + p) : ℤ) ∧
        (K wo s : ℤ) - 9 * K wp (s + p) = -3 ^ (a' + 2) - 2 ^ s) := by
  rw [reach_iff, reach_iff, hap, hao]
  obtain ⟨D, rfl⟩ := hp
  rw [Nat.mul_div_cancel_left D (by positivity)]
  have hN : 9 * c - 1 + 1 = 9 * c := by omega
  have hM : 9 * (2 ^ p * D) - 1 + 1 = 9 * (2 ^ p * D) := by omega
  generalize 9 * c - 1 = N at hN ⊢
  generalize 9 * (2 ^ p * D) - 1 = M at hM ⊢
  have hN' : (N : ℤ) + 1 = 9 * c := by exact_mod_cast hN
  have hM' : (M : ℤ) + 1 = 9 * (2 ^ p * D) := by exact_mod_cast hM
  push_cast at hb
  constructor
  · rintro ⟨e1, e2⟩
    have e1' : (3 : ℤ) ^ a' * N + K wp (s + p) = 2 ^ (s + p) * D := by exact_mod_cast e1
    have e2' : (3 : ℤ) ^ (a' + 4) * c + K wo s = 2 ^ s * M := by exact_mod_cast e2
    exact ⟨by linear_combination e1' - 3 ^ a' * hN' - hb,
      by linear_combination e2' + 2 ^ s * hM' - 9 * e1' + 9 * 3 ^ a' * hN'⟩
  · rintro ⟨hb1, hk⟩
    constructor
    · exact_mod_cast (show (3 : ℤ) ^ a' * N + K wp (s + p) = 2 ^ (s + p) * D by
        linear_combination 3 ^ a' * hN' + hb + hb1)
    · exact_mod_cast (show (3 : ℤ) ^ (a' + 4) * c + K wo s = 2 ^ s * M by
        linear_combination 9 * hb - 2 ^ s * hM' + 9 * hb1 + hk)

end CollatzConjecture.PairedClockInterceptCriterion
