import Mathlib

/-!
# Signed −1 clearances and the finite phase checks of n-52ec23940f / n-d871802d73

Inverse letters on `ℚ`: `D x = 2x` (`false`) and `I x = (2x − 1)/3` (`true`), applied left to right.
`clearance`: a word `w` of length `H ≥ 1` sends `−1/2^H` to `−1` exactly when
`w = D^H` or (`H ≥ 2` and `w = D^(H−2) I D`).
`fractional_L`, `fractional_L'`: the phase-wise minima of `2^a (2/3)^p` over `2^a < L`,
`3^p ∣ 2^δ − L·2^a` (resp. `L'`, `δ+1`). `r_residues`: the two `S'` reverse candidates miss the
`R` congruence mod 81. The 1..864 positive replay is the landed `Tripling303MinusSeventeenCutoff`
table and is not repeated here.
-/

namespace SignedClearance

def step (c : Bool) (x : ℚ) : ℚ := if c then (2 * x - 1) / 3 else 2 * x

def apply : List Bool → ℚ → ℚ
  | [], x => x
  | c :: w, x => apply w (step c x)

/-- Numerator bookkeeping: state `−n / (2^e 3^κ)`. -/
def g : List Bool → ℕ → ℕ → ℕ → ℕ × ℕ
  | [], _, n, κ => (n, κ)
  | false :: w, e, n, κ => g w (e - 1) n κ
  | true :: w, e, n, κ => g w (e - 1) (n + 2 ^ (e - 1) * 3 ^ κ) (κ + 1)

theorem apply_g (w : List Bool) : ∀ (e n κ : ℕ), w.length ≤ e →
    apply w (-(n : ℚ) / (2 ^ e * 3 ^ κ)) =
      -((g w e n κ).1 : ℚ) / (2 ^ (e - w.length) * 3 ^ (g w e n κ).2) := by
  induction w with
  | nil => intro e n κ _; simp [apply, g]
  | cons c w ih =>
    intro e n κ hl
    simp only [List.length_cons] at hl
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    cases c with
    | false =>
      have hx : step false (-(n : ℚ) / (2 ^ (e + 1) * 3 ^ κ)) = -(n : ℚ) / (2 ^ e * 3 ^ κ) := by
        simp only [step, Bool.false_eq_true, ite_false]; rw [pow_succ]; field_simp
      show apply w (step false _) = -((g w (e + 1 - 1) n κ).1 : ℚ) / _
      rw [hx, Nat.add_sub_cancel, ih e n κ (by omega)]
      simp [g]
    | true =>
      have hx : step true (-(n : ℚ) / (2 ^ (e + 1) * 3 ^ κ)) =
          -((n + 2 ^ e * 3 ^ κ : ℕ) : ℚ) / (2 ^ e * 3 ^ (κ + 1)) := by
        simp only [step, ite_true]; push_cast; rw [pow_succ, pow_succ]; field_simp; ring
      show apply w (step true _) = -((g w (e + 1 - 1) (n + 2 ^ (e + 1 - 1) * 3 ^ κ) (κ + 1)).1 : ℚ) / _
      rw [hx, Nat.add_sub_cancel, ih e _ (κ + 1) (by omega)]
      simp [g]

def shape (e : ℕ) (w : List Bool) : Prop :=
  w = List.replicate e false ∨ (2 ≤ e ∧ w = List.replicate (e - 2) false ++ [true, false])

theorem g_eq (w : List Bool) : ∀ (e n κ : ℕ), w.length = e → 1 ≤ e → n % 2 = 1 → 3 ^ κ ≤ n →
    ((g w e n κ).1 = 3 ^ (g w e n κ).2 ↔ n = 3 ^ κ ∧ shape e w) := by
  induction w with
  | nil => intro e n κ h1 h2; simp at h1; omega
  | cons c w ih =>
    intro e n κ hl he hodd hge
    simp only [List.length_cons] at hl
    subst hl
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · -- single letter
      rw [List.length_eq_zero_iff] at h0
      subst h0
      cases c with
      | false => simp [g, shape]
      | true =>
        constructor
        · intro h
          have h' : n + 3 ^ κ = 3 ^ κ * 3 := by simpa [g, pow_succ] using h
          have o3 : 3 ^ κ % 2 = 1 := by rw [Nat.pow_mod]; simp
          omega
        · rintro ⟨_, h | ⟨h, _⟩⟩
          · simp at h
          · simp at h
    · cases c with
      | false =>
        simp only [g, Nat.add_sub_cancel]
        rw [ih w.length n κ rfl hpos hodd hge]
        constructor
        · rintro ⟨hn, h | ⟨h2, h⟩⟩
          · exact ⟨hn, Or.inl (by rw [List.replicate_succ]; exact congrArg (List.cons false) h)⟩
          · refine ⟨hn, Or.inr ⟨by omega, ?_⟩⟩
            rw [show w.length + 1 - 2 = (w.length - 2) + 1 by omega, List.replicate_succ, List.cons_append]
            exact congrArg _ h
        · rintro ⟨hn, h | ⟨h2, h⟩⟩
          · rw [List.replicate_succ] at h
            exact ⟨hn, Or.inl (List.cons.inj h).2⟩
          · rcases Nat.lt_or_ge w.length 2 with hs | hs
            · exfalso
              have : w.length + 1 - 2 = 0 := by omega
              rw [this] at h
              simp at h
            · refine ⟨hn, Or.inr ⟨hs, ?_⟩⟩
              rw [show w.length + 1 - 2 = (w.length - 2) + 1 by omega, List.replicate_succ] at h
              exact (List.cons.inj h).2
      | true =>
        simp only [g, Nat.add_sub_cancel]
        have p2 : 2 ≤ 2 ^ w.length := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) hpos
        have ev : (2 ^ w.length * 3 ^ κ) % 2 = 0 := by
          obtain ⟨m, hm⟩ : ∃ m, w.length = m + 1 := ⟨w.length - 1, by omega⟩
          rw [hm, pow_succ]; simp [Nat.mul_mod, Nat.mul_assoc]
        have big : 3 ^ (κ + 1) ≤ n + 2 ^ w.length * 3 ^ κ := by
          rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (3 ^ κ) p2]
        rw [ih w.length _ (κ + 1) rfl hpos (by omega) big]
        constructor
        · rintro ⟨hn, hs⟩
          have h3 : 0 < 3 ^ κ := by positivity
          have hn' : n = 3 ^ κ ∧ 2 ^ w.length = 2 := by
            rw [pow_succ] at hn
            have : 2 ^ w.length * 3 ^ κ ≤ 2 * 3 ^ κ := by omega
            have l2 : 2 ^ w.length ≤ 2 := Nat.le_of_mul_le_mul_right this h3
            have e2 : 2 ^ w.length = 2 := le_antisymm l2 p2
            refine ⟨?_, e2⟩
            rw [e2] at hn; omega
          have wl : w.length = 1 := by
            have := hn'.2
            rcases Nat.lt_or_ge w.length 2 with h | h
            · omega
            · have : 2 ^ 2 ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) h
              omega
          refine ⟨hn'.1, Or.inr ⟨by omega, ?_⟩⟩
          rcases hs with h | ⟨h2, _⟩
          · rw [h, wl]; rfl
          · omega
        · rintro ⟨hn, h | ⟨h2, h⟩⟩
          · simp [List.replicate_succ] at h
          · rcases Nat.lt_or_ge w.length 2 with hs | hs
            · have wl : w.length = 1 := by omega
              rw [wl] at h
              simp at h
              rw [h] at wl ⊢
              refine ⟨?_, Or.inl rfl⟩
              simp at wl ⊢; rw [hn, pow_succ]; ring
            · exfalso
              rw [show w.length + 1 - 2 = (w.length - 2) + 1 by omega, List.replicate_succ] at h
              simp at h

/-- The classification of length-`H` signed clearances from `−1/2^H` to `−1`. -/
theorem clearance (H : ℕ) (hH : 1 ≤ H) (w : List Bool) (hw : w.length = H) :
    apply w (-1 / 2 ^ H) = -1 ↔
      (w = List.replicate H false ∨ (2 ≤ H ∧ w = List.replicate (H - 2) false ++ [true, false])) := by
  have e := apply_g w H 1 0 (by omega)
  simp only [Nat.cast_one, pow_zero, mul_one, hw, Nat.sub_self, one_mul] at e
  rw [show (-1 : ℚ) / 2 ^ H = -(1 : ℚ) / 2 ^ H by ring, e]
  have key := g_eq w H 1 0 hw hH (by norm_num) (by norm_num)
  simp only [pow_zero, true_and] at key
  show _ ↔ shape H w
  rw [← key]
  constructor
  · intro h
    have h3 : (0 : ℚ) < 3 ^ (g w H 1 0).2 := by positivity
    field_simp at h
    exact_mod_cast (neg_inj.mp h)
  · intro h
    rw [h]; push_cast
    have h3 : (3 : ℚ) ^ (g w H 1 0).2 ≠ 0 := by positivity
    field_simp

/-! ## Finite phase checks -/

/-- `L`, `L'` and `δ` by phase `r < 11`. -/
def Ls : List ℤ := [12,25,37,55,17,28,61,91,41,68,23]
def Ls' : List ℤ := [14,27,39,57,18,30,63,93,42,69,24]
def δs : List ℕ := [1,1,1,1,0,1,1,1,0,0,0]
/-- The phase minima `num/den` of `2^a (2/3)^p` for the `L` test. -/
def mins : List (ℕ × ℕ) := [(1,1),(1,1),(8,9),(16,27),(1,1),(16,27),(1,1),(8,9),(32,81),(16,27),(8,9)]

theorem L'_def : ∀ r : Fin 11, Ls'.getD r 0 = Ls.getD r 0 + 2 ^ δs.getD r 0 := by decide

private theorem three_pow_small {p : ℕ} {N : ℤ} (hN : N ≠ 0) (hb : |N| < 3 ^ 9)
    (h : (3 : ℤ) ^ p ∣ N) : p < 9 := by
  by_contra hp
  push Not at hp
  have := Int.le_of_dvd (abs_pos.mpr hN) ((dvd_abs _ _).mpr h)
  have : (3 : ℤ) ^ 9 ≤ 3 ^ p := pow_le_pow_right₀ (by norm_num) hp
  linarith

private theorem tableL : ∀ r : Fin 11, ∀ a : Fin 7, ∀ p : Fin 9,
    (2 : ℤ) ^ (a : ℕ) < Ls.getD r 0 →
    (3 : ℤ) ^ (p : ℕ) ∣ 2 ^ δs.getD r 0 - Ls.getD r 0 * 2 ^ (a : ℕ) →
    (mins.getD r (0,0)).1 * 3 ^ (p : ℕ) ≤ (mins.getD r (0,0)).2 * 2 ^ (a : ℕ) * 2 ^ (p : ℕ) := by
  decide

/-- The small-`a` minimum test for `L`: on every phase, every admissible `a, p` has
`2^a (2/3)^p ≥ num/den`, with the phase minima `(1,1,8/9,16/27,1,16/27,1,8/9,32/81,16/27,8/9)`. -/
theorem fractional_L (r : Fin 11) (a p : ℕ) (ha : (2 : ℤ) ^ a < Ls.getD r 0)
    (hp : (3 : ℤ) ^ p ∣ 2 ^ δs.getD r 0 - Ls.getD r 0 * 2 ^ a) :
    (mins.getD r (0,0)).1 * 3 ^ p ≤ (mins.getD r (0,0)).2 * 2 ^ a * 2 ^ p := by
  have a7 : a < 7 := by
    by_contra h; push Not at h
    have : (2 : ℤ) ^ 7 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
    have : Ls.getD r 0 ≤ 91 := by fin_cases r <;> decide
    linarith
  have nz : 2 ^ δs.getD r 0 - Ls.getD r 0 * 2 ^ a ≠ 0 := by
    interval_cases a <;> fin_cases r <;> decide
  have bd : |2 ^ δs.getD r 0 - Ls.getD r 0 * 2 ^ a| < 3 ^ 9 := by
    interval_cases a <;> fin_cases r <;> decide
  have p9 := three_pow_small nz bd hp
  exact tableL r ⟨a, a7⟩ ⟨p, p9⟩ ha hp

private theorem tableL' : ∀ r : Fin 11, ∀ a : Fin 7, ∀ p : Fin 9,
    (2 : ℤ) ^ (a : ℕ) < Ls'.getD r 0 →
    (3 : ℤ) ^ (p : ℕ) ∣ 2 ^ (δs.getD r 0 + 1) - Ls'.getD r 0 * 2 ^ (a : ℕ) →
    3 ^ (p : ℕ) ≤ 2 ^ (a : ℕ) * 2 ^ (p : ℕ) := by
  decide

/-- The small-`a` test for `L'` at `δ + 1`: every admissible `a, p` has `2^a (2/3)^p ≥ 1`. -/
theorem fractional_L' (r : Fin 11) (a p : ℕ) (ha : (2 : ℤ) ^ a < Ls'.getD r 0)
    (hp : (3 : ℤ) ^ p ∣ 2 ^ (δs.getD r 0 + 1) - Ls'.getD r 0 * 2 ^ a) :
    3 ^ p ≤ 2 ^ a * 2 ^ p := by
  have a7 : a < 7 := by
    by_contra h; push Not at h
    have : (2 : ℤ) ^ 7 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) h
    have : Ls'.getD r 0 ≤ 93 := by fin_cases r <;> decide
    linarith
  have nz : 2 ^ (δs.getD r 0 + 1) - Ls'.getD r 0 * 2 ^ a ≠ 0 := by
    interval_cases a <;> fin_cases r <;> decide
  have bd : |2 ^ (δs.getD r 0 + 1) - Ls'.getD r 0 * 2 ^ a| < 3 ^ 9 := by
    interval_cases a <;> fin_cases r <;> decide
  have p9 := three_pow_small nz bd hp
  exact tableL' r ⟨a, a7⟩ ⟨p, p9⟩ ha hp

/-- The two `S'` reverse candidates `(r,a,p) = (0,0,0), (0,1,1)` miss the `R` congruence:
`(N'(a)/3^p)·2^p ≡ 71, 65 (mod 81)` while `9·2^(δ+1) ≡ 36`. -/
theorem r_residues :
    ((2 ^ (δs.getD 0 0 + 1) - Ls'.getD 0 0 * 2 ^ 0) / 3 ^ 0 * 2 ^ 0) % 81 = 71 ∧
    ((2 ^ (δs.getD 0 0 + 1) - Ls'.getD 0 0 * 2 ^ 1) / 3 ^ 1 * 2 ^ 1) % 81 = 65 ∧
    (9 * 2 ^ (δs.getD 0 0 + 1) : ℤ) % 81 = 36 := by
  decide

#print axioms clearance
#print axioms fractional_L
#print axioms fractional_L'
#print axioms r_residues

end SignedClearance
