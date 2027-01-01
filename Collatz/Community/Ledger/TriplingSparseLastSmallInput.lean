import Mathlib
import Collatz.Community.Ledger.TriplingSparseForwardCutoff

/-!
# The 1024-input last-small-input sieve and the sharpened cutoffs 218 / 216 (n-867cc65b8a)

Inverse words act by `inverse` (`false` = D : x ↦ 2x, `true` = I : x ↦ (2x-1)/3) from
`TriplingSparseInverseWords`; the I-input magnitudes are `ins` from `TriplingSparseForwardCutoff`.

* `F a = a/2` (a even), `(3a-1)/2` (a odd) is the deterministic forward magnitude map.
* `census_le`: every `a ≤ 1024`, `a ≡ 1 mod 3`, `a ≥ 4` whose `F`-orbit first hits `1` at a time
  `r < 347` satisfies `8(2a+1)3^u ≤ 9·2^(r+1)`, `u` = odd steps before the hit (kernel census).
  `hit_count`: exactly 115 such `a` hit `1` within 347 steps. `census_lt`: strict for `a ≠ 4`;
  `census_eq_four`: equality at `a = 4, r = 2, u = 0`.
* `telescope`: exact loss product identity `P · 2^|w| · (-x) = 3^(odds w) · (-(inverse w x))`.
* `loss_bound` / `loss_le`: on an integral D-first signed path from `-1` of length `≤ 347`
  the loss product is `≤ (9/8)(2049/2048)^(odds w)`, hence `≤ 576/457 < 1.261` if `odds w ≤ 220`.
  No distinctness hypothesis on the I-inputs is needed.
* `end_positive_sharp`: `y + 1 > 576/457` then forces end ratio `> 1` and `inverse w y > 0`.
* `delta_nat` / `delta_rat`: `Δ = 3^ℓ/2^(ℓ+127-j) > 576/457` for `j ≤ 1`, `ℓ + 2j ≥ 218`
  (i.e. `(0, ℓ ≥ 218)`, `(1, ℓ ≥ 216)`); `delta_decimals`; `delta_below_one`: `Δ < 1` at
  `(0,217)` and `(1,215)` (negative starting shadow one clock below).
-/

set_option exponentiation.threshold 4000

namespace CollatzConjecture.TriplingSparseLastSmallInput

open CollatzConjecture.TriplingSparseInverseWords
open CollatzConjecture.TriplingSparseForwardCutoff

/-! ## Forward magnitude map and the census -/

/-- The forward magnitude map on signed integral intercepts. -/
def F (a : ℕ) : ℕ := if a % 2 = 0 then a / 2 else (3 * a - 1) / 2

theorem F_one : F 1 = 1 := by decide

theorem iterate_F_one (n : ℕ) : F^[n] 1 = 1 := Function.iterate_fixed F_one n

/-- Number of odd steps among the first `k` steps of the `F`-orbit of `a`. -/
def oddc : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, k + 1 => a % 2 + oddc (F a) k

/-- Walk the `F`-orbit with fuel; at the first hit of `1` test `P r u`. -/
def go (P : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, x, r, u => if x = 1 then P r u else go P f (F x) (r + 1) (u + x % 2)

theorem go_spec (P : ℕ → ℕ → Bool) (f : ℕ) : ∀ x r u, go P f x r u = true →
    ∀ k, k < f → F^[k] x = 1 → (∀ i, i < k → F^[i] x ≠ 1) →
      P (r + k) (u + oddc x k) = true := by
  induction f with
  | zero => intro x r u _ k hk; omega
  | succ f ih =>
    intro x r u h k hk hit first
    by_cases hx : x = 1
    · have hk0 : k = 0 := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · exact h0
        · exact (first 0 h0 (by simpa using hx)).elim
      subst hk0
      simp only [go, hx, ite_true] at h
      simpa [oddc] using h
    · simp only [go, hx, ite_false] at h
      rcases k with _ | k'
      · exact (hx (by simpa using hit)).elim
      · rw [Function.iterate_succ_apply] at hit
        have first' : ∀ i, i < k' → F^[i] (F x) ≠ 1 := by
          intro i hi
          rw [← Function.iterate_succ_apply]
          exact first (i + 1) (by omega)
        have := ih (F x) (r + 1) (u + x % 2) h k' (by omega) hit first'
        have e1 : r + 1 + k' = r + (k' + 1) := by omega
        have e2 : u + x % 2 + oddc (F x) k' = u + oddc x (k' + 1) := by
          simp only [oddc]; omega
        rw [e1, e2] at this
        exact this

def ineqP (a r u : ℕ) : Bool := decide (8 * (2 * a + 1) * 3 ^ u ≤ 9 * 2 ^ (r + 1))
def strictP (a r u : ℕ) : Bool := decide (8 * (2 * a + 1) * 3 ^ u < 9 * 2 ^ (r + 1))

def censusOK : Bool :=
  (List.range 1025).all fun a => (a % 3 != 1) || decide (a < 4) || go (ineqP a) 347 a 0 0

def censusStrict : Bool :=
  (List.range 1025).all fun a => (a % 3 != 1) || decide (a < 5) || go (strictP a) 347 a 0 0

theorem censusOK_eq : censusOK = true := by decide +kernel

theorem censusStrict_eq : censusStrict = true := by decide +kernel

/-- Fuel-bounded hit test. -/
def hitB : ℕ → ℕ → Bool
  | 0, x => x == 1
  | f + 1, x => x == 1 || hitB f (F x)

/-- Exactly 115 inputs `a ≤ 1024`, `a ≡ 1 mod 3`, `a ≥ 4` reach `1` within 347 steps. -/
theorem hit_count :
    ((List.range 1025).filter fun a => a % 3 == 1 && decide (4 ≤ a) && hitB 347 a).length
      = 115 := by decide +kernel

theorem census_le (a r : ℕ) (ha3 : a % 3 = 1) (ha4 : 4 ≤ a) (ha : a ≤ 1024) (hr : r < 347)
    (hit : F^[r] a = 1) (first : ∀ i, i < r → F^[i] a ≠ 1) :
    8 * (2 * a + 1) * 3 ^ (oddc a r) ≤ 9 * 2 ^ (r + 1) := by
  have h := censusOK_eq
  simp only [censusOK, List.all_eq_true, List.mem_range] at h
  have h1 := h a (by omega)
  have hg : go (ineqP a) 347 a 0 0 = true := by
    have : ¬ a < 4 := by omega
    simpa [ha3, this] using h1
  have := go_spec (ineqP a) 347 a 0 0 hg r hr hit first
  simpa [ineqP] using this

theorem census_lt (a r : ℕ) (ha3 : a % 3 = 1) (ha5 : 5 ≤ a) (ha : a ≤ 1024) (hr : r < 347)
    (hit : F^[r] a = 1) (first : ∀ i, i < r → F^[i] a ≠ 1) :
    8 * (2 * a + 1) * 3 ^ (oddc a r) < 9 * 2 ^ (r + 1) := by
  have h := censusStrict_eq
  simp only [censusStrict, List.all_eq_true, List.mem_range] at h
  have h1 := h a (by omega)
  have hg : go (strictP a) 347 a 0 0 = true := by
    have : ¬ a < 5 := by omega
    simpa [ha3, this] using h1
  have := go_spec (strictP a) 347 a 0 0 hg r hr hit first
  simpa [strictP] using this

theorem census_eq_four :
    F^[2] 4 = 1 ∧ F^[1] 4 ≠ 1 ∧ oddc 4 2 = 0 ∧ 8 * (2 * 4 + 1) * 3 ^ 0 = 9 * 2 ^ (2 + 1) := by
  decide

/-! ## Integrality along signed paths -/

theorem scaled_int (w : List Bool) (x : ℚ) (hx : ∃ z0 : ℤ, x = z0) :
    ∃ m : ℤ, (3:ℚ) ^ (odds w) * inverse w x = m := by
  obtain ⟨z0, rfl⟩ := hx
  induction w with
  | nil => exact ⟨z0, by simp [odds, inverse]⟩
  | cons b w ih =>
    obtain ⟨m, hm⟩ := ih
    cases b
    · refine ⟨2 * m, ?_⟩
      simp only [odds, inverse]
      push_cast
      rw [← hm]; ring
    · refine ⟨2 * m - 3 ^ (odds w), ?_⟩
      simp only [odds, inverse]
      push_cast
      rw [← hm]; ring

theorem int_of_two_three (y : ℚ) (k : ℕ) (h3 : ∃ m : ℤ, (3:ℚ) ^ k * y = m)
    (h2 : ∃ n : ℤ, 2 * y = n) : ∃ z : ℤ, y = z := by
  obtain ⟨m, hm⟩ := h3
  obtain ⟨n, hn⟩ := h2
  obtain ⟨q, hq⟩ : Odd (3 ^ k) := Odd.pow (by norm_num)
  have hq' : (3:ℚ) ^ k = 2 * q + 1 := by exact_mod_cast hq
  refine ⟨m - q * n, ?_⟩
  push_cast
  rw [← hm, ← hn, hq']
  ring

theorem step_int (b : Bool) (v : List Bool) (x : ℚ) (hx : ∃ z0 : ℤ, x = z0)
    (h : ∃ z : ℤ, inverse (b :: v) x = z) : ∃ z : ℤ, inverse v x = z := by
  obtain ⟨z, hz⟩ := h
  apply int_of_two_three _ (odds v) (scaled_int v x hx)
  cases b
  · exact ⟨z, by simpa [inverse] using hz⟩
  · refine ⟨3 * z + 1, ?_⟩
    simp only [inverse] at hz
    push_cast
    linarith

theorem inverse_append (s t : List Bool) (x : ℚ) :
    inverse (s ++ t) x = inverse s (inverse t x) := by
  induction s with
  | nil => rfl
  | cons b s ih => cases b <;> simp [inverse, ih]

/-- Reversing an integral signed path is the forward magnitude map `F`. -/
theorem path_F (v : List Bool) : ∀ (a b : ℕ), 1 ≤ b →
    inverse v (-(b:ℚ)) = -(a:ℚ) → F^[v.length] a = b ∧ oddc a v.length = odds v := by
  induction v with
  | nil =>
    intro a b _ h
    simp only [inverse, neg_inj, Nat.cast_inj] at h
    subst h
    simp [oddc, odds]
  | cons c v ih =>
    intro a b hb h
    have hxint : ∃ z0 : ℤ, (-(b:ℚ)) = z0 := ⟨-(b:ℤ), by push_cast; ring⟩
    obtain ⟨z, hz⟩ := step_int c v (-(b:ℚ)) hxint ⟨-(a:ℤ), by rw [h]; push_cast; ring⟩
    have hneg := inverse_neg v (-(b:ℚ)) (by
      have : (1:ℚ) ≤ b := by exact_mod_cast hb
      linarith)
    rw [hz] at hneg
    have zneg : z < 0 := by exact_mod_cast hneg
    set a' : ℕ := (-z).toNat with ha'
    have ha'z : (a' : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hy : inverse v (-(b:ℚ)) = -(a':ℚ) := by
      rw [hz]
      have : ((a':ℤ):ℚ) = ((-z : ℤ) : ℚ) := by rw [ha'z]
      push_cast at this
      linarith
    obtain ⟨i1, i2⟩ := ih a' b hb hy
    have hFa : F a = a' ∧ a % 2 = (if c then 1 else 0) := by
      cases c
      · simp only [inverse] at h
        rw [hy] at h
        have : (a:ℚ) = 2 * a' := by linarith
        have : a = 2 * a' := by exact_mod_cast this
        subst this
        constructor
        · simp only [F]; split_ifs <;> omega
        · simp
      · simp only [inverse] at h
        rw [hy] at h
        have : (3 * a : ℚ) = 2 * a' + 1 := by linarith
        have : 3 * a = 2 * a' + 1 := by exact_mod_cast this
        constructor
        · simp only [F]; split_ifs <;> omega
        · simp; omega
    obtain ⟨f1, f2⟩ := hFa
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Function.iterate_succ_apply, f1, i1]
    · rw [List.length_cons]
      simp only [oddc]
      rw [f1, i2, f2]
      cases c <;> simp [odds] <;> omega

/-- A D-first integral path from `-1` reverses to the first hit of `1` under `F`. -/
theorem path_first (s : List Bool) (a : ℕ) (h : inverse (s ++ [false]) (-1) = -(a:ℚ)) :
    F^[(s ++ [false]).length] a = 1 ∧ (∀ i, i < (s ++ [false]).length → F^[i] a ≠ 1) ∧
      oddc a (s ++ [false]).length = odds (s ++ [false]) := by
  obtain ⟨h1, h2⟩ := path_F (s ++ [false]) a 1 le_rfl (by simpa using h)
  refine ⟨h1, ?_, h2⟩
  have hs : inverse s (-((2:ℕ):ℚ)) = -(a:ℚ) := by
    rw [inverse_append] at h
    have e : inverse [false] (-1) = -((2:ℕ):ℚ) := by simp [inverse]
    rw [e] at h
    exact h
  obtain ⟨g1, _⟩ := path_F s a 2 (by norm_num) hs
  intro i hi heq
  have hlen : (s ++ [false]).length = s.length + 1 := by simp
  have key : F^[s.length] a = F^[s.length - i] (F^[i] a) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  rw [heq, iterate_F_one, g1] at key
  omega

/-! ## The telescope and the sharpened loss bound -/

/-- The loss product of an inverse word started at `x`. -/
def prodLoss (w : List Bool) (x : ℚ) : ℚ := ((ins w x).map (fun a => 1 + 1 / (2 * a))).prod

/-- Exact telescope of the loss product. -/
theorem telescope (w : List Bool) (x : ℚ) (hx : x < 0) :
    prodLoss w x * (2 ^ w.length * (-x)) = 3 ^ (odds w) * (-(inverse w x)) := by
  induction w with
  | nil => simp [prodLoss, ins, inverse, odds]
  | cons b w ih =>
    have n := inverse_neg w x hx
    have hI : inverse w x ≠ 0 := by linarith
    cases b
    · have e1 : prodLoss (false :: w) x = prodLoss w x := by simp [prodLoss, ins]
      rw [e1, List.length_cons, pow_succ]
      simp only [odds, inverse]
      linear_combination 2 * ih
    · have e1 : prodLoss (true :: w) x = (1 + 1 / (2 * (-(inverse w x)))) * prodLoss w x := by
        simp [prodLoss, ins]
      rw [e1, List.length_cons, pow_succ]
      simp only [odds, inverse]
      calc (1 + 1 / (2 * -inverse w x)) * prodLoss w x * (2 ^ w.length * 2 * -x)
          = (1 + 1 / (2 * -inverse w x)) * 2 * (prodLoss w x * (2 ^ w.length * -x)) := by ring
        _ = (1 + 1 / (2 * -inverse w x)) * 2 * (3 ^ odds w * -inverse w x) := by rw [ih]
        _ = 3 ^ (odds w + 1) * -((2 * inverse w x - 1) / 3) := by
          field_simp
          ring

/-- On an integral D-first path from `-1` of length `≤ 347`, the loss product is at most
`(9/8)(2049/2048)^(odds w)`. -/
theorem loss_bound (w : List Bool) (hD : ∃ s, w = s ++ [false])
    (hint : ∃ z : ℤ, inverse w (-1) = z) (hlen : w.length ≤ 347) :
    prodLoss w (-1) ≤ 9 / 8 * (2049 / 2048) ^ (odds w) := by
  induction w with
  | nil =>
    obtain ⟨s, hs⟩ := hD
    simp at hs
  | cons b v ih =>
    obtain ⟨s, hs⟩ := hD
    rcases s with _ | ⟨c, s'⟩
    · simp only [List.nil_append, List.cons.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      norm_num [prodLoss, ins, odds]
    · simp only [List.cons_append, List.cons.injEq] at hs
      obtain ⟨hb, hv⟩ := hs
      subst hv
      subst hb
      have m1 : ∃ z0 : ℤ, (-1 : ℚ) = z0 := ⟨-1, by simp⟩
      have hintv := step_int b (s' ++ [false]) (-1) m1 hint
      have hlenv : (s' ++ [false]).length ≤ 347 := by
        simp only [List.length_cons] at hlen; omega
      have ihv := ih ⟨s', rfl⟩ hintv hlenv
      cases b
      · have e1 : prodLoss (false :: (s' ++ [false])) (-1) = prodLoss (s' ++ [false]) (-1) := by
          simp [prodLoss, ins]
        rw [e1]
        simpa [odds] using ihv
      · obtain ⟨z, hz⟩ := hintv
        have hneg := inverse_neg (s' ++ [false]) (-1) (by norm_num)
        rw [hz] at hneg
        have zneg : z < 0 := by exact_mod_cast hneg
        obtain ⟨a, haz⟩ : ∃ a : ℕ, (a : ℤ) = -z := ⟨(-z).toNat, Int.toNat_of_nonneg (by omega)⟩
        have hy : inverse (s' ++ [false]) (-1) = -(a:ℚ) := by
          rw [hz]
          have : ((a:ℤ):ℚ) = ((-z : ℤ) : ℚ) := by rw [haz]
          push_cast at this
          linarith
        have a1 : 1 ≤ a := by omega
        obtain ⟨p1, p2, p3⟩ := path_first s' a hy
        have ane1 : a ≠ 1 := by
          have := p2 0 (by simp)
          simpa using this
        obtain ⟨z', hz'⟩ := hint
        simp only [inverse] at hz'
        rw [hy] at hz'
        have q3 : (3 * z' : ℚ) = -2 * a - 1 := by linarith
        have q3z : 3 * z' = -2 * (a:ℤ) - 1 := by exact_mod_cast q3
        have a3 : a % 3 = 1 := by omega
        have a4 : 4 ≤ a := by omega
        have e1 : prodLoss (true :: (s' ++ [false])) (-1)
            = (1 + 1 / (2 * (a:ℚ))) * prodLoss (s' ++ [false]) (-1) := by
          simp [prodLoss, ins, hy]
        rw [e1]
        have tele := telescope (s' ++ [false]) (-1) (by norm_num)
        rw [hy] at tele
        simp only [neg_neg, mul_one] at tele
        have aq : (1:ℚ) ≤ a := by exact_mod_cast a1
        have Ppos : 0 ≤ prodLoss (s' ++ [false]) (-1) := by
          have h2 : (0:ℚ) < 2 ^ (s' ++ [false]).length := by positivity
          have h3 : (0:ℚ) ≤ 3 ^ odds (s' ++ [false]) * a := by positivity
          rw [← tele] at h3
          by_contra hc
          push_neg at hc
          nlinarith
        have c1 : (1:ℚ) ≤ (2049 / 2048) ^ (odds (s' ++ [false])) := one_le_pow₀ (by norm_num)
        simp only [odds]
        rw [pow_succ]
        by_cases hsmall : a ≤ 1024
        · have hlt : (s' ++ [false]).length < 347 := by
            simp only [List.length_cons] at hlen; omega
          have cen := census_le a (s' ++ [false]).length a3 a4 hsmall hlt p1 p2
          rw [p3] at cen
          have cenq : (8 * (2 * a + 1) * 3 ^ (odds (s' ++ [false])) : ℚ)
              ≤ 9 * 2 ^ ((s' ++ [false]).length + 1) := by
            exact_mod_cast cen
          have hP : prodLoss (s' ++ [false]) (-1)
              = 3 ^ odds (s' ++ [false]) * a / 2 ^ (s' ++ [false]).length := by
            rw [eq_div_iff (by positivity)]; exact tele
          rw [hP]
          have key : (1 + 1 / (2 * (a:ℚ))) * (3 ^ odds (s' ++ [false]) * a / 2 ^ (s' ++ [false]).length)
              = (2 * a + 1) * 3 ^ odds (s' ++ [false]) / (2 ^ (s' ++ [false]).length * 2) := by
            field_simp
            try ring
          rw [key]
          have : (2 * a + 1) * 3 ^ odds (s' ++ [false]) / (2 ^ (s' ++ [false]).length * 2)
              ≤ (9 / 8 : ℚ) := by
            rw [div_le_iff₀ (by positivity)]
            rw [pow_succ] at cenq
            linarith
          have c2 : (1:ℚ) ≤ (2049 / 2048) ^ (odds (s' ++ [false])) * (2049 / 2048) := by
            linarith
          linarith
        · have big : (1025:ℚ) ≤ a := by exact_mod_cast (show 1025 ≤ a by omega)
          have f1 : 1 + 1 / (2 * (a:ℚ)) ≤ 2049 / 2048 := by
            rw [show (2049:ℚ) / 2048 = 1 + 1 / 2048 by norm_num]
            have : 1 / (2 * (a:ℚ)) ≤ 1 / 2048 := by
              apply one_div_le_one_div_of_le (by norm_num)
              linarith
            linarith
          calc (1 + 1 / (2 * (a:ℚ))) * prodLoss (s' ++ [false]) (-1)
              ≤ (2049 / 2048) * (9 / 8 * (2049 / 2048) ^ odds (s' ++ [false])) :=
                mul_le_mul f1 ihv Ppos (by norm_num)
            _ = 9 / 8 * ((2049 / 2048) ^ odds (s' ++ [false]) * (2049 / 2048)) := by ring

theorem suffix_bound : ((2049:ℚ) / 2048) ^ 220 ≤ 2048 / 1828 := by norm_num

/-- The sharpened total loss: `≤ 576/457 = (9/8)(2048/1828) < 1.261`. -/
theorem loss_le (w : List Bool) (hD : ∃ s, w = s ++ [false])
    (hint : ∃ z : ℤ, inverse w (-1) = z) (hlen : w.length ≤ 347) (hodd : odds w ≤ 220) :
    prodLoss w (-1) ≤ 576 / 457 := by
  have h := loss_bound w hD hint hlen
  have h1 : ((2049:ℚ) / 2048) ^ (odds w) ≤ (2049 / 2048) ^ 220 :=
    pow_le_pow_right₀ (by norm_num) hodd
  have h2 := suffix_bound
  calc prodLoss w (-1) ≤ 9 / 8 * (2049 / 2048) ^ (odds w) := h
    _ ≤ 9 / 8 * (2048 / 1828) := by nlinarith
    _ = 576 / 457 := by norm_num

theorem loss_value : (576:ℚ) / 457 < 1261 / 1000 := by norm_num

/-- Sharpened positive end: if the start ratio `y + 1` exceeds `576/457`, the end ratio exceeds
one and the end of the second point is positive. -/
theorem end_positive_sharp (w : List Bool) (hD : ∃ s, w = s ++ [false])
    (hint : ∃ z : ℤ, inverse w (-1) = z) (hlen : w.length ≤ 347) (hodd : odds w ≤ 220)
    (y : ℚ) (hy : 576 / 457 < y + 1) :
    1 < (inverse w y - inverse w (-1)) / (-(inverse w (-1))) ∧ 0 < inverse w y := by
  have ri := ratio_identity w (-1) y (by norm_num)
  have hL := loss_le w hD hint hlen hodd
  have n := inverse_neg w (-1) (by norm_num)
  have tele := telescope w (-1) (by norm_num)
  have Ppos : 0 < prodLoss w (-1) := by
    have h2 : (0:ℚ) < 2 ^ w.length * (-(-1)) := by
      rw [neg_neg, mul_one]; positivity
    have h3 : (0:ℚ) < 3 ^ odds w * (-(inverse w (-1))) := by
      have : 0 < -(inverse w (-1)) := by linarith
      exact mul_pos (by positivity) this
    rw [← tele] at h3
    by_contra hc
    push_neg at hc
    nlinarith
  change _ * prodLoss w (-1) = _ at ri
  set R := (inverse w y - inverse w (-1)) / (-(inverse w (-1))) with hR
  have ri' : R * prodLoss w (-1) = y + 1 := by rw [ri]; ring
  have R1 : 1 < R := by
    by_contra hc
    have hc := le_of_not_gt hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) Ppos.le]
  refine ⟨R1, ?_⟩
  have : -(inverse w (-1)) < inverse w y - inverse w (-1) := by
    have R1' := R1
    rw [hR, lt_div_iff₀ (by linarith)] at R1'; linarith
  linarith

/-! ## The sharpened cutoffs -/

/-- `576·2^(ℓ+127-j) < 457·3^ℓ` for `j ≤ 1`, `ℓ + 2j ≥ 218`. -/
theorem delta_nat (j ℓ : ℕ) (hj : j ≤ 1) (hℓ : 218 ≤ ℓ + 2 * j) :
    576 * 2 ^ (ℓ + 127 - j) < 457 * 3 ^ ℓ := by
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = (218 - 2 * j) + d := ⟨ℓ - (218 - 2 * j), by omega⟩
  induction d with
  | zero => interval_cases j <;> norm_num
  | succ d ih =>
    have ih' := ih (by omega)
    have e1 : 218 - 2 * j + (d + 1) + 127 - j = (218 - 2 * j + d + 127 - j) + 1 := by omega
    have e2 : 218 - 2 * j + (d + 1) = (218 - 2 * j + d) + 1 := by omega
    rw [e1, e2, pow_succ, pow_succ]
    omega

theorem delta_rat (j ℓ : ℕ) (hj : j ≤ 1) (hℓ : 218 ≤ ℓ + 2 * j) :
    (576:ℚ) / 457 < 3 ^ ℓ / 2 ^ (ℓ + 127 - j) := by
  have h := delta_nat j ℓ hj hℓ
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have hq : ((576 * 2 ^ (ℓ + 127 - j) : ℕ) : ℚ) < ((457 * 3 ^ ℓ : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at hq
  linarith

/-- The same in the `Δ = 2^j (3/2)^ℓ / 2^127` form of `cutoff_rat`. -/
theorem delta_form (j ℓ : ℕ) (hj : j ≤ 1) (hℓ : 218 ≤ ℓ + 2 * j) :
    (576:ℚ) / 457 < (2:ℚ) ^ j * (3 / 2) ^ ℓ / 2 ^ 127 := by
  have hE : ℓ + 127 = (ℓ + 127 - j) + j := by omega
  have h2 : (2:ℚ) ^ ℓ * 2 ^ 127 = 2 ^ (ℓ + 127 - j) * 2 ^ j := by
    rw [← pow_add, ← pow_add, ← hE]
  have e : (2:ℚ) ^ j * (3 / 2) ^ ℓ / 2 ^ 127 = 3 ^ ℓ / 2 ^ (ℓ + 127 - j) := by
    calc (2:ℚ) ^ j * (3 / 2) ^ ℓ / 2 ^ 127 = 2 ^ j * 3 ^ ℓ / (2 ^ ℓ * 2 ^ 127) := by
          rw [div_pow]; field_simp
      _ = 2 ^ j * 3 ^ ℓ / (2 ^ (ℓ + 127 - j) * 2 ^ j) := by rw [h2]
      _ = 3 ^ ℓ / 2 ^ (ℓ + 127 - j) := by field_simp
  rw [e]
  exact delta_rat j ℓ hj hℓ

/-- The decimals of the note: `Δ(0,218) > 1.435`, `Δ(1,216) > 1.276`. -/
theorem delta_decimals :
    (1435:ℚ) / 1000 < 3 ^ 218 / 2 ^ (218 + 127 - 0) ∧
    (1276:ℚ) / 1000 < 3 ^ 216 / 2 ^ (216 + 127 - 1) := by
  norm_num

/-- One clock below each cutoff, `Δ < 1`: the starting shadow `-1 + Δ` is negative. -/
theorem delta_below_one :
    (3:ℚ) ^ 217 / 2 ^ (217 + 127 - 0) < 1 ∧ (3:ℚ) ^ 215 / 2 ^ (215 + 127 - 1) < 1 := by
  norm_num

/-- Combined: at `j ≤ 1`, `ℓ + 2j ≥ 218`, the start `y = -1 + Δ` ends positive along every
integral D-first path from `-1` of length `≤ 347` with at most 220 inverse odds. -/
theorem end_positive_cutoff (j ℓ : ℕ) (hj : j ≤ 1) (hℓ : 218 ≤ ℓ + 2 * j)
    (w : List Bool) (hD : ∃ s, w = s ++ [false])
    (hint : ∃ z : ℤ, inverse w (-1) = z) (hlen : w.length ≤ 347) (hodd : odds w ≤ 220) :
    0 < inverse w (-1 + 3 ^ ℓ / 2 ^ (ℓ + 127 - j)) := by
  have := delta_rat j ℓ hj hℓ
  exact (end_positive_sharp w hD hint hlen hodd _ (by linarith)).2

end CollatzConjecture.TriplingSparseLastSmallInput
