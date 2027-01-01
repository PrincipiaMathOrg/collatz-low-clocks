import Mathlib

/-!
# Exact lemmas behind the explicit tails of Hypothesis (G)

These are the elementary, checkable pieces of the two explicit tail analyses of
`(G) : ∑ G(t) ≠ 0`: the `χ_m` tail (`t = -m`) and the real-place tail (`t ≥ 1`).

* `lower_int`, `lower_real`, `theta_lower`: the one-line lower bound.  If `M ∣ qX - 1` with
  `q ≥ 2`, then `q |X - nM| ≥ M - 1`.  Hence `|θ(x,y)| ≥ (1 - 3^{-r}) / 2^{y+1}`.
* `two_adic_identity`: if `2^N A = 1 + 3^r k` with `0 ≤ A < 3^r`, then
  `A / 3^r = (k + 3^{-r}) / 2^N` exactly, with `0 ≤ k < 2^N`.  This holds for the unsigned
  representative; the signed `θ` differs from it by `1` when it exceeds `1/2`.
* `fract_congr`, `nine_rule`, `two_rule`: the `(9,2)` transport rules, modulo `1`.
* `roof_child`: the white-roof step, in a corrected form.  If `x` is within `ε` of an
  integer and the child `(x+β)/2` is not, then the child is at distance at least
  `1/2 - |x - n|/2` from every integer, for any integer `β`.  No parity of the
  representative is needed, and none is forced.
* `level_h`: `|N/2^h + u - k| ≥ (1 - 2^h|u|)/2^h` for odd `N` and `h ≥ 1`.
* Pascal(2, 1/2) laws in closed form: `pascal_tail`, `pascal_mean`, `stationary_undershoot`,
  `overshoot_ratio`, and the moment generating function `pascal_mgf`.
* `bad_event`: `∑_{J₀ ≤ j < n} e^{-cj} ≤ K^{-c}/(1 - e^{-c})` whenever `J₀ ≥ log K`.
* `gap4`: `log 9 - b log 2 = log 2 (2 log₂ 3 - b)`.
-/

namespace ExplicitGTails

open Real Finset

/-! ## The one-line lower bound -/

theorem odd_abs_ge_one {m : ℤ} (hm : Odd m) : (1 : ℝ) ≤ |(m : ℝ)| := by
  have : (1 : ℤ) ≤ |m| := Int.one_le_abs (by rintro rfl; simp at hm)
  exact_mod_cast this

/-- If `M ∣ q X - 1` and `q ≥ 2`, then `q |X - n M| ≥ M - 1` for every integer `n`. -/
theorem lower_int {M q X : ℤ} (hq : 2 ≤ q) (hM : 1 ≤ M) (h : M ∣ q * X - 1) (n : ℤ) :
    M - 1 ≤ q * |X - n * M| := by
  obtain ⟨j, hj⟩ := h
  set t := X - n * M with ht
  set w := j - q * n with hw
  have e : q * t = 1 + M * w := by rw [ht, hw]; linarith [hj]
  have hqt : q * |t| = |q * t| := by rw [abs_mul, abs_of_pos (by linarith : (0 : ℤ) < q)]
  rw [hqt, e]
  rcases lt_trichotomy w 0 with hw0 | hw0 | hw0
  · have : M * w ≤ -M := by nlinarith
    rw [le_abs]; right; linarith
  · exfalso
    rw [hw0, mul_zero, add_zero] at e
    rcases le_or_gt t 0 with h1 | h1
    · nlinarith
    · nlinarith
  · have : M ≤ M * w := by nlinarith
    rw [le_abs]; left; linarith

/-- Real form: `|X/M - n| ≥ (M - 1)/(q M)`. -/
theorem lower_real {M q X : ℤ} (hq : 2 ≤ q) (hM : 1 ≤ M) (h : M ∣ q * X - 1) (n : ℤ) :
    ((M : ℝ) - 1) / (q * M) ≤ |(X : ℝ) / M - n| := by
  have key := lower_int hq hM h n
  have hM' : (0 : ℝ) < M := by exact_mod_cast (show (0 : ℤ) < M by omega)
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have e : |(X : ℝ) / M - n| = |(X : ℝ) - n * M| / M := by
    rw [show (X : ℝ) / M - n = ((X : ℝ) - n * M) / M by field_simp, abs_div,
      abs_of_pos hM']
  rw [e, div_le_div_iff₀ (by positivity) hM']
  have : ((M : ℝ) - 1) ≤ q * |(X : ℝ) - n * M| := by exact_mod_cast key
  nlinarith

/-- The `χ_m` instance: if `A ≡ 2^{-(y+1)} (mod 3^r)`, then every integer is at distance at
least `(1 - 3^{-r}) / 2^{y+1}` from `A / 3^r`. -/
theorem theta_lower (r y : ℕ) {A : ℤ} (h : (3 : ℤ) ^ r ∣ 2 ^ (y + 1) * A - 1) (n : ℤ) :
    (1 - ((3 : ℝ) ^ r)⁻¹) / 2 ^ (y + 1) ≤ |(A : ℝ) / 3 ^ r - n| := by
  have hq : (2 : ℤ) ≤ 2 ^ (y + 1) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (y + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hM : (1 : ℤ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have := lower_real hq hM h n
  push_cast at this
  convert this using 1
  field_simp

/-- The 2-adic description, exactly: `A / 3^r = (k + 3^{-r}) / 2^N` with `0 ≤ k < 2^N`. -/
theorem two_adic_identity {r N : ℕ} (hr : 1 ≤ r) {A k : ℤ} (hA0 : 0 ≤ A) (hA : A < 3 ^ r)
    (h : 2 ^ N * A = 1 + 3 ^ r * k) :
    (A : ℝ) / 3 ^ r = (k + ((3 : ℝ) ^ r)⁻¹) / 2 ^ N ∧ 0 ≤ k ∧ k < 2 ^ N := by
  have h3 : (3 : ℤ) ≤ 3 ^ r := by
    calc (3 : ℤ) = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have h2 : (0 : ℤ) < 2 ^ N := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have hR : ((2 : ℝ) ^ N * A = 1 + 3 ^ r * k) := by exact_mod_cast h
    field_simp
    linarith
  · by_contra hk
    push Not at hk
    have : 3 ^ r * k ≤ -(3 ^ r) := by nlinarith
    nlinarith
  · by_contra hk
    push Not at hk
    have : 3 ^ r * 2 ^ N ≤ 3 ^ r * k := by nlinarith
    nlinarith

/-! ## The `(9,2)` rules modulo one -/

theorem fract_congr {M : ℤ} (hM : M ≠ 0) {a b : ℤ} (h : M ∣ a - b) :
    Int.fract ((a : ℝ) / M) = Int.fract ((b : ℝ) / M) := by
  obtain ⟨t, ht⟩ := h
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have : (a : ℝ) / M = (b : ℝ) / M + (t : ℤ) := by
    have : (a : ℝ) = b + M * t := by
      have : (a : ℤ) = b + M * t := by linarith
      exact_mod_cast this
    rw [this]; field_simp
  rw [this]; simp

/-- `θ(x+1, y) ≡ 9 θ(x, y) (mod 1)`: the residue modulo `3^r` of a residue modulo `3^{r+2}`. -/
theorem nine_rule (r : ℕ) {A A' : ℤ} (h : (3 : ℤ) ^ r ∣ A' - A) :
    Int.fract (9 * ((A' : ℝ) / 3 ^ (r + 2))) = Int.fract ((A : ℝ) / 3 ^ r) := by
  have e : 9 * ((A' : ℝ) / 3 ^ (r + 2)) = (A' : ℝ) / ((3 : ℤ) ^ r : ℤ) := by
    push_cast; rw [pow_add]; field_simp; ring
  rw [e]
  have := fract_congr (M := 3 ^ r) (by positivity) h
  push_cast at this ⊢
  exact this

/-- `θ(x, y-1) ≡ 2 θ(x, y) (mod 1)`. -/
theorem two_rule (r : ℕ) {A A'' : ℤ} (h : (3 : ℤ) ^ r ∣ 2 * A - A'') :
    Int.fract (2 * ((A : ℝ) / 3 ^ r)) = Int.fract ((A'' : ℝ) / 3 ^ r) := by
  have e : 2 * ((A : ℝ) / 3 ^ r) = ((2 * A : ℤ) : ℝ) / ((3 : ℤ) ^ r : ℤ) := by
    push_cast; ring
  rw [e]
  have := fract_congr (M := 3 ^ r) (by positivity) h
  push_cast at this ⊢
  exact this

/-! ## The white roof -/

/-- **White-roof step.** Let `x` be within `ε` of the integer `n`.  For any integer `β`, if
the child `(x + β)/2` is farther than `ε` from every integer, then it is at distance at least
`1/2 - |x - n|/2 ≥ 1/2 - ε/2` from every integer.  This covers both children: `x/2` in the
real-place tail and `(a + 3^r)/(2·3^r)` in the `χ_m` tail.  It does not force the binary
digit or the parity of the representative. -/
theorem roof_child {x ε : ℝ} {n : ℤ} (hx : |x - n| ≤ ε) (β : ℤ)
    (hwhite : ∀ k : ℤ, ε < |(x + β) / 2 - k|) (k : ℤ) :
    1 / 2 - |x - n| / 2 ≤ |(x + β) / 2 - k| := by
  set s := x - n with hs
  rcases Int.even_or_odd (n + β) with ⟨p, hp⟩ | ⟨p, hp⟩
  · exfalso
    have h1 := hwhite p
    have hp' : ((n : ℝ) + β) = p + p := by exact_mod_cast hp
    have : (x + β) / 2 - p = s / 2 := by rw [hs]; linarith
    rw [this, abs_div, abs_two] at h1
    have : 0 ≤ |s| := abs_nonneg s
    linarith
  · have hp' : ((n : ℝ) + β) = 2 * p + 1 := by exact_mod_cast hp
    have e : (x + β) / 2 - k = ((2 * (p - k) + 1 : ℤ) : ℝ) / 2 + s / 2 := by
      push_cast; rw [hs]; linarith
    rw [e]
    have hodd := odd_abs_ge_one (m := 2 * (p - k) + 1) ⟨p - k, rfl⟩
    have := abs_sub_abs_le_abs_sub (((2 * (p - k) + 1 : ℤ) : ℝ) / 2) (-(s / 2))
    rw [sub_neg_eq_add, abs_neg, abs_div, abs_div, abs_two] at this
    linarith

/-- Levels above the roof: for odd `N` and `h ≥ 1`, `|N/2^h + u - k| ≥ (1 - 2^h |u|)/2^h`. -/
theorem level_h {h : ℕ} (hh : 1 ≤ h) {N : ℤ} (hN : Odd N) (u : ℝ) (k : ℤ) :
    (1 - 2 ^ h * |u|) / 2 ^ h ≤ |(N : ℝ) / 2 ^ h + u - k| := by
  have hodd : Odd (N - k * 2 ^ h) := by
    have : Even (k * 2 ^ h) := by
      apply Even.mul_left; exact (Int.even_pow.2 ⟨even_two, by omega⟩)
    exact hN.sub_even this
  have h1 := odd_abs_ge_one hodd
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  have e : (N : ℝ) / 2 ^ h + u - k = ((N - k * 2 ^ h : ℤ) : ℝ) / 2 ^ h + u := by
    push_cast; field_simp; ring
  rw [e]
  have := abs_sub_abs_le_abs_sub (((N - k * 2 ^ h : ℤ) : ℝ) / 2 ^ h) (-u)
  rw [sub_neg_eq_add, abs_neg, abs_div, abs_of_pos h2] at this
  have h3 : 1 / 2 ^ h ≤ |((N - k * 2 ^ h : ℤ) : ℝ)| / 2 ^ h :=
    div_le_div_of_nonneg_right h1 h2.le
  have : (1 - 2 ^ h * |u|) / 2 ^ h = 1 / 2 ^ h - |u| := by field_simp
  rw [this]; linarith

/-- Corollary: `|u| ≤ ε/2^h` gives distance at least `(1 - ε)/2^h`. -/
theorem level_h' {h : ℕ} (hh : 1 ≤ h) {N : ℤ} (hN : Odd N) {u ε : ℝ}
    (hu : |u| ≤ ε / 2 ^ h) (k : ℤ) : (1 - ε) / 2 ^ h ≤ |(N : ℝ) / 2 ^ h + u - k| := by
  have := level_h hh hN u k
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  have : 2 ^ h * |u| ≤ ε := by rw [le_div_iff₀ h2] at hu; linarith
  have : (1 - ε) / 2 ^ h ≤ (1 - 2 ^ h * |u|) / 2 ^ h := div_le_div_of_nonneg_right (by linarith) h2.le
  linarith

/-! ## Pascal(2, 1/2): `P(b = n) = (n-1)/2^n` for `n ≥ 2` -/

/-- Tail: `∑_{H < n ≤ N} (n-1)/2^n = (H+1)/2^H - (N+1)/2^N`; so `P(b ≥ H+1) = (H+1)/2^H`. -/
theorem pascal_tail (H N : ℕ) (hHN : H ≤ N) :
    ∑ n ∈ Ico (H + 1) (N + 1), ((n : ℝ) - 1) / 2 ^ n
      = (H + 1) / 2 ^ H - (N + 1) / 2 ^ N := by
  induction N, hHN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- Mean: `∑_{n ≤ N} n(n-1)/2^n = 4 - (N² + 3N + 4)/2^N`; so `E b = 4`. -/
theorem pascal_mean (N : ℕ) :
    ∑ n ∈ range (N + 1), (n : ℝ) * (n - 1) / 2 ^ n = 4 - ((N : ℝ) ^ 2 + 3 * N + 4) / 2 ^ N := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- Stationary undershoot `P(H = h) = (h+1)/2^{h+2}`: it is `P(b ≥ h+1)/E b`, and
`∑_{h ≤ N} (h+1)/2^{h+2} = 1 - (N+3)/2^{N+2}`. -/
theorem stationary_undershoot (N : ℕ) :
    (∀ h : ℕ, ((h : ℝ) + 1) / 2 ^ h / 4 = ((h : ℝ) + 1) / 2 ^ (h + 2)) ∧
    ∑ h ∈ range (N + 1), ((h : ℝ) + 1) / 2 ^ (h + 2) = 1 - ((N : ℝ) + 3) / 2 ^ (N + 2) := by
  refine ⟨fun h => by rw [pow_add]; ring, ?_⟩
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show N + 1 + 2 = (N + 2) + 1 by ring, pow_succ]
    field_simp
    ring

/-- Overshoot law: `P(b = H + k | b ≥ H + 1) = (H + k - 1)/((H + 1) 2^k)`. -/
theorem overshoot_ratio (H k : ℕ) :
    (((H : ℝ) + k - 1) / 2 ^ (H + k)) / (((H : ℝ) + 1) / 2 ^ H)
      = ((H : ℝ) + k - 1) / ((H + 1) * 2 ^ k) := by
  rw [pow_add]; field_simp

/-- Moment generating function: `E e^{λb} = e^{2λ}/(2 - e^λ)²` for `λ < log 2`.
Indexing `b = m + 1`, the mass is `m / 2^{m+1}`. -/
theorem pascal_mgf {l : ℝ} (hl : l < log 2) :
    HasSum (fun m : ℕ => (m : ℝ) / 2 ^ (m + 1) * exp (l * (m + 1)))
      (exp (2 * l) / (2 - exp l) ^ 2) := by
  set z := exp l / 2 with hz
  have hz0 : 0 < z := by positivity
  have hel : exp l < 2 := by
    calc exp l < exp (log 2) := exp_lt_exp.2 hl
      _ = 2 := exp_log (by norm_num)
  have hz1 : z < 1 := by rw [hz]; linarith
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖z‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hz0]; exact hz1)).mul_left z
  have e1 : ∀ m : ℕ, (m : ℝ) / 2 ^ (m + 1) * exp (l * (m + 1)) = z * ((m : ℝ) * z ^ m) := by
    intro m
    rw [show l * ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) * l by push_cast; ring, exp_nat_mul, hz,
      div_pow, pow_succ (exp l), pow_succ 2]
    ring
  have e2 : z * (z / (1 - z) ^ 2) = exp (2 * l) / (2 - exp l) ^ 2 := by
    rw [hz, show 2 * l = ((2 : ℕ) : ℝ) * l by norm_num, exp_nat_mul]
    have : (2 : ℝ) - exp l ≠ 0 := by linarith
    field_simp
  rw [← e2, show (fun m : ℕ => (m : ℝ) / 2 ^ (m + 1) * exp (l * (m + 1)))
      = fun m : ℕ => z * ((m : ℝ) * z ^ m) from funext e1]
  exact hs

/-! ## The bad event and the hypotenuse identity -/

/-- `∑_{J₀ ≤ j < n} e^{-cj} ≤ K^{-c}/(1 - e^{-c})` whenever `c > 0`, `K > 0`, `J₀ ≥ log K`. -/
theorem bad_event {c K : ℝ} (hc : 0 < c) (hK : 0 < K) {J₀ : ℕ} (hJ : log K ≤ J₀) (n : ℕ) :
    ∑ j ∈ Ico J₀ n, exp (-c * j) ≤ K ^ (-c) / (1 - exp (-c)) := by
  have hr0 : 0 ≤ exp (-c) := (exp_pos _).le
  have hr1 : exp (-c) < 1 := by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)
  have e : ∀ j : ℕ, exp (-c * j) = exp (-c) ^ j := fun j => by
    rw [← exp_nat_mul]; ring_nf
  simp_rw [e]
  have hg := geom_sum_Ico_le_of_lt_one (m := J₀) (n := n) hr0 hr1
  refine hg.trans (div_le_div_of_nonneg_right ?_ (by linarith))
  rw [← e, rpow_def_of_pos hK]
  exact exp_le_exp.2 (by nlinarith)

/-- Per step inside a triangle, `ΔQ = log 9 - b log 2 = (log 2) Δd` with `Δd = 2 log₂ 3 - b`.
So `Q = const + (log 2) d`, and a hypotenuse exit raises `d`. -/
theorem gap4 (b : ℝ) : log 9 - b * log 2 = log 2 * (2 * logb 2 3 - b) := by
  have h2 : log 2 ≠ 0 := (log_pos (by norm_num)).ne'
  rw [logb, show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow]
  field_simp
  ring

end ExplicitGTails
