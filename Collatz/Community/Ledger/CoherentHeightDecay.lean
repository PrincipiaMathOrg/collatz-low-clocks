import Collatz.Community.Ledger.OffCoherentDecayFull

/-!
# Decay at any real frequency, governed by a height: Lemma W_H and Theorem C (weyl-3J §3)

The landed `lemmaW` / `theoremGstar` (OffCoherentDecay, OffCoherentDecayFull) need a prime
`p₀ ≥ 5` dividing the denominator `Q`.  Here the frequency `θ` is an arbitrary real number and the
input is a *height* (a lower bound for the distance to `ℤ`):

  `hH : ∀ a < n, ∀ j < m, ∀ z : ℤ, η ≤ |θ·2^a·3^j − z|`,

and `L ≥ 1` with `1 ≤ 54·4^{L−1}·η`.  A site (block `i`, `j_i` ones after it) is *live* if
`j_i < m`.

* `lemmaR_real`: Lemma R with real representatives (`x = z + ε`, `54|ε| < 1`).
* `run_real`: along a white run of `T+1` sites starting at block `i₀`, the number
  `θ₀·4^{i₀}·3^{j(i₀+T)}` is within `u` of an integer with `54·4^T·|u| < 1`.
* **`lemmaW_H`**: every run of consecutive white live sites has fewer than `L` sites.
* `count_black_live`: the last `M = min(N, ⌈m/2⌉)` blocks are live and contain at least `⌊M/L⌋`
  black sites.
* **`heightDecay_bernoulli`**: `|E_p[g(k)·e(θ c_w)]| ≤ (1 − a_p)^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`.
* **`heightDecay_type`** (Theorem C(i), general real form):
  `|Φ_{n,k}(θ)| ≤ (n+1)·C(n,k)·(1 − a_{k/n})^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`.
* **`theoremC`** (weyl-3J's statement): `θ = ξ/3^m`, `H` real with
  `‖ξ·2^a/3^r‖ ≥ 3^{−H}` for all `a < n`, `1 ≤ r ≤ m`, and
  `L = max(1, ⌊H·log₄3 − log₄54⌋ + 2)`.
* `pairing_swap`: the pairing inequality for a weight that is invariant under the block swap
  `01 ↔ 10` (in particular the indicator of a swap-closed set), and `swapClosed_type`: the
  bound of Theorem C for the sum over `S ∩ V_{n,k}` for any swap-closed set `S` of block lists
  (even length `n = 2N`).
-/

namespace CollatzConjecture.Ledger.CoherentHeightDecay

open CollatzConjecture.Ledger.OffCoherentDecay CollatzConjecture.Ledger.OffCoherentDecayFull

/-! ## Real Lemma R and white runs -/

/-- `x = z + ε` for an integer `z`: `ε` is a (signed) offset of `x` from `ℤ`. -/
def NearInt (x ε : ℝ) : Prop := ∃ z : ℤ, x = z + ε

/-- `x` is white: within `1/54` of an integer. -/
def WhiteR (x : ℝ) : Prop := ∃ z : ℤ, 54 * |x - z| < 1

lemma near_unique {x r s : ℝ} (hr : NearInt x r) (hs : NearInt x s) (h : |r - s| < 1) :
    r = s := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨z', hz'⟩ := hs
  have e : r - s = ((z' - z : ℤ) : ℝ) := by push_cast; linarith
  rw [e] at h
  have h' : |z' - z| < 1 := by exact_mod_cast h
  have h0 : z' - z = 0 := Int.abs_lt_one_iff.mp h'
  rw [h0] at e
  simp at e
  linarith

/-- **Lemma R, real form.**  If `3^d·y` and `4·y` (`d ≤ 2`) are white with offsets `r, r'`, then
`r = 3^d·u`, `r' = 4·u` for an offset `u` of `y`. -/
theorem lemmaR_real {y r r' : ℝ} {d : ℕ} (hd : d ≤ 2)
    (hr : NearInt (3 ^ d * y) r) (hr' : NearInt (4 * y) r')
    (hs : 54 * |r| < 1) (hs' : 54 * |r'| < 1) :
    ∃ u : ℝ, r = 3 ^ d * u ∧ r' = 4 * u ∧ NearInt y u := by
  obtain ⟨z, hz⟩ := hr
  obtain ⟨z', hz'⟩ := hr'
  have h0 := abs_nonneg r
  have h0' := abs_nonneg r'
  interval_cases d
  · simp only [pow_zero, one_mul] at hz ⊢
    refine ⟨r, rfl, ?_, ⟨z, hz⟩⟩
    apply near_unique ⟨z', hz'⟩ ⟨4 * z, by push_cast; rw [hz]; ring⟩
    have := abs_sub r' (4 * r)
    have h4 : |4 * r| = 4 * |r| := by rw [abs_mul]; norm_num
    linarith
  · simp only [pow_one] at hz ⊢
    have hy : y = ((z' - z : ℤ) : ℝ) + (r' - r) := by push_cast; linarith
    have hb : |r' - r| ≤ |r'| + |r| := abs_sub r' r
    refine ⟨r' - r, ?_, ?_, ⟨z' - z, hy⟩⟩
    · apply near_unique ⟨z, hz⟩ ⟨3 * (z' - z), by rw [hy]; push_cast; ring⟩
      have := abs_sub r (3 * (r' - r))
      have h3 : |3 * (r' - r)| = 3 * |r' - r| := by rw [abs_mul]; norm_num
      linarith
    · apply near_unique ⟨z', hz'⟩ ⟨4 * (z' - z), by rw [hy]; push_cast; ring⟩
      have := abs_sub r' (4 * (r' - r))
      have h4 : |4 * (r' - r)| = 4 * |r' - r| := by rw [abs_mul]; norm_num
      linarith
  · have hy : y = ((z - 2 * z' : ℤ) : ℝ) + (r - 2 * r') := by push_cast; linarith
    have hb : |r - 2 * r'| ≤ |r| + 2 * |r'| := by
      have := abs_sub r (2 * r')
      have h2 : |2 * r'| = 2 * |r'| := by rw [abs_mul]; norm_num
      linarith
    refine ⟨r - 2 * r', ?_, ?_, ⟨z - 2 * z', hy⟩⟩
    · apply near_unique ⟨z, hz⟩ ⟨9 * (z - 2 * z'), by rw [hy]; push_cast; ring⟩
      have := abs_sub r (3 ^ 2 * (r - 2 * r'))
      have h3 : |(3:ℝ) ^ 2 * (r - 2 * r')| = 9 * |r - 2 * r'| := by rw [abs_mul]; norm_num
      linarith
    · apply near_unique ⟨z', hz'⟩ ⟨4 * (z - 2 * z'), by rw [hy]; push_cast; ring⟩
      have := abs_sub r' (4 * (r - 2 * r'))
      have h4 : |4 * (r - 2 * r')| = 4 * |r - 2 * r'| := by rw [abs_mul]; norm_num
      linarith

/-- If `4^T·Z` and `3^d·Z` are integers, so is `Z`. -/
lemma int_of_four_three {Z : ℝ} {T d : ℕ} (h1 : ∃ z₁ : ℤ, (4 : ℝ) ^ T * Z = z₁)
    (h2 : ∃ z₂ : ℤ, (3 : ℝ) ^ d * Z = z₂) : ∃ z : ℤ, Z = z := by
  obtain ⟨z₁, h1⟩ := h1
  obtain ⟨z₂, h2⟩ := h2
  have hc : IsCoprime ((4 : ℤ) ^ T) ((3 : ℤ) ^ d) :=
    IsCoprime.pow (show IsCoprime (4 : ℤ) 3 from ⟨1, -1, by norm_num⟩)
  obtain ⟨a, b, hab⟩ := hc
  have hab' : (a : ℝ) * 4 ^ T + b * 3 ^ d = 1 := by exact_mod_cast hab
  refine ⟨a * z₁ + b * z₂, ?_⟩
  push_cast
  rw [← h1, ← h2]
  linear_combination (-Z) * hab'

lemma path_antitone {j : ℕ → ℕ} (hj : IsPath j) (i : ℕ) : ∀ s, j (i + s) ≤ j i := by
  intro s
  induction s with
  | zero => simp
  | succ s ih => have := (hj (i + s)).1; rw [← add_assoc]; omega

lemma path_le_two {j : ℕ → ℕ} (hj : IsPath j) (i : ℕ) : ∀ s, j i ≤ j (i + s) + 2 * s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih => have := (hj (i + s)).2; rw [← add_assoc]; omega

/-- **White runs, real form.**  If the `T+1` sites `θ₀·4^{i₀+s}·3^{j(i₀+s)}`, `s ≤ T`, are white,
then `θ₀·4^{i₀}·3^{j(i₀+T)}` has an offset `u` from `ℤ` with `54·4^T·|u| < 1`. -/
theorem run_real {θ₀ : ℝ} {j : ℕ → ℕ} (hj : IsPath j) (i₀ : ℕ) :
    ∀ T : ℕ, (∀ s ≤ T, WhiteR (θ₀ * 4 ^ (i₀ + s) * 3 ^ j (i₀ + s))) →
      ∃ u : ℝ, NearInt (θ₀ * 4 ^ i₀ * 3 ^ j (i₀ + T)) u ∧ 54 * (4 ^ T * |u|) < 1 := by
  intro T
  induction T with
  | zero =>
    intro hw
    obtain ⟨z, hz⟩ := hw 0 le_rfl
    refine ⟨θ₀ * 4 ^ i₀ * 3 ^ j i₀ - z, ⟨z, by simp⟩, ?_⟩
    simpa using hz
  | succ T ih =>
    intro hw
    obtain ⟨u, ⟨z, hz⟩, hu⟩ := ih (fun s hs => hw s (by omega))
    obtain ⟨z', hz'⟩ := hw (T + 1) le_rfl
    obtain ⟨hj1, hj2⟩ := hj (i₀ + T)
    obtain ⟨d, hjd, hd2⟩ : ∃ d, j (i₀ + T) = d + j (i₀ + T + 1) ∧ d ≤ 2 :=
      ⟨j (i₀ + T) - j (i₀ + T + 1), by omega, by omega⟩
    set y := θ₀ * 4 ^ (i₀ + T) * 3 ^ j (i₀ + T + 1) with hy
    have e1 : NearInt (3 ^ d * y) (4 ^ T * u) := ⟨4 ^ T * z, by
      have : 3 ^ d * y = 4 ^ T * (θ₀ * 4 ^ i₀ * 3 ^ j (i₀ + T)) := by
        rw [hy, hjd, pow_add, pow_add]; ring
      rw [this, hz]; push_cast; ring⟩
    set ε' := θ₀ * 4 ^ (i₀ + (T + 1)) * 3 ^ j (i₀ + (T + 1)) - z' with hε'
    have e2 : NearInt (4 * y) ε' := ⟨z', by
      rw [hε', hy, ← add_assoc, pow_succ]; ring⟩
    have hs1 : 54 * |4 ^ T * u| < 1 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 ^ T)]; exact hu
    obtain ⟨v, hv1, hv2, ⟨z'', hz''⟩⟩ := lemmaR_real hd2 e1 e2 hs1 hz'
    have h4T : (0 : ℝ) < 4 ^ T := by positivity
    refine ⟨v / 4 ^ T, ?_, ?_⟩
    · obtain ⟨Z, hZ⟩ := int_of_four_three (T := T) (d := d)
        (Z := θ₀ * 4 ^ i₀ * 3 ^ j (i₀ + (T + 1)) - v / 4 ^ T)
        ⟨z'', by
          have hyy : (4 : ℝ) ^ T * (θ₀ * 4 ^ i₀ * 3 ^ j (i₀ + (T + 1))) = y := by
            rw [hy, show i₀ + (T + 1) = i₀ + T + 1 by ring, pow_add]; ring
          rw [mul_sub, mul_div_cancel₀ _ h4T.ne', hyy, hz'']; ring⟩
        ⟨z, by
          have hv : (3 : ℝ) ^ d * (v / 4 ^ T) = u := by
            rw [mul_div_assoc', ← hv1]; field_simp
          rw [mul_sub, hv, ← add_assoc]
          have : (3 : ℝ) ^ d * (θ₀ * 4 ^ i₀ * 3 ^ j (i₀ + T + 1)) =
              θ₀ * 4 ^ i₀ * 3 ^ j (i₀ + T) := by rw [hjd, pow_add]; ring
          rw [this, hz]; ring⟩
      exact ⟨Z, by linarith⟩
    · rw [abs_div, abs_of_pos h4T, pow_succ]
      have : 4 ^ T * 4 * (|v| / 4 ^ T) = |ε'| := by
        rw [hv2, abs_mul]; field_simp; norm_num; ring
      rw [this]; exact hz'

/-- **Lemma W_H.**  Let `1 ≤ L`, `1 ≤ 54·4^{L−1}·η`, and `|θ₀·4^i·3^{j'} − z| ≥ η` for all
`i < N`, `j' < m`, `z ∈ ℤ`.  Then every window of `L` consecutive sites `i₀, …, i₀+L−1 < N`
of a lattice path whose first site is live (`j i₀ < m`) has a black (non-white) site.  I.e. white
runs of live sites have at most `L − 1` sites. -/
theorem lemmaW_H {θ₀ η : ℝ} {j : ℕ → ℕ} (hj : IsPath j) {N m L : ℕ} (hL1 : 1 ≤ L)
    (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ i < N, ∀ j' < m, ∀ z : ℤ, η ≤ |θ₀ * 4 ^ i * 3 ^ j' - z|)
    (i₀ : ℕ) (hi : i₀ + L ≤ N) (hlive : j i₀ < m) :
    ∃ s < L, ¬ WhiteR (θ₀ * 4 ^ (i₀ + s) * 3 ^ j (i₀ + s)) := by
  by_contra h
  push Not at h
  obtain ⟨u, ⟨z, hz⟩, hu⟩ := run_real hj i₀ (L - 1) (fun s hs => h s (by omega))
  have hm := path_antitone hj i₀ (L - 1)
  have h1 := hH i₀ (by omega) (j (i₀ + (L - 1))) (by omega) z
  rw [hz, add_sub_cancel_left] at h1
  have h4 : (0 : ℝ) ≤ 54 * 4 ^ (L - 1) := by positivity
  have := mul_le_mul_of_nonneg_left h1 h4
  linarith

/-- A live black site of the path. -/
def BlackLive (θ₀ : ℝ) (j : ℕ → ℕ) (m i : ℕ) : Prop :=
  j i < m ∧ ¬ WhiteR (θ₀ * 4 ^ i * 3 ^ j i)

open Classical in
/-- `c` disjoint windows of length `L` starting at a live site contain `≥ c` live black sites. -/
theorem count_black_windows {θ₀ η : ℝ} {j : ℕ → ℕ} (hj : IsPath j) {N m L : ℕ} (hL1 : 1 ≤ L)
    (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ i < N, ∀ j' < m, ∀ z : ℤ, η ≤ |θ₀ * 4 ^ i * 3 ^ j' - z|) :
    ∀ c i₀, i₀ + c * L ≤ N → j i₀ < m →
      c ≤ ∑ i ∈ Finset.Ico i₀ (i₀ + c * L), if BlackLive θ₀ j m i then 1 else 0 := by
  intro c
  induction c with
  | zero => intros; simp
  | succ c ih =>
    intro i₀ hi hlive
    rw [show i₀ + (c + 1) * L = i₀ + L + c * L by ring,
      ← Finset.sum_Ico_consecutive _ (show i₀ ≤ i₀ + L by omega) (by omega)]
    have hlive' : j (i₀ + L) < m := lt_of_le_of_lt (path_antitone hj i₀ L) hlive
    have h2 := ih (i₀ + L) (by rw [show i₀ + (c + 1) * L = i₀ + L + c * L by ring] at hi; omega)
      hlive'
    obtain ⟨s, hs, hb⟩ := lemmaW_H hj hL1 hL hH i₀ (by nlinarith) hlive
    have h1 : 1 ≤ ∑ i ∈ Finset.Ico i₀ (i₀ + L), if BlackLive θ₀ j m i then 1 else 0 := by
      have hmem : i₀ + s ∈ Finset.Ico i₀ (i₀ + L) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hbl : BlackLive θ₀ j m (i₀ + s) :=
        ⟨lt_of_le_of_lt (path_antitone hj i₀ s) hlive, hb⟩
      calc 1 = (if BlackLive θ₀ j m (i₀ + s) then 1 else 0) := by simp [hbl]
        _ ≤ _ := Finset.single_le_sum (f := fun i => if BlackLive θ₀ j m i then 1 else 0)
            (fun _ _ => by positivity) hmem
    omega

open Classical in
/-- **Counting black live sites.**  For a lattice path with `j (N−1) = 0` (no ones after the last
block), among the `N` sites there are at least `⌊min(N, ⌈m/2⌉)/L⌋` live black ones. -/
theorem count_black_live {θ₀ η : ℝ} {j : ℕ → ℕ} (hj : IsPath j) {N m L : ℕ} (hL1 : 1 ≤ L)
    (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ i < N, ∀ j' < m, ∀ z : ℤ, η ≤ |θ₀ * 4 ^ i * 3 ^ j' - z|)
    (hend : j (N - 1) = 0) :
    min N ((m + 1) / 2) / L ≤ ∑ i ∈ Finset.range N, if BlackLive θ₀ j m i then 1 else 0 := by
  set M := min N ((m + 1) / 2) with hM
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · rw [h0]; simp
  have hMN : M ≤ N := min_le_left _ _
  have hMm : M ≤ (m + 1) / 2 := min_le_right _ _
  have hlive : j (N - M) < m := by
    have := path_le_two hj (N - M) (M - 1)
    rw [show N - M + (M - 1) = N - 1 by omega, hend] at this
    omega
  have hcL : M / L * L ≤ M := Nat.div_mul_le_self M L
  refine (count_black_windows hj hL1 hL hH (M / L) (N - M) (by omega) hlive).trans ?_
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    simp only [Finset.mem_Ico] at hi
    simp only [Finset.mem_range]; omega
  · intros; positivity

/-! ## The colouring of block lists and the pairing product -/

/-- The site of the block in front of the suffix `l` (a list of `N` blocks):
`θ₀·4^{N−1−|l|}·3^{ones of l}`. -/
noncomputable def siteR (θ₀ : ℝ) (N : ℕ) (l : List (Bool × Bool)) : ℝ :=
  θ₀ * 4 ^ (N - 1 - l.length) * 3 ^ onesL l

open Classical in
/-- Black-and-live colouring: the block in front of `l` is live (`ones of l < m`) and its site is
not white. -/
noncomputable def blackR (θ₀ : ℝ) (N m : ℕ) (l : List (Bool × Bool)) : Bool :=
  decide (onesL l < m ∧ ¬ WhiteR (siteR θ₀ N l))

/-- At a non-white point, `|cos πx| ≤ cos(π/54)`. -/
lemma abs_cos_le_of_not_white {x : ℝ} (hx : ¬ WhiteR x) :
    |Real.cos (Real.pi * x)| ≤ Real.cos (Real.pi / 54) := by
  simp only [WhiteR, not_exists, not_lt] at hx
  set r := x - round x with hr
  have hr2 : |r| ≤ 1 / 2 := abs_sub_round x
  have hr1 : 1 ≤ 54 * |r| := hx (round x)
  have hxr : Real.pi * x = Real.pi * r + (round x : ℤ) * Real.pi := by rw [hr]; ring
  rw [hxr, Real.cos_add_int_mul_pi, abs_mul]
  have hm1 : |((-1 : ℝ)) ^ (round x)| = 1 := by simp
  rw [hm1, one_mul, ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
  have hpi := Real.pi_pos
  have hlo : Real.pi / 54 ≤ Real.pi * |r| := by nlinarith
  have hhi : Real.pi * |r| ≤ Real.pi / 2 := by nlinarith
  have hnn : 0 ≤ Real.cos (Real.pi * |r|) := by
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le _ hhi
    have : 0 ≤ Real.pi * |r| := by positivity
    linarith
  rw [abs_of_nonneg hnn]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hlo

lemma gamma_nonneg : 0 ≤ Real.cos (Real.pi / 54) := by
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_pos]

/-- `pcR` is at most `γ^{β}`, `β` = mixed blocks at live black sites. -/
lemma pcR_le_gamma (θ₀ : ℝ) (N m : ℕ) : ∀ l : List (Bool × Bool), l.length ≤ N →
    pcR (θ₀ * 4 ^ (N - l.length)) l ≤
      Real.cos (Real.pi / 54) ^ nBeta (blackR θ₀ N m) mixedB l
  | [], _ => by simp [pcR, nBeta]
  | b :: l, h => by
    simp only [List.length_cons] at h
    have ih := pcR_le_gamma θ₀ N m l (by omega)
    simp only [pcR, nBeta, pow_add, List.length_cons]
    rw [show 4 * (θ₀ * 4 ^ (N - (l.length + 1))) = θ₀ * 4 ^ (N - l.length) by
      rw [show N - l.length = N - (l.length + 1) + 1 by omega, pow_succ]; ring]
    apply mul_le_mul ih _ (by split_ifs <;> positivity) (pow_nonneg gamma_nonneg _)
    by_cases hm : mixedB b
    · by_cases hb : blackR θ₀ N m l
      · simp only [hm, hb, Bool.and_self, ↓reduceIte, pow_one]
        have hb' : ¬ WhiteR (siteR θ₀ N l) := by
          simp only [blackR, decide_eq_true_eq] at hb; exact hb.2
        have hs : siteR θ₀ N l = θ₀ * 4 ^ (N - (l.length + 1)) * 3 ^ onesL l := by
          simp only [siteR]; rw [show N - 1 - l.length = N - (l.length + 1) by omega]
        rw [← hs]
        exact abs_cos_le_of_not_white hb'
      · simp only [hm, hb, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pow_zero]
        exact Real.abs_cos_le_one _
    · simp [hm]

open Classical in
/-- Every list of `N` blocks has at least `⌊min(N,⌈m/2⌉)/L⌋` live black sites. -/
lemma nB_blackR_ge {θ₀ η : ℝ} {N m L : ℕ} (hL1 : 1 ≤ L) (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ i < N, ∀ j' < m, ∀ z : ℤ, η ≤ |θ₀ * 4 ^ i * 3 ^ j' - z|)
    (l : List (Bool × Bool)) (hl : l.length = N) :
    min N ((m + 1) / 2) / L ≤ nB (blackR θ₀ N m) l := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  have hend : jL l (N - 1) = 0 := by
    have : l.drop (N - 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    simp only [jL, this]; rfl
  refine (count_black_live (jL_isPath l) hL1 hL hH hend).trans (le_of_eq ?_)
  rw [nB_eq_sum, hl]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hs : siteR θ₀ N (l.drop (i + 1)) = θ₀ * 4 ^ i * 3 ^ jL l i := by
    simp only [siteR, jL, List.length_drop, hl]
    congr 3; omega
  have hiff : BlackLive θ₀ (jL l) m i ↔ blackR θ₀ N m (l.drop (i + 1)) = true := by
    simp only [blackR, decide_eq_true_eq, hs, BlackLive, jL]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-! ## Theorem C -/

/-- The decay rate `1 − a_p`, `a_p = 2p(1−p)(1 − cos(π/54))`. -/
lemma rate_mem {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ 1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54)) ∧
      1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54)) ≤ 1 := base_mem h0 h1

/-- The core estimate: `E_p[Π_{mixed}|cos π x_i|] ≤ (1 − a_p)^{⌊min(N,⌈m/2⌉)/L⌋}` for the sites
`x_i = θ₀·4^i·3^{j_i}` under the height hypothesis on `θ₀·4^i·3^{j'}`, `i < N`, `j' < m`. -/
theorem ex_pcR_le {θ₀ η : ℝ} {N m L : ℕ} (hL1 : 1 ≤ L) (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ i < N, ∀ j' < m, ∀ z : ℤ, η ≤ |θ₀ * 4 ^ i * 3 ^ j' - z|)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Ex (μp p) N (pcR θ₀) ≤ (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^
      (min N ((m + 1) / 2) / L) := by
  have hpp : 0 ≤ p * (1 - p) := by nlinarith
  have hpp' : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hγ1 : Real.cos (Real.pi / 54) ≤ 1 := Real.cos_le_one _
  have ha : (∑ b, if mixedB b then μp p b else 0) * (1 - Real.cos (Real.pi / 54)) < 1 := by
    rw [μp_mixed]; nlinarith [gamma_nonneg]
  have ha0 : 0 ≤ (∑ b, if mixedB b then μp p b else 0) * (1 - Real.cos (Real.pi / 54)) := by
    rw [μp_mixed]; nlinarith
  calc Ex (μp p) N (pcR θ₀)
      ≤ Ex (μp p) N (fun l => Real.cos (Real.pi / 54) ^ nBeta (blackR θ₀ N m) mixedB l) := by
        apply Ex_mono (μp_nonneg h0 h1) N
        intro l hl
        have := pcR_le_gamma θ₀ N m l hl.le
        rwa [hl, Nat.sub_self, pow_zero, mul_one] at this
    _ ≤ _ := ex_gamma_le (μp_nonneg h0 h1) (μp_sum p) _ _ gamma_nonneg ha ha0 N _
        (fun l hl => nB_blackR_ge hL1 hL hH l hl)
    _ = _ := by rw [μp_mixed]

/-- **Theorem C, Bernoulli form, at any real frequency.**  Let `θ ∈ ℝ`, `η ∈ ℝ`, `L ≥ 1` with
`1 ≤ 54·4^{L−1}·η`, and the height hypothesis `|θ·2^a·3^j − z| ≥ η` for all `a < n`, `j < m`,
`z ∈ ℤ`.  Then for `0 ≤ p ≤ 1` and `|g| ≤ 1`:
`|E_p[g(k(w))·e(θ c_w)]| ≤ (1 − 2p(1−p)(1 − cos(π/54)))^{⌊min(⌊n/2⌋, ⌈m/2⌉)/L⌋}`. -/
theorem heightDecay_bernoulli {θ η : ℝ} {n m L : ℕ} (hL1 : 1 ≤ L)
    (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ a < n, ∀ j < m, ∀ z : ℤ, η ≤ |θ * 2 ^ a * 3 ^ j - z|)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : ℕ → ℂ) (hg : ∀ k, ‖g k‖ ≤ 1) :
    ‖EW p n g θ‖ ≤ (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^
      (min (n / 2) ((m + 1) / 2) / L) := by
  have hH' : ∀ i < n / 2, ∀ j' < m, ∀ z : ℤ,
      η ≤ |θ * 2 ^ (n % 2) * 4 ^ i * 3 ^ j' - z| := by
    intro i hi j' hj' z
    have ha : n % 2 + 2 * i < n := by omega
    have := hH (n % 2 + 2 * i) ha j' hj' z
    rwa [show θ * 2 ^ (n % 2 + 2 * i) * 3 ^ j' = θ * 2 ^ (n % 2) * 4 ^ i * 3 ^ j' by
      rw [pow_add, pow_mul]; norm_num; ring] at this
  exact (EW_le_pairing h0 h1 n g hg θ).trans (ex_pcR_le hL1 hL hH' h0 h1)

/-- **Theorem C (i), type form, at any real frequency.**  Under the height hypothesis of
`heightDecay_bernoulli`, for `0 < n`, `k ≤ n`:
`|Σ_{w ∈ V_{n,k}} e(θ c_w)| ≤ (n+1)·C(n,k)·(1 − 2(k/n)(1−k/n)(1 − cos(π/54)))^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`. -/
theorem heightDecay_type {θ η : ℝ} {n m L k : ℕ} (hL1 : 1 ≤ L)
    (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ a < n, ∀ j < m, ∀ z : ℤ, η ≤ |θ * 2 ^ a * 3 ^ j - z|)
    (hn : 0 < n) (hk : k ≤ n) :
    ‖Phi n k θ‖ ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        (min (n / 2) ((m + 1) / 2) / L) := by
  set p : ℝ := (k : ℝ) / n with hpdef
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 : 0 ≤ p := by positivity
  have h1 : p ≤ 1 := by rw [hpdef, div_le_one hnR]; exact_mod_cast hk
  set B := (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^
    (min (n / 2) ((m + 1) / 2) / L)
  set w : ℝ := p ^ k * (1 - p) ^ (n - k)
  have hw0 : 0 ≤ w := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hG := heightDecay_bernoulli hL1 hL hH h0 h1
    (fun m => if m = k then 1 else 0) (fun m => by split_ifs <;> simp)
  rw [EW_indicator, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0] at hG
  have ht := one_le_tilt hn hk
  rw [← hpdef] at ht
  have hK : 0 ≤ ((n : ℝ) + 1) * n.choose k := by positivity
  calc ‖Phi n k θ‖ ≤ ‖Phi n k θ‖ * (((n : ℝ) + 1) * n.choose k * w) := by
        refine le_mul_of_one_le_right (norm_nonneg _) ?_
        simpa [w, mul_assoc] using ht
    _ = ((n : ℝ) + 1) * n.choose k * (w * ‖Phi n k θ‖) := by ring
    _ ≤ ((n : ℝ) + 1) * n.choose k * B := mul_le_mul_of_nonneg_left hG hK

/-! ## weyl-3J's form: `θ = ξ/3^m`, depth `H`, `L = max(1, ⌊H·log₄3 − log₄54⌋ + 2)` -/

/-- The run parameter of weyl-3J: `L(H) = max(1, ⌊H·log₄3 − log₄54⌋ + 2)`. -/
noncomputable def runLH (H : ℝ) : ℕ :=
  max 1 (⌊H * Real.logb 4 3 - Real.logb 4 54⌋ + 2).toNat

lemma one_le_runLH (H : ℝ) : 1 ≤ runLH H := le_max_left _ _

/-- `1 ≤ 54·4^{L(H)−1}·3^{−H}`. -/
lemma runLH_spec (H : ℝ) : 1 ≤ 54 * 4 ^ (runLH H - 1) * (3 : ℝ) ^ (-H) := by
  set x := H * Real.logb 4 3 - Real.logb 4 54 with hx
  have hLx : x ≤ ((runLH H - 1 : ℕ) : ℝ) := by
    have hf := Int.lt_floor_add_one x
    have h2' : (⌊x⌋ + 2).toNat ≤ runLH H := by
      unfold runLH; rw [← hx]; exact le_max_right _ _
    have hle : ⌊x⌋ + 2 ≤ (runLH H : ℤ) := by
      have := Int.self_le_toNat (⌊x⌋ + 2)
      omega
    have h1 := one_le_runLH H
    have : ((runLH H - 1 : ℕ) : ℤ) = (runLH H : ℤ) - 1 := by omega
    have h2 : (⌊x⌋ : ℝ) + 1 ≤ ((runLH H - 1 : ℕ) : ℝ) := by
      have : (⌊x⌋ : ℤ) + 1 ≤ ((runLH H - 1 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    linarith
  have h4 : (4 : ℝ) ^ x ≤ (4 : ℝ) ^ (runLH H - 1) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLx
  have h4x : (4 : ℝ) ^ x * 54 = (3 : ℝ) ^ H := by
    rw [hx, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      mul_comm H, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
    field_simp
  have h3 : (3 : ℝ) ^ H * (3 : ℝ) ^ (-H) = 1 := by
    rw [← Real.rpow_add (by norm_num)]; simp
  have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (-H) := by positivity
  calc (1 : ℝ) = (4 : ℝ) ^ x * 54 * (3 : ℝ) ^ (-H) := by rw [h4x, h3]
    _ ≤ (4 : ℝ) ^ (runLH H - 1) * 54 * (3 : ℝ) ^ (-H) := by gcongr
    _ = _ := by ring

/-- **Theorem C (weyl-3J §3), type form.**  Let `ξ ∈ ℤ`, `m ≥ 0`, `H ∈ ℝ`, and suppose
`|ξ·2^a/3^r − z| ≥ 3^{−H}` for all `a < n`, `1 ≤ r ≤ m`, `z ∈ ℤ` (i.e. `H ≥ H_{n,m}(ξ)`).  With
`L = max(1, ⌊H·log₄3 − log₄54⌋ + 2)`, `p = k/n`, `a_p = 2p(1−p)(1 − cos(π/54))`:
`|Σ_{w ∈ V_{n,k}} e(ξ c_w/3^m)| ≤ (n+1)·C(n,k)·(1 − a_p)^{⌊min(⌊n/2⌋,⌈m/2⌉)/L⌋}`. -/
theorem theoremC {ξ : ℤ} {n m k : ℕ} {H : ℝ}
    (hH : ∀ a < n, ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ z : ℤ,
      (3 : ℝ) ^ (-H) ≤ |(ξ : ℝ) * 2 ^ a / 3 ^ r - z|)
    (hn : 0 < n) (hk : k ≤ n) :
    ‖Phi n k ((ξ : ℝ) / 3 ^ m)‖ ≤ ((n : ℝ) + 1) * n.choose k *
      (1 - 2 * ((k : ℝ) / n) * (1 - (k : ℝ) / n) * (1 - Real.cos (Real.pi / 54))) ^
        (min (n / 2) ((m + 1) / 2) / runLH H) := by
  refine heightDecay_type (one_le_runLH H) (runLH_spec H) ?_ hn hk
  intro a ha j hj z
  have := hH a ha (m - j) (by omega) (by omega) z
  have e : (ξ : ℝ) / 3 ^ m * 2 ^ a * 3 ^ j = (ξ : ℝ) * 2 ^ a / 3 ^ (m - j) := by
    rw [show m = (m - j) + j by omega, pow_add, show m - j + j - j = m - j by omega]
    field_simp
  rwa [e]

/-- **Theorem C, Bernoulli form** in weyl-3J's parametrisation. -/
theorem theoremC_bernoulli {ξ : ℤ} {n m : ℕ} {H : ℝ}
    (hH : ∀ a < n, ∀ r : ℕ, 1 ≤ r → r ≤ m → ∀ z : ℤ,
      (3 : ℝ) ^ (-H) ≤ |(ξ : ℝ) * 2 ^ a / 3 ^ r - z|)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (g : ℕ → ℂ) (hg : ∀ k, ‖g k‖ ≤ 1) :
    ‖EW p n g ((ξ : ℝ) / 3 ^ m)‖ ≤ (1 - 2 * p * (1 - p) * (1 - Real.cos (Real.pi / 54))) ^
      (min (n / 2) ((m + 1) / 2) / runLH H) := by
  refine heightDecay_bernoulli (one_le_runLH H) (runLH_spec H) ?_ h0 h1 g hg
  intro a ha j hj z
  have := hH a ha (m - j) (by omega) (by omega) z
  have e : (ξ : ℝ) / 3 ^ m * 2 ^ a * 3 ^ j = (ξ : ℝ) * 2 ^ a / 3 ^ (m - j) := by
    rw [show m = (m - j) + j by omega, pow_add, show m - j + j - j = m - j by omega]
    field_simp
  rwa [e]

/-! ## The pairing on swap-closed sets (weyl-3J Theorem C(ii), first step) -/

/-- Swap the two letters of a block (`01 ↔ 10`; `00`, `11` fixed). -/
def swapB (b : Bool × Bool) : Bool × Bool := (b.2, b.1)

/-- Swap the letters of block `i` of a list of blocks. -/
def swapAt : ℕ → List (Bool × Bool) → List (Bool × Bool)
  | _, [] => []
  | 0, b :: l => swapB b :: l
  | i + 1, b :: l => b :: swapAt i l

lemma onesL_swapAt : ∀ (i : ℕ) (l : List (Bool × Bool)), onesL (swapAt i l) = onesL l
  | i, [] => by cases i <;> rfl
  | 0, b :: l => by
    obtain ⟨x, y⟩ := b
    simp only [swapAt, swapB, onesL]; omega
  | i + 1, b :: l => by simp only [swapAt, onesL, onesL_swapAt i l]

lemma pcR_nonneg : ∀ (θ : ℝ) (l : List (Bool × Bool)), 0 ≤ pcR θ l
  | _, [] => by simp [pcR]
  | θ, b :: l => by
    simp only [pcR]
    have := pcR_nonneg (4 * θ) l
    split_ifs <;> positivity

/-- **The pairing inequality for swap-invariant weights.**  If `F` is invariant under the swap
`01 ↔ 10` in every block and `‖F‖ ≤ ρ` pointwise, then under Bernoulli(`p`) blocks
`|E_p[F(l)·e(θ c_{flat l})]| ≤ E_p[ρ(l)·Π_{mixed i}|cos(π θ 4^i 3^{j_i})|]`.  (For `F = ρ = 1_S`,
`S` swap-closed: `|Σ_{w∈S} P_p(w) e(θc_w)| ≤ Σ_{w∈S} P_p(w) Π_{mixed}|cos π x_i|`.) -/
theorem pairing_swap {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (N : ℕ) :
    ∀ (θ : ℝ) (F : List (Bool × Bool) → ℂ) (ρ : List (Bool × Bool) → ℝ),
      (∀ l, ‖F l‖ ≤ ρ l) → (∀ i l, F (swapAt i l) = F l) →
      ‖ExC (μp p) N (fun l => F l * eC (θ * (cw (flat l) : ℝ)))‖ ≤
        Ex (μp p) N (fun l => ρ l * pcR θ l) := by
  induction N with
  | zero =>
    intro θ F ρ hF _
    simpa [ExC, Ex, flat, cw, pcR, eC_zero] using hF []
  | succ N ih =>
    intro θ F ρ hF hsw
    simp only [ExC, Ex]
    set ψ : List (Bool × Bool) → ℂ := fun l =>
      ∑ b, (μp p b : ℂ) * (F (b :: l) * eC (θ * ((3 : ℝ) ^ onesL l * (cb b : ℝ)))) with hψ
    set ρ' : List (Bool × Bool) → ℝ := fun l => ∑ b, μp p b * (ρ (b :: l) *
        (if mixedB b then |Real.cos (Real.pi * (θ * 3 ^ onesL l))| else 1)) with hρ'
    have hL : ExC (μp p) N (fun l => ∑ b, (μp p b : ℂ) *
          (F (b :: l) * eC (θ * (cw (flat (b :: l)) : ℝ)))) =
        ExC (μp p) N (fun l => ψ l * eC ((4 * θ) * (cw (flat l) : ℝ))) := by
      apply ExC_congr; intro l _
      rw [hψ, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      rw [cw_flat_cons, mul_assoc, mul_assoc, ← eC_add]
      congr 3
      push_cast; ring
    have hR : Ex (μp p) N (fun l => ∑ b, μp p b * (ρ (b :: l) * pcR θ (b :: l))) =
        Ex (μp p) N (fun l => ρ' l * pcR (4 * θ) l) := by
      apply Ex_congr; intro l _
      rw [hρ', Finset.sum_mul]
      apply Finset.sum_congr rfl; intro b _
      simp only [pcR]
      ring
    rw [hL, hR]
    refine ih (4 * θ) ψ ρ' ?_ ?_
    · intro l
      set x := θ * (3 : ℝ) ^ onesL l with hx
      have hsw0 : F ((false, true) :: l) = F ((true, false) :: l) := hsw 0 ((true, false) :: l)
      have hψl : ψ l = ((1 - p) ^ 2 : ℝ) * F ((false, false) :: l) +
          ((p * (1 - p) : ℝ) : ℂ) * F ((true, false) :: l) * (eC x + eC (2 * x)) +
          ((p ^ 2 : ℝ) : ℂ) * F ((true, true) :: l) * eC (5 * x) := by
        simp only [hψ, Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton,
          reduceCtorEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, μp, cb, cw,
          hsw0]
        simp [eC_zero]
        rw [show θ * (3 ^ onesL l * 5) = 5 * x by rw [hx]; ring,
          show θ * (3 ^ onesL l * 2) = 2 * x by rw [hx]; ring, ← hx]
        ring
      have hρl : ρ' l = (1 - p) ^ 2 * ρ ((false, false) :: l) +
          p * (1 - p) * (ρ ((true, false) :: l) + ρ ((false, true) :: l)) *
            |Real.cos (Real.pi * x)| + p ^ 2 * ρ ((true, true) :: l) := by
        simp only [hρ', Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton,
          reduceCtorEq, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, μp, mixedB]
        simp only [← hx]
        simp
        ring
      rw [hψl, hρl]
      have hq : 0 ≤ 1 - p := by linarith
      have hc := norm_eC_add_eC_two x
      have hA : ‖(((1 - p) ^ 2 : ℝ) : ℂ) * F ((false, false) :: l)‖ ≤
          (1 - p) ^ 2 * ρ ((false, false) :: l) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hF _) (by positivity)
      have hB : ‖((p * (1 - p) : ℝ) : ℂ) * F ((true, false) :: l) * (eC x + eC (2 * x))‖ ≤
          p * (1 - p) * (ρ ((true, false) :: l) + ρ ((false, true) :: l)) *
            |Real.cos (Real.pi * x)| := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hc]
        have h2 : 2 * ‖F ((true, false) :: l)‖ ≤
            ρ ((true, false) :: l) + ρ ((false, true) :: l) := by
          have := hF ((true, false) :: l)
          have := hF ((false, true) :: l)
          rw [hsw0] at this
          linarith
        have hcos := abs_nonneg (Real.cos (Real.pi * x))
        have hpp : 0 ≤ p * (1 - p) := by positivity
        calc p * (1 - p) * ‖F ((true, false) :: l)‖ * (2 * |Real.cos (Real.pi * x)|)
            = p * (1 - p) * (2 * ‖F ((true, false) :: l)‖) * |Real.cos (Real.pi * x)| := by ring
          _ ≤ _ := by gcongr
      have hC : ‖((p ^ 2 : ℝ) : ℂ) * F ((true, true) :: l) * eC (5 * x)‖ ≤
          p ^ 2 * ρ ((true, true) :: l) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_eC,
          mul_one]
        exact mul_le_mul_of_nonneg_left (hF _) (by positivity)
      exact (norm_add₃_le).trans (by linarith)
    · intro i l
      simp only [hψ, onesL_swapAt]
      apply Finset.sum_congr rfl; intro b _
      rw [show b :: swapAt i l = swapAt (i + 1) (b :: l) from rfl, hsw]

/-- `μp`-weight of a list of blocks: `p^{ones}(1−p)^{2N − ones}`. -/
lemma prod_map_μp (p : ℝ) (l : List (Bool × Bool)) :
    (l.map (μp p)).prod = p ^ onesL l * (1 - p) ^ (2 * l.length - onesL l) := by
  have h1 : (l.map (μp p)).prod = ((flat l).map (bern p)).prod := by
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.map_cons, List.prod_cons, flat, ih, μp, bern]; ring
  rw [h1, prod_map_bern, count_flat]
  have := List.count_true_add_count_false (flat l)
  rw [flat_length, count_flat] at this
  rw [show (flat l).count false = 2 * l.length - onesL l by omega]

/-- A set of block lists is swap-closed if it is invariant under every block swap. -/
def SwapClosed (S : List (Bool × Bool) → Prop) : Prop := ∀ i l, S (swapAt i l) ↔ S l

open Classical in
/-- **Theorem C on swap-closed sets** (weyl-3J C(ii), the part before the ballot count).  Let
`S` be a swap-closed set of lists of `N` blocks (words of even length `n = 2N`), `0 < N`,
`k ≤ 2N`, and the height hypothesis of `heightDecay_type` for `n = 2N`.  Then
`|Σ_{w ∈ S, k(w) = k} e(θ c_w)| ≤ (2N+1)·C(2N,k)·(1 − a_{k/2N})^{⌊min(N,⌈m/2⌉)/L⌋}`. -/
theorem swapClosed_type {S : List (Bool × Bool) → Prop} (hS : SwapClosed S)
    {θ η : ℝ} {N m L k : ℕ} (hL1 : 1 ≤ L) (hL : 1 ≤ 54 * 4 ^ (L - 1) * η)
    (hH : ∀ a < 2 * N, ∀ j < m, ∀ z : ℤ, η ≤ |θ * 2 ^ a * 3 ^ j - z|)
    (hN : 0 < N) (hk : k ≤ 2 * N) :
    ‖∑ v : Fin N → Bool × Bool,
        (if S (List.ofFn v) ∧ onesL (List.ofFn v) = k then
          eC (θ * (cw (flat (List.ofFn v)) : ℝ)) else 0)‖ ≤
      ((2 * N : ℕ) + 1 : ℝ) * (2 * N).choose k *
        (1 - 2 * ((k : ℝ) / (2 * N : ℕ)) * (1 - (k : ℝ) / (2 * N : ℕ)) *
          (1 - Real.cos (Real.pi / 54))) ^ (min N ((m + 1) / 2) / L) := by
  set n := 2 * N with hn
  set p : ℝ := (k : ℝ) / n with hpdef
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have h0 : 0 ≤ p := by positivity
  have h1 : p ≤ 1 := by rw [hpdef, div_le_one hnR]; exact_mod_cast hk
  set w : ℝ := p ^ k * (1 - p) ^ (n - k) with hw
  have hw0 : 0 ≤ w := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  set Φ := ∑ v : Fin N → Bool × Bool,
    (if S (List.ofFn v) ∧ onesL (List.ofFn v) = k then
      eC (θ * (cw (flat (List.ofFn v)) : ℝ)) else 0) with hΦ
  set F : List (Bool × Bool) → ℂ := fun l => if S l ∧ onesL l = k then 1 else 0 with hF
  set ρ : List (Bool × Bool) → ℝ := fun l => if S l ∧ onesL l = k then 1 else 0 with hρ
  have hFρ : ∀ l, ‖F l‖ ≤ ρ l := fun l => by simp only [hF, hρ]; split_ifs <;> simp
  have hFsw : ∀ i l, F (swapAt i l) = F l := fun i l => by
    simp only [hF, hS i l, onesL_swapAt]
  have hP := pairing_swap h0 h1 N θ F ρ hFρ hFsw
  have hE : ExC (μp p) N (fun l => F l * eC (θ * (cw (flat l) : ℝ))) = (w : ℂ) * Φ := by
    rw [ExC_eq_sum, hΦ, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [prod_map_μp, List.length_ofFn]
    simp only [hF]
    split_ifs with h
    · rw [h.2, hw]; push_cast; ring
    · simp
  have hRHS : Ex (μp p) N (fun l => ρ l * pcR θ l) ≤ Ex (μp p) N (pcR θ) :=
    Ex_mono (μp_nonneg h0 h1) N (fun l _ => by
      have := pcR_nonneg θ l
      simp only [hρ]; split_ifs <;> linarith)
  have hH' : ∀ i < N, ∀ j' < m, ∀ z : ℤ, η ≤ |θ * 4 ^ i * 3 ^ j' - z| := by
    intro i hi j' hj' z
    have := hH (2 * i) (by omega) j' hj' z
    rwa [show θ * 2 ^ (2 * i) * 3 ^ j' = θ * 4 ^ i * 3 ^ j' by
      rw [pow_mul]; norm_num] at this
  have hG := (hP.trans hRHS).trans (ex_pcR_le hL1 hL hH' h0 h1)
  rw [hE, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw0] at hG
  have ht := one_le_tilt hn0 hk
  rw [← hpdef] at ht
  have hK : 0 ≤ ((n : ℝ) + 1) * n.choose k := by positivity
  calc ‖Φ‖ ≤ ‖Φ‖ * (((n : ℝ) + 1) * n.choose k * w) := by
        refine le_mul_of_one_le_right (norm_nonneg _) ?_
        simpa [w, mul_assoc] using ht
    _ = ((n : ℝ) + 1) * n.choose k * (w * ‖Φ‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hG hK

end CollatzConjecture.Ledger.CoherentHeightDecay
