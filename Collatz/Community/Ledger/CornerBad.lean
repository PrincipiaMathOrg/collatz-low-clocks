import Mathlib
import Collatz.Community.Ledger.CarryOneStep
import Collatz.Community.Ledger.CarryPhaseLink

/-!
# CornerBad: Lemma C (badness as a small CRT lift), the episode invariant, corner bound

hlpp.md §2 / critic-172 §2. For the landed phase lattice
`phase δ L m = resid δ L m / 2^L` (`resid = δ·3^{-m} mod 2^L`) and the landed strict `Bad`:

* `bad_iff_exists_lift` (Lemma C): `Bad k (phase δ L m) ↔ ∃ N : ℤ, 3^m ∣ N ∧ 2^L ∣ N − δ ∧
  |N|·3^k < 3^m·2^L` (no hypothesis on δ, k, L).
* `lift_unique` (k ≥ 1), `bad_iff_existsUnique_lift`, `lift_ne_zero` (δ odd, L ≥ 1).
* `lift_edge_eq` / `episode_invariant` (k ≥ 3, L ≥ 2, s ≤ 2): the lifts at `(L, m)` and
  `(L − 2, m + s)` coincide (critic-172's short proof: |N − N′|·3^k < 13·3^m·2^{L−2}).
* `corner_rows_bound`, `corner_path_bound`: a set of same-parity rows `R`, each carrying a node
  `(L, mf L)` of the corner of `N`, satisfies `4^{|R|−1}·3^k·|N| < 3^{v₃ N}·2^{v₂(N−δ)}`
  (integer form of `|path ∩ C(N)| ≤ ⌊(log₃ S(N) − k)/log₃ 4⌋ + 1`, in fact `< … + 1` strictly).
* `excess`, `corner_path_bound_log`: the log form `|R| − 1 ≤ ⌊(log₃ S(N) − k)/log₃ 4⌋`.
-/

namespace CollatzConjecture.CornerBad

open CollatzConjecture.CarryPhaseLattice CollatzConjecture.CarryOneStep

/-- `N` is a lift of the node `(L, m)` at level `k`: `3^m ∣ N`, `2^L ∣ N − δ`,
`|N|·3^k < 3^m·2^L`. -/
def IsLift (δ : ℤ) (k L m : ℕ) (N : ℤ) : Prop :=
  (3 : ℤ) ^ m ∣ N ∧ (2 : ℤ) ^ L ∣ N - δ ∧ |N| * 3 ^ k < 3 ^ m * 2 ^ L

/-- `Bad k (u / 2^L)` iff some `w ≡ u (mod 2^L)` has `|w|·3^k < 2^L`. -/
theorem bad_div_iff (k L : ℕ) (u : ℤ) :
    Bad k ((u : ℚ) / 2 ^ L) ↔ ∃ w : ℤ, (2 : ℤ) ^ L ∣ w - u ∧ |w| * 3 ^ k < 2 ^ L := by
  have h2 : (0 : ℚ) < 2 ^ L := by positivity
  have h3 : (0 : ℚ) < 3 ^ k := by positivity
  have key : ∀ q : ℤ, |(u : ℚ) / 2 ^ L - q| < 1 / 3 ^ k ↔
      |u - q * 2 ^ L| * 3 ^ k < (2 : ℤ) ^ L := by
    intro q
    have e : (u : ℚ) / 2 ^ L - q = ((u - q * 2 ^ L : ℤ) : ℚ) / 2 ^ L := by
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos h2, div_lt_div_iff₀ h2 h3, one_mul]
    constructor
    · intro h; exact_mod_cast h
    · intro h; exact_mod_cast h
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨u - q * 2 ^ L, ⟨-q, by ring⟩, (key q).1 hq⟩
  · rintro ⟨w, ⟨c, hc⟩, hw⟩
    refine ⟨-c, (key (-c)).2 ?_⟩
    have : u - -c * 2 ^ L = w := by linarith
    rwa [this]

/-- **Lemma C.** Node `(L, m)` is bad iff it has a small CRT lift `N`. -/
theorem bad_iff_exists_lift (δ : ℤ) (k L m : ℕ) :
    Bad k (phase δ L m) ↔ ∃ N : ℤ, IsLift δ k L m N := by
  unfold phase
  rw [bad_div_iff]
  have hs : (2 : ℤ) ^ L ∣ 3 ^ m * resid δ L m - δ := (resid_spec δ L m).symm.dvd
  have h3m : (0 : ℤ) < 3 ^ m := by positivity
  constructor
  · rintro ⟨w, hw, hlt⟩
    refine ⟨3 ^ m * w, dvd_mul_right _ _, ?_, ?_⟩
    · have e : 3 ^ m * w - δ = 3 ^ m * (w - resid δ L m) + (3 ^ m * resid δ L m - δ) := by ring
      rw [e]; exact dvd_add (dvd_mul_of_dvd_right hw _) hs
    · rw [abs_mul, abs_of_pos h3m, mul_assoc]
      exact mul_lt_mul_of_pos_left hlt h3m
  · rintro ⟨N, ⟨w, rfl⟩, hd, hlt⟩
    refine ⟨w, ?_, ?_⟩
    · have h : (2 : ℤ) ^ L ∣ 3 ^ m * (w - resid δ L m) := by
        have e : 3 ^ m * (w - resid δ L m) = (3 ^ m * w - δ) - (3 ^ m * resid δ L m - δ) := by
          ring
        rw [e]; exact dvd_sub hd hs
      exact (isCoprime_pow m L).symm.dvd_of_dvd_mul_left h
    · rw [abs_mul, abs_of_pos h3m, mul_assoc] at hlt
      exact lt_of_mul_lt_mul_left hlt h3m.le

/-- Two integers congruent modulo `A` with `|N| + |N'| < A` are equal. -/
theorem eq_of_dvd_sub_of_abs_add_lt {N N' A : ℤ} (hd : A ∣ N - N') (hlt : |N| + |N'| < A) :
    N = N' := by
  have : |N - N'| < A := lt_of_le_of_lt (abs_sub _ _) hlt
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd this)

/-- Uniqueness of the lift (`k ≥ 1`). -/
theorem lift_unique {δ : ℤ} {k L m : ℕ} (hk : 1 ≤ k) {N N' : ℤ}
    (h1 : IsLift δ k L m N) (h2 : IsLift δ k L m N') : N = N' := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  apply eq_of_dvd_sub_of_abs_add_lt (A := 3 ^ m * 2 ^ L)
  · refine (isCoprime_pow m L).mul_dvd (dvd_sub a1 a2) ?_
    have e : N - N' = (N - δ) - (N' - δ) := by ring
    rw [e]; exact dvd_sub b1 b2
  · have ht : (3 : ℤ) ≤ 3 ^ k := by
      calc (3 : ℤ) = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hX : (0 : ℤ) < 3 ^ m * 2 ^ L := by positivity
    nlinarith [abs_nonneg N, abs_nonneg N']

/-- Lemma C with uniqueness: for `k ≥ 1` the bad nodes are exactly the nodes with a unique lift;
so the bad set is the disjoint union of the corners `{(L, m) : IsLift δ k L m N}`. -/
theorem bad_iff_existsUnique_lift (δ : ℤ) {k : ℕ} (hk : 1 ≤ k) (L m : ℕ) :
    Bad k (phase δ L m) ↔ ∃! N : ℤ, IsLift δ k L m N := by
  rw [bad_iff_exists_lift]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N, hN, fun N' hN' => lift_unique hk hN' hN⟩
  · rintro ⟨N, hN, -⟩
    exact ⟨N, hN⟩

/-- The lift is nonzero when `δ` is odd and `L ≥ 1`. -/
theorem lift_ne_zero {δ : ℤ} (hδ : Odd δ) {k L m : ℕ} (hL : 1 ≤ L) {N : ℤ}
    (h : IsLift δ k L m N) : N ≠ 0 := by
  rintro rfl
  have h2 : (2 : ℤ) ∣ 0 - δ := (dvd_pow_self 2 (by omega)).trans h.2.1
  rw [zero_sub, dvd_neg] at h2
  exact (Int.not_even_iff_odd.mpr hδ) (even_iff_two_dvd.mpr h2)

/-- **Episode invariant** (critic-172's short proof). For `k ≥ 3`, `L ≥ 2`, `s ≤ 2`, the lifts at
`(L, m)` and at the child `(L − 2, m + s)` coincide. -/
theorem lift_edge_eq {δ : ℤ} {k L m s : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (hs : s ≤ 2) {N N' : ℤ}
    (h1 : IsLift δ k L m N) (h2 : IsLift δ k (L - 2) (m + s) N') : N = N' := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  have hL' : (2 : ℤ) ^ L = 4 * 2 ^ (L - 2) := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  have hm' : (3 : ℤ) ^ (m + s) ≤ 9 * 3 ^ m := by
    rw [pow_add]
    have : (3 : ℤ) ^ s ≤ 3 ^ 2 := pow_le_pow_right₀ (by norm_num) hs
    nlinarith [pow_pos (show (0 : ℤ) < 3 by norm_num) m]
  have ht : (27 : ℤ) ≤ 3 ^ k := by
    calc (27 : ℤ) = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  apply eq_of_dvd_sub_of_abs_add_lt (A := 3 ^ m * 2 ^ (L - 2))
  · refine (isCoprime_pow m (L - 2)).mul_dvd ?_ ?_
    · exact dvd_sub a1 ((pow_dvd_pow 3 (Nat.le_add_right m s)).trans a2)
    · have e : N - N' = (N - δ) - (N' - δ) := by ring
      rw [e]
      exact dvd_sub ((pow_dvd_pow 2 (Nat.sub_le L 2)).trans b1) b2
  · set C : ℤ := 3 ^ m
    set B : ℤ := 2 ^ (L - 2)
    have hC : 0 < C := by positivity
    have hB : 0 < B := by positivity
    rw [hL'] at c1
    have c2' : |N'| * 3 ^ k < 9 * C * B := by
      calc |N'| * 3 ^ k < 3 ^ (m + s) * B := c2
        _ ≤ 9 * C * B := by nlinarith
    have hsum : (|N| + |N'|) * 3 ^ k < 13 * (C * B) := by nlinarith
    have hCB : 0 < C * B := by positivity
    nlinarith [abs_nonneg N, abs_nonneg N']

/-- **Episode invariant, bad-node form.** For `k ≥ 3`, if `(L, m)` and its child `(L − 2, m + s)`
(`s ≤ 2`) are both bad, then one integer `N` lifts both. -/
theorem episode_invariant {δ : ℤ} {k L m s : ℕ} (hk : 3 ≤ k) (hL : 2 ≤ L) (hs : s ≤ 2)
    (h1 : Bad k (phase δ L m)) (h2 : Bad k (phase δ (L - 2) (m + s))) :
    ∃ N : ℤ, IsLift δ k L m N ∧ IsLift δ k (L - 2) (m + s) N := by
  obtain ⟨N, hN⟩ := (bad_iff_exists_lift δ k L m).1 h1
  obtain ⟨N', hN'⟩ := (bad_iff_exists_lift δ k (L - 2) (m + s)).1 h2
  obtain rfl := lift_edge_eq hk hL hs hN hN'
  exact ⟨N, hN, hN'⟩

/-- Rows of one parity inside `[L₀, b]` number at most `(b − L₀)/2 + 1`. -/
theorem card_rows_le {R : Finset ℕ} {par L₀ b : ℕ} (hpar : ∀ L ∈ R, L % 2 = par)
    (hlo : ∀ L ∈ R, L₀ ≤ L) (hb : ∀ L ∈ R, L ≤ b) : R.card ≤ (b - L₀) / 2 + 1 := by
  have := Finset.card_le_card_of_injOn (fun L => (L - L₀) / 2) (t := Finset.range ((b - L₀) / 2 + 1))
    (s := R) ?_ ?_
  · simpa using this
  · intro L hL
    have := hb L hL
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  · intro L hL L' hL' he
    have h1 := hpar L hL; have h2 := hpar L' hL'
    have h3 := hlo L hL; have h4 := hlo L' hL'
    simp only at he
    omega

/-- **Corner bound, integer form.** Let `R` be a nonempty set of rows of one parity, each row `L`
carrying a node `(L, mf L)` lifted by the same `N`; let `a ≥ mf L` and `b ≥ L` on `R`. Then
`4^{|R|−1}·3^k·|N| < 3^a·2^b`. -/
theorem corner_rows_bound {δ N : ℤ} {k a b par : ℕ} (R : Finset ℕ) (hR : R.Nonempty)
    (mf : ℕ → ℕ) (hpar : ∀ L ∈ R, L % 2 = par) (hlift : ∀ L ∈ R, IsLift δ k L (mf L) N)
    (ha : ∀ L ∈ R, mf L ≤ a) (hb : ∀ L ∈ R, L ≤ b) :
    4 ^ (R.card - 1) * 3 ^ k * |N| < 3 ^ a * 2 ^ b := by
  set L₀ := R.min' hR
  have hL₀ : L₀ ∈ R := R.min'_mem hR
  have hlo : ∀ L ∈ R, L₀ ≤ L := fun L hL => R.min'_le L hL
  have hcard := card_rows_le hpar hlo hb
  have hb0 := hb L₀ hL₀
  have hexp : L₀ + 2 * (R.card - 1) ≤ b := by omega
  have hlt := (hlift L₀ hL₀).2.2
  have h3 : (3 : ℤ) ^ mf L₀ ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) (ha L₀ hL₀)
  have h4 : (0 : ℤ) < 4 ^ (R.card - 1) := by positivity
  calc 4 ^ (R.card - 1) * 3 ^ k * |N| = 4 ^ (R.card - 1) * (|N| * 3 ^ k) := by ring
    _ < 4 ^ (R.card - 1) * (3 ^ mf L₀ * 2 ^ L₀) := mul_lt_mul_of_pos_left hlt h4
    _ ≤ 4 ^ (R.card - 1) * (3 ^ a * 2 ^ L₀) := by
        apply mul_le_mul_of_nonneg_left _ h4.le
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = 3 ^ a * 2 ^ (L₀ + 2 * (R.card - 1)) := by
        rw [pow_add, pow_mul]; norm_num; ring
    _ ≤ 3 ^ a * 2 ^ b := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_right₀ (by norm_num) hexp

/-- Corner membership via valuations (`N ≠ 0`, `N ≠ δ`): `IsLift δ k L m N` iff
`m ≤ v₃(N)`, `L ≤ v₂(N − δ)` and `3^k·|N| < 3^m·2^L`. -/
theorem isLift_iff_corner {δ N : ℤ} (hN : N ≠ 0) (hNδ : N ≠ δ) (k L m : ℕ) :
    IsLift δ k L m N ↔
      m ≤ padicValInt 3 N ∧ L ≤ padicValInt 2 (N - δ) ∧ |N| * 3 ^ k < 3 ^ m * 2 ^ L := by
  have e3 := padicValInt_dvd_iff_of_ne_one (p := 3) (by norm_num) m N
  have e2 := padicValInt_dvd_iff_of_ne_one (p := 2) (by norm_num) L (N - δ)
  have hNδ' : N - δ ≠ 0 := sub_ne_zero.mpr hNδ
  push_cast at e3 e2
  unfold IsLift
  rw [e3, e2]
  simp [hN, hNδ']

/-- **Corner bound** (hlpp.md "per-path cost"; integer form). If `N ≠ 0`, `N ≠ δ`, and a set `R`
of same-parity rows each carries a node `(L, mf L)` of the corner `C(N)`, then
`4^{|R|−1}·3^k·|N| < 3^{v₃ N}·2^{v₂(N−δ)}`, i.e. `4^{|R|−1}·3^k < S(N)`. -/
theorem corner_path_bound {δ N : ℤ} {k par : ℕ} (hN : N ≠ 0) (hNδ : N ≠ δ) (R : Finset ℕ)
    (hR : R.Nonempty) (mf : ℕ → ℕ) (hpar : ∀ L ∈ R, L % 2 = par)
    (hlift : ∀ L ∈ R, IsLift δ k L (mf L) N) :
    4 ^ (R.card - 1) * 3 ^ k * |N| < 3 ^ padicValInt 3 N * 2 ^ padicValInt 2 (N - δ) :=
  corner_rows_bound R hR mf hpar hlift
    (fun L hL => ((isLift_iff_corner hN hNδ k L (mf L)).1 (hlift L hL)).1)
    (fun L hL => ((isLift_iff_corner hN hNδ k L (mf L)).1 (hlift L hL)).2.1)

/-- The `{2,3}`-excess `S(N) = 3^{v₃ N}·2^{v₂(N−δ)}/|N|` of `N(N − δ)`. -/
noncomputable def excess (δ N : ℤ) : ℝ :=
  ((3 : ℝ) ^ padicValInt 3 N * 2 ^ padicValInt 2 (N - δ)) / |(N : ℝ)|

/-- **Corner bound, log form** (hlpp.md): a path meets `C(N)` in at most
`⌊(log₃ S(N) − k)/log₃ 4⌋ + 1` nodes (stated as `|R| − 1 ≤ ⌊…⌋`). -/
theorem corner_path_bound_log {δ N : ℤ} {k par : ℕ} (hN : N ≠ 0) (hNδ : N ≠ δ) (R : Finset ℕ)
    (hR : R.Nonempty) (mf : ℕ → ℕ) (hpar : ∀ L ∈ R, L % 2 = par)
    (hlift : ∀ L ∈ R, IsLift δ k L (mf L) N) :
    (R.card : ℤ) - 1 ≤ ⌊(Real.logb 3 (excess δ N) - k) / Real.logb 3 4⌋ := by
  have hI := corner_path_bound hN hNδ R hR mf hpar hlift
  have hc : 1 ≤ R.card := Finset.card_pos.mpr hR
  set r := R.card - 1 with hr
  have hrz : (R.card : ℤ) - 1 = (r : ℤ) := by omega
  rw [hrz]
  have hIR : (4 : ℝ) ^ r * 3 ^ k * |(N : ℝ)| <
      (3 : ℝ) ^ padicValInt 3 N * 2 ^ padicValInt 2 (N - δ) := by
    have := (Int.cast_lt (R := ℝ)).2 hI
    push_cast at this
    exact this
  have hNpos : (0 : ℝ) < |(N : ℝ)| := abs_pos.mpr (by exact_mod_cast hN)
  have hS : (4 : ℝ) ^ r * 3 ^ k < excess δ N := by
    unfold excess
    rw [lt_div_iff₀ hNpos]; exact hIR
  have hpos : (0 : ℝ) < 4 ^ r * 3 ^ k := by positivity
  have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 3) hpos hS
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 3), mul_one] at hlog
  have h4 : 0 < Real.logb 3 4 := Real.logb_pos (by norm_num) (by norm_num)
  apply Int.le_floor.mpr
  push_cast
  rw [le_div_iff₀ h4]
  linarith

end CollatzConjecture.CornerBad

#print axioms CollatzConjecture.CornerBad.bad_iff_exists_lift
#print axioms CollatzConjecture.CornerBad.bad_iff_existsUnique_lift
#print axioms CollatzConjecture.CornerBad.lift_ne_zero
#print axioms CollatzConjecture.CornerBad.episode_invariant
#print axioms CollatzConjecture.CornerBad.corner_path_bound
#print axioms CollatzConjecture.CornerBad.corner_path_bound_log
