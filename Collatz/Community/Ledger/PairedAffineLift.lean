import Mathlib
import Collatz.Community.Ledger.PairedAffineMerger
import Collatz.Community.Ledger.LowerArmOfMerged

/-!
# Finite lemmas of the L12 lower-arm bound: Terras concordance, the E3 lift, d = 0, floors

L12 (drop route toward `noDivergentOrbit`, lower arm) bounds the row-zero band members whose
lower arm does not drop and does not merge, `#{¬LowerDrops 0 b B ∧ ¬Merged b B}`, using the
paired tilt of `PairedAffineMerger`. This file formalizes the deterministic pieces of that
argument that the paper proof uses. Notation is that of `PairedAffineMerger`:
`X_j = T^j B`, `Y_j = T^j (9B − 1)`, odd counts `a_j`, `b_j`, `d = b + 2 − a`, and `e`.

* **Terras concordance** (`concordant_iff_dvd`, `concordantRun_iff`). The parities of `T^i x` and
  `T^i y` agree for all `i < k` iff `2^k ∣ y − x`. A concordant run of length `k` from depth `j`
  therefore means exactly `X_j ≡ Y_j (mod 2^k)`.
* **The E3 lift lemma** (`e3_lift`, `e3_same_class`, `e3_count`, `ell_le`). At depth `j` with
  `d ≠ 0`, put `ℓ = v₂(3^{|d|} − 1)` and take `k ≥ ℓ`. Among the lifts `B + 2^j m`, those whose
  run from depth `j` is concordant for `k` steps either do not exist or form exactly one residue
  class of `m` mod `2^{k−ℓ}`. So the next `k − ℓ` binary digits are forced, and among
  `m < 2^k` the concordant continuations number exactly `0` or `2^ℓ`. Also `2^ℓ ≤ 4|d| ≤ 4(j+2)`,
  i.e. `ℓ ≤ 2 + log₂(j + 2)`. This is the input to the exceptional event (E3) of L12, a long
  concordant run at `d ≠ 0`.
* **The `d = 0` facts** (`d0_step`, `e_eq_of_d0`, `d0_run_iff`). At `d = 0` a concordant step
  keeps `d = 0` and maps `e ↦ e' = 3^p e / 2`. Moreover `e = β_j (g_j − f_j − 1/9)`, which is the
  referee's corrected form of L12 (K5), where `f`, `g` are the paper's sums
  `f_j = Σ_{odd i<j} 1/(3α_i)`, `g_j = Σ_{odd i<j} 1/(3β_i)` with `X_j = α_j (B + f_j)` and
  `Y_j = β_j (B − 1/9 + g_j)` (`X_affine`, `Y_affine`). A concordant run of length `k` at
  `d = 0` holds iff `2^k ∣ e`, so it lasts at most `v₂(e)` steps.
* **The floor induction** (`floor_lower`, `floor_upper`, `floor_of_not_lowerDrops`,
  `floor_real`). If `B ≥ K n`, `K X_i > B` and `Y_i ≥ 4B − 1` for all `i ≤ n`, then
  `α_i ≥ 1/(2K)` (`2^i ≤ 2K·3^{a_i}`), `0 ≤ f_i ≤ 2Ki/3`, `β_i ≥ 3` (`2^i ≤ 3·3^{b_i}`) and
  `0 ≤ g_i ≤ i/9` for `i ≤ n`. Hence `a_n ≥ θn − log₃(2K)`, `b_n ≥ θn − 2` and
  `a_n + b_n ≥ 2θn − C_K` with `C_K = log₃(2K) + 2`. This is the deterministic floor of L12 (K3),
  which makes the tilt count (K2) apply to the event `¬LowerDrops 0 b B` on live sources.
-/

namespace CollatzConjecture.PairedAffineLift

open Function CollatzConjecture.PairedAffineMerger

/-! ## Terras concordance -/

/-- **Terras concordance.** The first `k` parities of the orbits of `x` and `y` agree iff
`x ≡ y (mod 2^k)`. -/
theorem concordant_iff_dvd (k : ℕ) : ∀ x y : ℕ,
    (∀ i < k, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) ↔ (2 : ℤ) ^ k ∣ (y : ℤ) - x := by
  induction k with
  | zero => intro x y; simp
  | succ k ih =>
    intro x y
    have hx := two_mul_step x
    have hy := two_mul_step y
    have hsplit : (∀ i < k + 1, shortcutStep^[i] x % 2 = shortcutStep^[i] y % 2) ↔
        x % 2 = y % 2 ∧ ∀ i < k, shortcutStep^[i] (shortcutStep x) % 2 =
          shortcutStep^[i] (shortcutStep y) % 2 := by
      constructor
      · intro h
        refine ⟨h 0 (Nat.succ_pos _), fun i hi => ?_⟩
        have := h (i + 1) (by omega)
        simpa only [iterate_succ_apply] using this
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ i => simpa only [iterate_succ_apply] using h i (by omega)
    rw [hsplit, ih]
    have h2k : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
    constructor
    · rintro ⟨hp, hd⟩
      rw [hp] at hx
      have hx' : (2 : ℤ) * (shortcutStep x : ℤ) = 3 ^ (y % 2) * x + ((y % 2 : ℕ) : ℤ) := by
        exact_mod_cast hx
      have hy' : (2 : ℤ) * (shortcutStep y : ℤ) = 3 ^ (y % 2) * y + ((y % 2 : ℕ) : ℤ) := by
        exact_mod_cast hy
      have key : (2 : ℤ) * ((shortcutStep y : ℤ) - shortcutStep x) =
          3 ^ (y % 2) * ((y : ℤ) - x) := by linear_combination hy' - hx'
      have h2 : (2 : ℤ) ^ (k + 1) ∣ 3 ^ (y % 2) * ((y : ℤ) - x) := by
        rw [← key, h2k]; exact mul_dvd_mul_left 2 hd
      have hcop : IsCoprime ((2 : ℤ) ^ (k + 1)) (3 ^ (y % 2)) := by
        apply IsCoprime.pow
        exact ⟨-1, 1, by norm_num⟩
      exact hcop.dvd_of_dvd_mul_left h2
    · intro hd
      have hp : x % 2 = y % 2 := by
        obtain ⟨c, hc⟩ := hd
        rw [h2k, mul_assoc] at hc
        generalize (2 : ℤ) ^ k * c = c' at hc
        omega
      refine ⟨hp, ?_⟩
      rw [hp] at hx
      have hx' : (2 : ℤ) * (shortcutStep x : ℤ) = 3 ^ (y % 2) * x + ((y % 2 : ℕ) : ℤ) := by
        exact_mod_cast hx
      have hy' : (2 : ℤ) * (shortcutStep y : ℤ) = 3 ^ (y % 2) * y + ((y % 2 : ℕ) : ℤ) := by
        exact_mod_cast hy
      have key : (2 : ℤ) * ((shortcutStep y : ℤ) - shortcutStep x) =
          3 ^ (y % 2) * ((y : ℤ) - x) := by linear_combination hy' - hx'
      have h2 : (2 : ℤ) * 2 ^ k ∣ 2 * ((shortcutStep y : ℤ) - shortcutStep x) := by
        rw [key, ← h2k]; exact Dvd.dvd.mul_left hd _
      exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2

/-- A concordant run of length `k` from depth `j`: the lower and upper parities agree at the
depths `j, j+1, …, j+k−1`. -/
def ConcordantRun (B j k : ℕ) : Prop := ∀ i < k, X B (j + i) % 2 = Y B (j + i) % 2

theorem X_add (B j i : ℕ) : X B (j + i) = shortcutStep^[i] (X B j) := by
  unfold X; rw [add_comm, iterate_add_apply]

theorem Y_add (B j i : ℕ) : Y B (j + i) = shortcutStep^[i] (Y B j) := by
  unfold Y; rw [add_comm, iterate_add_apply]

/-- A concordant run of length `k` from depth `j` means exactly `X_j ≡ Y_j (mod 2^k)`. -/
theorem concordantRun_iff (B j k : ℕ) :
    ConcordantRun B j k ↔ (2 : ℤ) ^ k ∣ (Y B j : ℤ) - X B j := by
  rw [← concordant_iff_dvd]
  unfold ConcordantRun
  simp only [X_add, Y_add]

/-! ## The E3 lift lemma -/

/-- `ℓ = v₂(3^{|d|} − 1)` at depth `j` (the 2-adic valuation, as Mathlib's `multiplicity`). -/
noncomputable def ellOf (B j : ℕ) : ℕ := multiplicity 2 (3 ^ (dOf B j).natAbs - 1)

/-- Characterization of `v₂`: if `2^k ∣ N` and `2^{k+1} ∤ N` (`N ≠ 0`) then `v₂(N) = k`. -/
theorem v2_eq {N k : ℕ} (hN : N ≠ 0) (h1 : 2 ^ k ∣ N) (h2 : ¬ 2 ^ (k + 1) ∣ N) :
    multiplicity 2 N = k := by
  have a : 2 ^ multiplicity 2 N ∣ N := pow_multiplicity_dvd 2 N
  have b := pow_succ_padicValNat_not_dvd (p := 2) hN
  rcases lt_trichotomy (multiplicity 2 N) k with h | h | h
  · exact absurd ((pow_dvd_pow 2 (by omega : multiplicity 2 N + 1 ≤ k)).trans h1) b
  · exact h
  · exact absurd ((pow_dvd_pow 2 (by omega : k + 1 ≤ multiplicity 2 N)).trans a) h2

/-- `3^n − 1 = 2^{v₂(3^n − 1)}·(odd)` for `n ≥ 1`. -/
theorem two_adic_split (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, (3 : ℤ) ^ n - 1 = 2 ^ multiplicity 2 (3 ^ n - 1) * (2 * t + 1) := by
  have h3 : 3 ^ 1 ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hN0 : 3 ^ n - 1 ≠ 0 := by omega
  have hdvd : 2 ^ multiplicity 2 (3 ^ n - 1) ∣ 3 ^ n - 1 := pow_multiplicity_dvd 2 _
  have hnd : ¬ 2 ^ (multiplicity 2 (3 ^ n - 1) + 1) ∣ 3 ^ n - 1 :=
    pow_succ_padicValNat_not_dvd (p := 2) hN0
  have h1 : 1 ≤ 3 ^ n := by omega
  generalize multiplicity 2 (3 ^ n - 1) = v at hdvd hnd ⊢
  obtain ⟨w, hw⟩ := hdvd
  rcases Nat.even_or_odd w with ⟨t, ht⟩ | ⟨t, ht⟩
  · exfalso
    apply hnd
    rw [pow_succ]
    exact ⟨t, by rw [hw, ht]; ring⟩
  · refine ⟨t, ?_⟩
    have hc : ((3 ^ n - 1 : ℕ) : ℤ) = ((2 ^ v * w : ℕ) : ℤ) := congrArg _ hw
    push_cast [h1] at hc
    rw [hc, ht]
    push_cast
    ring

/-- The lift coefficient `9·3^b − 3^a = ±3^{min(a,b+2)}(3^{|d|} − 1)` is `2^ℓ` times an odd
integer. -/
theorem lift_coeff {B j : ℕ} (hd : dOf B j ≠ 0) :
    ∃ c : ℤ, Odd c ∧ (9 * 3 ^ bOf B j - 3 ^ aOf B j : ℤ) = 2 ^ ellOf B j * c := by
  have hn0 : 0 < (dOf B j).natAbs := Int.natAbs_pos.mpr hd
  obtain ⟨t, ht⟩ := two_adic_split _ hn0
  unfold ellOf
  have hdd : dOf B j = (bOf B j : ℤ) + 2 - aOf B j := rfl
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have habs : ((dOf B j).natAbs : ℤ) = -dOf B j := by
      have := Int.natAbs_of_nonneg (show 0 ≤ -dOf B j by omega)
      rwa [Int.natAbs_neg] at this
    generalize (dOf B j).natAbs = n at *
    have hA : aOf B j = bOf B j + 2 + n := by omega
    refine ⟨-(3 ^ (bOf B j + 2) * (2 * t + 1)), ?_, ?_⟩
    · exact (Odd.mul (Odd.pow (⟨1, by norm_num⟩ : Odd (3 : ℤ)))
        (⟨t, by ring⟩ : Odd (2 * (t : ℤ) + 1))).neg
    · rw [hA]
      linear_combination (-(3 : ℤ) ^ bOf B j * 9) * ht
  · have habs : ((dOf B j).natAbs : ℤ) = dOf B j := Int.natAbs_of_nonneg hpos.le
    generalize (dOf B j).natAbs = n at *
    have hC : bOf B j + 2 = aOf B j + n := by omega
    have e : (9 : ℤ) * 3 ^ bOf B j = 3 ^ aOf B j * 3 ^ n := by
      rw [← pow_add, ← hC]; ring
    refine ⟨3 ^ aOf B j * (2 * t + 1), Odd.mul (Odd.pow (⟨1, by norm_num⟩ : Odd (3 : ℤ)))
      (⟨t, by ring⟩ : Odd (2 * (t : ℤ) + 1)), ?_⟩
    linear_combination e + (3 : ℤ) ^ aOf B j * ht

/-- Solutions of `2^k ∣ D + 2^ℓ c m` with `c` odd and `ℓ ≤ k`: none, or exactly one residue class
of `m` mod `2^{k−ℓ}`. -/
theorem lin_cong_classes {D c : ℤ} {ℓ k : ℕ} (hc : Odd c) (hk : ℓ ≤ k) :
    (∀ m : ℤ, ¬ (2 : ℤ) ^ k ∣ D + 2 ^ ℓ * c * m) ∨
      ∃ r : ℤ, ∀ m : ℤ, (2 : ℤ) ^ k ∣ D + 2 ^ ℓ * c * m ↔
        m % 2 ^ (k - ℓ) = r % 2 ^ (k - ℓ) := by
  by_cases hD : (2 : ℤ) ^ ℓ ∣ D
  · right
    obtain ⟨D', rfl⟩ := hD
    obtain ⟨t, rfl⟩ := hc
    have hcop : IsCoprime ((2 : ℤ) ^ (k - ℓ)) (2 * t + 1) :=
      IsCoprime.pow_left ⟨-t, 1, by ring⟩
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨-(v * D'), fun m => ?_⟩
    have hsplit : (2 : ℤ) ^ k = 2 ^ ℓ * 2 ^ (k - ℓ) := by rw [← pow_add]; congr 1; omega
    have hpos : (2 : ℤ) ^ ℓ ≠ 0 := by positivity
    rw [hsplit, show (2 : ℤ) ^ ℓ * D' + 2 ^ ℓ * (2 * t + 1) * m =
      2 ^ ℓ * (D' + (2 * t + 1) * m) by ring, mul_dvd_mul_iff_left hpos]
    change _ ↔ m ≡ -(v * D') [ZMOD 2 ^ (k - ℓ)]
    rw [Int.modEq_iff_dvd]
    constructor
    · intro h
      have eq : -(v * D') - m = (-v) * (D' + (2 * t + 1) * m) + (-m * u) * 2 ^ (k - ℓ) := by
        linear_combination m * huv
      rw [eq]
      exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_left _ _)
    · intro h
      have eq : D' + (2 * t + 1) * m = (D' * u) * 2 ^ (k - ℓ) + (-(2 * t + 1)) * (-(v * D') - m) := by
        linear_combination (-D') * huv
      rw [eq]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)
  · left
    intro m h
    apply hD
    have h1 : (2 : ℤ) ^ ℓ ∣ D + 2 ^ ℓ * c * m := (pow_dvd_pow 2 hk).trans h
    have h2 : (2 : ℤ) ^ ℓ ∣ 2 ^ ℓ * c * m := ⟨c * m, by ring⟩
    have := dvd_sub h1 h2
    simpa using this

/-- The concordance condition on the lifts `B + 2^j m`, as a linear congruence in `m`. -/
theorem lift_concordant_iff {B j k : ℕ} (hB : 0 < B) (m : ℕ) :
    ConcordantRun (B + 2 ^ j * m) j k ↔
      (2 : ℤ) ^ k ∣ ((Y B j : ℤ) - X B j) + (9 * 3 ^ bOf B j - 3 ^ aOf B j : ℤ) * m := by
  rw [concordantRun_iff, X_lift, Y_lift hB]
  have e : ((Y B j + 9 * 3 ^ bOf B j * m : ℕ) : ℤ) - ((X B j + 3 ^ aOf B j * m : ℕ) : ℤ) =
      ((Y B j : ℤ) - X B j) + (9 * 3 ^ bOf B j - 3 ^ aOf B j : ℤ) * m := by push_cast; ring
  rw [e]

/-- **The E3 lift lemma (residue form).** At depth `j` with `d ≠ 0` and `k ≥ ℓ = v₂(3^{|d|} − 1)`:
either no lift `B + 2^j m` has a concordant run of length `k` from depth `j`, or the lifts that
do are exactly one residue class of `m` mod `2^{k−ℓ}`. So the next `k − ℓ` binary digits of
the start are forced. -/
theorem e3_lift {B j k : ℕ} (hB : 0 < B) (hd : dOf B j ≠ 0) (hk : ellOf B j ≤ k) :
    (∀ m : ℕ, ¬ ConcordantRun (B + 2 ^ j * m) j k) ∨
      ∃ r : ℤ, ∀ m : ℕ, ConcordantRun (B + 2 ^ j * m) j k ↔
        (m : ℤ) % 2 ^ (k - ellOf B j) = r % 2 ^ (k - ellOf B j) := by
  obtain ⟨c, hc, hce⟩ := lift_coeff hd
  rcases lin_cong_classes (D := (Y B j : ℤ) - X B j) hc hk with h | ⟨r, hr⟩
  · left
    intro m hm
    rw [lift_concordant_iff hB, hce] at hm
    exact h m hm
  · right
    refine ⟨r, fun m => ?_⟩
    rw [lift_concordant_iff hB, hce]
    exact hr m

/-- **E3, digit form.** Two lifts with concordant runs of length `k ≥ ℓ` from depth `j` (at
`d ≠ 0`) agree in `m` mod `2^{k−ℓ}`. -/
theorem e3_same_class {B j k : ℕ} (hB : 0 < B) (hd : dOf B j ≠ 0) (hk : ellOf B j ≤ k)
    {m₁ m₂ : ℕ} (h₁ : ConcordantRun (B + 2 ^ j * m₁) j k)
    (h₂ : ConcordantRun (B + 2 ^ j * m₂) j k) :
    (m₁ : ℤ) ≡ m₂ [ZMOD 2 ^ (k - ellOf B j)] := by
  rcases e3_lift hB hd hk with h | ⟨r, hr⟩
  · exact absurd h₁ (h m₁)
  · exact ((hr m₁).mp h₁).trans ((hr m₂).mp h₂).symm

theorem card_filter_mod (M s : ℕ) (hs : s < M) (q : ℕ) :
    ((Finset.range (M * q)).filter (fun m => m % M = s)).card = q := by
  have hM : 0 < M := by omega
  have e : (Finset.range (M * q)).filter (fun m => m % M = s) =
      (Finset.range q).image (fun i => s + M * i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hms⟩
      refine ⟨m / M, Nat.div_lt_of_lt_mul hm, ?_⟩
      rw [← hms]; exact Nat.mod_add_div m M
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, ?_⟩
      · have h1 : M * (i + 1) ≤ M * q := Nat.mul_le_mul_left M hi
        rw [mul_add, mul_one] at h1
        omega
      · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hs
  rw [e, Finset.card_image_of_injective _ (fun a b h => by
    have h' : M * a = M * b := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left hM h'), Finset.card_range]

theorem int_class_to_nat {M : ℕ} (hM : 0 < M) (r : ℤ) :
    ∃ s < M, ∀ m : ℕ, ((m : ℤ) % (M : ℤ) = r % (M : ℤ) ↔ m % M = s) := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = r % (M : ℤ) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hM'.ne')⟩
  refine ⟨s, ?_, fun m => ?_⟩
  · have h1 : (s : ℤ) < M := by rw [hs]; exact Int.emod_lt_of_pos r hM'
    exact_mod_cast h1
  · rw [← hs]
    have hcast : ((m % M : ℕ) : ℤ) = (m : ℤ) % (M : ℤ) := by norm_cast
    rw [← hcast]
    exact Nat.cast_inj

open Classical in
/-- **The E3 lift lemma (count form, "concordant continuations number 0 or 2^ℓ").** At depth
`j` with `d ≠ 0` and `k ≥ ℓ = v₂(3^{|d|} − 1)`, the number of `m < 2^k` for which the lift
`B + 2^j m` has a concordant run of length `k` from depth `j` is exactly `0` or `2^ℓ`. -/
theorem e3_count {B j k : ℕ} (hB : 0 < B) (hd : dOf B j ≠ 0) (hk : ellOf B j ≤ k) :
    ((Finset.range (2 ^ k)).filter (fun m => ConcordantRun (B + 2 ^ j * m) j k)).card = 0 ∨
      ((Finset.range (2 ^ k)).filter (fun m => ConcordantRun (B + 2 ^ j * m) j k)).card =
        2 ^ ellOf B j := by
  rcases e3_lift hB hd hk with h | ⟨r, hr⟩
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun m _ => h m
  · right
    have hMpos : 0 < 2 ^ (k - ellOf B j) := by positivity
    obtain ⟨s, hs, hsm⟩ := int_class_to_nat hMpos r
    have hcast : ((2 ^ (k - ellOf B j) : ℕ) : ℤ) = (2 : ℤ) ^ (k - ellOf B j) := by norm_num
    have hk2 : 2 ^ k = 2 ^ (k - ellOf B j) * 2 ^ ellOf B j := by
      rw [← pow_add]; congr 1; omega
    rw [Finset.filter_congr (q := fun m => m % 2 ^ (k - ellOf B j) = s)
      (fun m _ => (hr m).trans (by rw [← hcast]; exact hsm m)), hk2]
    exact card_filter_mod _ s hs _

theorem oddCount_le (j : ℕ) : ∀ x, oddCount j x ≤ j := by
  induction j with
  | zero => intro x; simp [oddCount]
  | succ j ih =>
    intro x
    have := ih (shortcutStep x)
    have h2 := Nat.mod_lt x (by norm_num : 0 < 2)
    show x % 2 + oddCount j (shortcutStep x) ≤ j + 1
    omega

/-- `|d| ≤ j + 2` at depth `j`. -/
theorem natAbs_d_le (B j : ℕ) : (dOf B j).natAbs ≤ j + 2 := by
  have ha := oddCount_le j B
  have hb := oddCount_le j (9 * B - 1)
  have hdd : dOf B j = (bOf B j : ℤ) + 2 - aOf B j := rfl
  unfold aOf at hdd; unfold bOf at hdd
  by_cases h : 0 ≤ dOf B j
  · have := Int.natAbs_of_nonneg h
    omega
  · have := Int.natAbs_of_nonneg (show 0 ≤ -dOf B j by omega)
    rw [Int.natAbs_neg] at this
    omega

/-- `2^{v₂(3^n − 1)} ≤ 4n` for `n ≥ 1` (lifting the exponent). -/
theorem two_pow_v2_le (n : ℕ) (hn : 0 < n) : 2 ^ multiplicity 2 (3 ^ n - 1) ≤ 4 * n := by
  rcases Nat.even_or_odd n with hev | hodd
  · have h := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) hn.ne' hev
    rw [one_pow] at h
    have h4 : multiplicity 2 (3 + 1) = 2 := v2_eq (by norm_num) (by norm_num) (by decide)
    have h2 : multiplicity 2 (3 - 1) = 1 := v2_eq (by norm_num) (by norm_num) (by decide)
    have hv : multiplicity 2 (3 ^ n - 1) = 2 + multiplicity 2 n := by omega
    have hle : 2 ^ multiplicity 2 n ≤ n := Nat.le_of_dvd hn (pow_multiplicity_dvd 2 n)
    have e : 2 ^ (2 + multiplicity 2 n) = 4 * 2 ^ multiplicity 2 n := by ring
    rw [hv, e]
    omega
  · obtain ⟨t, ht⟩ := two_adic_split n hn
    obtain ⟨s, rfl⟩ := hodd
    have hv : multiplicity 2 (3 ^ (2 * s + 1) - 1) ≤ 1 := by
      by_contra hcon
      have hge : 2 ≤ multiplicity 2 (3 ^ (2 * s + 1) - 1) := by omega
      have h4 : (4 : ℤ) ∣ 3 ^ (2 * s + 1) - 1 := by
        rw [ht]
        apply Dvd.dvd.mul_right
        rw [show (4 : ℤ) = 2 ^ 2 by norm_num]
        exact pow_dvd_pow 2 hge
      have hm : (9 : ℤ) ^ s ≡ 1 ^ s [ZMOD 4] := Int.ModEq.pow s (by decide)
      have h9 : (3 : ℤ) ^ (2 * s + 1) = 3 * 9 ^ s := by
        rw [show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_mul, pow_succ, mul_comm]
      have hm2 := (hm.mul_left 3).sub_right 1
      rw [one_pow, ← h9] at hm2
      have h0 := Int.emod_eq_zero_of_dvd h4
      unfold Int.ModEq at hm2
      rw [h0] at hm2
      norm_num at hm2
    have : 2 ^ multiplicity 2 (3 ^ (2 * s + 1) - 1) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hv
    omega

/-- **The E3 valuation bound.** `2^ℓ ≤ 4|d| ≤ 4(j + 2)`, i.e. `ℓ ≤ 2 + log₂(j + 2)`. -/
theorem ell_le {B j : ℕ} (hd : dOf B j ≠ 0) :
    2 ^ ellOf B j ≤ 4 * (dOf B j).natAbs ∧ 2 ^ ellOf B j ≤ 4 * (j + 2) := by
  have h1 := two_pow_v2_le _ (Int.natAbs_pos.mpr hd)
  exact ⟨h1, h1.trans (by have := natAbs_d_le B j; omega)⟩

/-! ## The affine forms `X_j = α_j (B + f_j)`, `Y_j = β_j (B − 1/9 + g_j)` -/

/-- Lower slope `α_j = 3^{a_j} / 2^j`. -/
noncomputable def alpha (B j : ℕ) : ℚ := 3 ^ aOf B j / 2 ^ j
/-- Upper slope `β_j = 9·3^{b_j} / 2^j`. -/
noncomputable def beta (B j : ℕ) : ℚ := 9 * 3 ^ bOf B j / 2 ^ j
/-- `f_j = Σ_{odd i<j} 1/(3α_i)` (odd steps of the lower orbit). -/
noncomputable def fQ (B j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, if X B i % 2 = 1 then 1 / (3 * alpha B i) else 0
/-- `g_j = Σ_{odd i<j} 1/(3β_i)` (odd steps of the upper orbit). -/
noncomputable def gQ (B j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range j, if Y B i % 2 = 1 then 1 / (3 * beta B i) else 0

theorem fQ_succ (B i : ℕ) :
    fQ B (i + 1) = fQ B i + if X B i % 2 = 1 then 1 / (3 * alpha B i) else 0 := by
  unfold fQ; rw [Finset.sum_range_succ]

theorem gQ_succ (B i : ℕ) :
    gQ B (i + 1) = gQ B i + if Y B i % 2 = 1 then 1 / (3 * beta B i) else 0 := by
  unfold gQ; rw [Finset.sum_range_succ]

theorem alpha_ne (B j : ℕ) : alpha B j ≠ 0 := by unfold alpha; positivity

theorem beta_ne (B j : ℕ) : beta B j ≠ 0 := by unfold beta; positivity

/-- `X_j = α_j (B + f_j)`. -/
theorem X_affine (B j : ℕ) : (X B j : ℚ) = alpha B j * (B + fQ B j) := by
  induction j with
  | zero =>
    have hf : fQ B 0 = 0 := by simp [fQ]
    have ha : aOf B 0 = 0 := rfl
    have hX : X B 0 = B := rfl
    rw [hf, hX]; unfold alpha; rw [ha]; ring
  | succ j ih =>
    have hx := X_succ B j
    have ha := aOf_succ B j
    have hal : alpha B (j + 1) = alpha B j * 3 ^ (X B j % 2) / 2 := by
      unfold alpha; rw [ha]; ring
    have hα := alpha_ne B j
    rw [fQ_succ, hal]
    rcases Nat.mod_two_eq_zero_or_one (X B j) with h | h
    · have hX : (X B (j + 1) : ℚ) = X B j / 2 := by
        rw [h] at hx
        have : ((2 * X B (j + 1) : ℕ) : ℚ) = ((3 ^ 0 * X B j + 0 : ℕ) : ℚ) := by rw [hx]
        norm_num at this; linarith
      rw [if_neg (show ¬ (X B j % 2 = 1) by omega), hX, ih, h]
      ring
    · have hX : (X B (j + 1) : ℚ) = (3 * X B j + 1) / 2 := by
        rw [h] at hx
        have : ((2 * X B (j + 1) : ℕ) : ℚ) = ((3 ^ 1 * X B j + 1 : ℕ) : ℚ) := by rw [hx]
        norm_num at this; linarith
      rw [if_pos h, hX, ih, h]
      field_simp
      ring

/-- `Y_j = β_j (B − 1/9 + g_j)`. -/
theorem Y_affine {B : ℕ} (hB : 0 < B) (j : ℕ) :
    (Y B j : ℚ) = beta B j * (B - 1 / 9 + gQ B j) := by
  induction j with
  | zero =>
    have hg : gQ B 0 = 0 := by simp [gQ]
    have hb : bOf B 0 = 0 := rfl
    have hY : Y B 0 = 9 * B - 1 := rfl
    have h1 : 1 ≤ 9 * B := by omega
    have hc : ((9 * B - 1 : ℕ) : ℚ) = 9 * B - 1 := by
      rw [Nat.cast_sub h1]; push_cast; ring
    rw [hg, hY, hc]; unfold beta; rw [hb]; ring
  | succ j ih =>
    have hy := Y_succ B j
    have hb := bOf_succ B j
    have hbe : beta B (j + 1) = beta B j * 3 ^ (Y B j % 2) / 2 := by
      unfold beta; rw [hb]; ring
    have hβ := beta_ne B j
    rw [gQ_succ, hbe]
    rcases Nat.mod_two_eq_zero_or_one (Y B j) with h | h
    · have hY : (Y B (j + 1) : ℚ) = Y B j / 2 := by
        rw [h] at hy
        have : ((2 * Y B (j + 1) : ℕ) : ℚ) = ((3 ^ 0 * Y B j + 0 : ℕ) : ℚ) := by rw [hy]
        norm_num at this; linarith
      rw [if_neg (show ¬ (Y B j % 2 = 1) by omega), hY, ih, h]
      ring
    · have hY : (Y B (j + 1) : ℚ) = (3 * Y B j + 1) / 2 := by
        rw [h] at hy
        have : ((2 * Y B (j + 1) : ℕ) : ℚ) = ((3 ^ 1 * Y B j + 1 : ℕ) : ℚ) := by rw [hy]
        norm_num at this; linarith
      rw [if_pos h, hY, ih, h]
      field_simp
      ring

/-! ## The state `d = 0` -/

theorem uv_zero_of_d0 {B j : ℕ} (hd : dOf B j = 0) : uOf B j = 0 ∧ vOf B j = 0 := by
  have hu := uOf_eq B j
  have hv := vOf_eq B j
  rw [hd] at hu hv
  constructor
  · have : (uOf B j : ℤ) = 0 := by rw [hu]; simp
    exact_mod_cast this
  · have : (vOf B j : ℤ) = 0 := by rw [hv]; simp
    exact_mod_cast this

/-- **The `d = 0` step.** At `d = 0` a concordant step (`p = q`) keeps `d = 0` and maps `e` to
`e' = 3^p e / 2`, i.e. `2e' = 3^p e`. -/
theorem d0_step {B j : ℕ} (hd : dOf B j = 0) (hc : X B j % 2 = Y B j % 2) :
    dOf B (j + 1) = 0 ∧ 2 * eOf B (j + 1) = 3 ^ (X B j % 2) * eOf B j := by
  obtain ⟨hd', he'⟩ := recurrence B j
  obtain ⟨hu, hv⟩ := uv_zero_of_d0 hd
  refine ⟨by rw [hd', hd, ← hc]; ring, ?_⟩
  rw [hu, hv, ← hc] at he'
  generalize X B j % 2 = p at he' ⊢
  simp only [zero_add, min_self] at he'
  have h3 : (3 : ℤ) ^ p ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h3
  rw [pow_add] at he'
  linear_combination he'

/-- **The `d = 0` value of `e` (referee's corrected form).** At `d = 0`,
`e = Y_j − X_j = β_j (g_j − f_j − 1/9)`. -/
theorem e_eq_of_d0 {B j : ℕ} (hB : 0 < B) (hd : dOf B j = 0) :
    (eOf B j : ℚ) = beta B j * (gQ B j - fQ B j - 1 / 9) := by
  obtain ⟨hu, hv⟩ := uv_zero_of_d0 hd
  have hA : aOf B j = bOf B j + 2 := by unfold dOf at hd; omega
  have hab : alpha B j = beta B j := by
    unfold alpha beta; rw [hA]; ring
  have he : eOf B j = (Y B j : ℤ) - X B j := by
    unfold eOf; rw [hu, hv]; ring
  rw [he]
  push_cast
  rw [X_affine, Y_affine hB, hab]
  ring

/-- **The `d = 0` run length.** At `d = 0` a concordant run of length `k` from depth `j` holds
iff `2^k ∣ e_j`; so for `e_j ≠ 0` it lasts at most `v₂(e_j)` steps. -/
theorem d0_run_iff {B j k : ℕ} (hd : dOf B j = 0) :
    ConcordantRun B j k ↔ (2 : ℤ) ^ k ∣ eOf B j := by
  obtain ⟨hu, hv⟩ := uv_zero_of_d0 hd
  have he : eOf B j = (Y B j : ℤ) - X B j := by
    unfold eOf; rw [hu, hv]; ring
  rw [he, concordantRun_iff]

/-! ## The floor induction -/

/-- **Lower floor induction.** If `B ≥ K n` and `K X_i > B` for all `i ≤ n` (no lower drop),
then for every `i ≤ n`: `α_i ≥ 1/(2K)` (as `2^i ≤ 2K·3^{a_i}`) and `0 ≤ f_i ≤ 2Ki/3`. -/
theorem floor_lower {K B n : ℕ} (hK : 1 ≤ K) (hBn : K * n ≤ B)
    (hlow : ∀ i ≤ n, B < K * X B i) :
    ∀ i ≤ n, 2 ^ i ≤ 2 * K * 3 ^ aOf B i ∧ 0 ≤ fQ B i ∧ fQ B i ≤ 2 * K * i / 3 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [aOf, oddCount]; omega, by simp [fQ], by simp [fQ]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hK' : (1 : ℚ) ≤ K := by exact_mod_cast hK
    have hstep : 0 ≤ (if X B i % 2 = 1 then 1 / (3 * alpha B i) else 0) ∧
        (if X B i % 2 = 1 then 1 / (3 * alpha B i) else 0) ≤ 2 * K / 3 := by
      split_ifs
      · have hα : 1 / (3 * alpha B i) = 2 ^ i / (3 * 3 ^ aOf B i) := by
          unfold alpha; rw [mul_div_assoc', one_div_div]
        rw [hα]
        have h1' : (2 : ℚ) ^ i ≤ 2 * K * 3 ^ aOf B i := by exact_mod_cast h1
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      · exact ⟨le_refl _, by positivity⟩
    have hf0 : 0 ≤ fQ B (i + 1) := by rw [fQ_succ]; linarith [hstep.1]
    have hf1 : fQ B (i + 1) ≤ 2 * K * ((i + 1 : ℕ) : ℚ) / 3 := by
      rw [fQ_succ]; push_cast; linarith [hstep.2]
    refine ⟨?_, hf0, hf1⟩
    by_contra hcon
    push_neg at hcon
    have hlt : (2 * K * 3 ^ aOf B (i + 1) : ℚ) < 2 ^ (i + 1) := by exact_mod_cast hcon
    have hKα : (K : ℚ) * alpha B (i + 1) < 1 / 2 := by
      unfold alpha
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    have hB0 : (0 : ℚ) ≤ B := by positivity
    have hBn' : (K : ℚ) * n ≤ B := by exact_mod_cast hBn
    have hi' : ((i + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast hi
    have hfB : fQ B (i + 1) ≤ 2 * B / 3 := by
      have : 2 * K * ((i + 1 : ℕ) : ℚ) / 3 ≤ 2 * K * n / 3 := by
        have : (0 : ℚ) ≤ 2 * K := by positivity
        nlinarith
      linarith
    have hpos : (0 : ℚ) ≤ B + fQ B (i + 1) := by linarith
    have h5 : (K : ℚ) * alpha B (i + 1) * (B + fQ B (i + 1)) ≤ 1 / 2 * (B + fQ B (i + 1)) :=
      mul_le_mul_of_nonneg_right hKα.le hpos
    have hX : (K : ℚ) * X B (i + 1) = K * alpha B (i + 1) * (B + fQ B (i + 1)) := by
      rw [X_affine]; ring
    have hdrop : (B : ℚ) < K * X B (i + 1) := by exact_mod_cast hlow (i + 1) hi
    have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hBpos : (0 : ℚ) < B := by nlinarith
    linarith

/-- **Upper floor induction.** If `B ≥ K n` with `K ≥ 1` and `Y_i ≥ 4B − 1` for all `i ≤ n`
(liveness of `4B − 1`), then for every `i ≤ n`: `β_i ≥ 3` (as `2^i ≤ 3·3^{b_i}`) and
`0 ≤ g_i ≤ i/9`. -/
theorem floor_upper {K B n : ℕ} (hK : 1 ≤ K) (hBn : K * n ≤ B)
    (hup : ∀ i ≤ n, 4 * B - 1 ≤ Y B i) :
    ∀ i ≤ n, 2 ^ i ≤ 3 * 3 ^ bOf B i ∧ 0 ≤ gQ B i ∧ gQ B i ≤ i / 9 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨by simp [bOf, oddCount], by simp [gQ], by simp [gQ]⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hstep : 0 ≤ (if Y B i % 2 = 1 then 1 / (3 * beta B i) else 0) ∧
        (if Y B i % 2 = 1 then 1 / (3 * beta B i) else 0) ≤ 1 / 9 := by
      split_ifs
      · have hβ : 1 / (3 * beta B i) = 2 ^ i / (27 * 3 ^ bOf B i) := by
          unfold beta; rw [mul_div_assoc', one_div_div]; ring
        rw [hβ]
        have h1' : (2 : ℚ) ^ i ≤ 3 * 3 ^ bOf B i := by exact_mod_cast h1
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        linarith
      · exact ⟨le_refl _, by norm_num⟩
    have hg0 : 0 ≤ gQ B (i + 1) := by rw [gQ_succ]; linarith [hstep.1]
    have hg1 : gQ B (i + 1) ≤ ((i + 1 : ℕ) : ℚ) / 9 := by
      rw [gQ_succ]; push_cast; linarith [hstep.2]
    refine ⟨?_, hg0, hg1⟩
    by_contra hcon
    push_neg at hcon
    have hlt : (3 * 3 ^ bOf B (i + 1) : ℚ) < 2 ^ (i + 1) := by exact_mod_cast hcon
    have hβ3 : beta B (i + 1) < 3 := by
      unfold beta
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hBi : i + 1 ≤ B := le_trans hi (le_trans (Nat.le_mul_of_pos_left n hK) hBn)
    have hBi' : ((i + 1 : ℕ) : ℚ) ≤ B := by exact_mod_cast hBi
    have hB1 : 0 < B := by omega
    have hB1' : (1 : ℚ) ≤ B := by exact_mod_cast hB1
    have hpos : (0 : ℚ) < B - 1 / 9 + gQ B (i + 1) := by
      have : (1 : ℚ) ≤ B := by exact_mod_cast hB1
      linarith
    have h5 : beta B (i + 1) * (B - 1 / 9 + gQ B (i + 1)) < 3 * (B - 1 / 9 + gQ B (i + 1)) :=
      mul_lt_mul_of_pos_right hβ3 hpos
    have hY : (4 * B - 1 : ℚ) ≤ Y B (i + 1) := by
      have h := hup (i + 1) hi
      have h4 : 1 ≤ 4 * B := by omega
      have : ((4 * B - 1 : ℕ) : ℚ) ≤ (Y B (i + 1) : ℚ) := by exact_mod_cast h
      push_cast [h4] at this
      linarith
    rw [Y_affine hB1] at hY
    push_cast at hg1 hBi'
    linarith

/-- **The floor on the row-zero band (L12, K3).** For a source with no lower drop by the lower
horizon (`¬LowerDrops 0 b B`), live through the upper horizon (`hlive`, the hypothesis of
`lower_of_merged`), and `B ≥ K n` with `K = 196609`, `n = b + 1`: `α_n ≥ 1/(2K)` and `β_n ≥ 3`,
i.e. `2^n ≤ 2K·3^{a_n}` and `2^n ≤ 3·3^{b_n}`. -/
theorem floor_of_not_lowerDrops {b B : ℕ} (hBn : 196609 * (b + 1) ≤ B)
    (hlow : ¬ LowerArmOfMerged.LowerDrops 0 b B)
    (hlive : ∀ a ≤ b + 3, 4 * B - 1 ≤ shortcutStep^[a] (4 * B - 1)) :
    2 ^ (b + 1) ≤ 2 * 196609 * 3 ^ aOf B (b + 1) ∧ 2 ^ (b + 1) ≤ 3 * 3 ^ bOf B (b + 1) := by
  have hB1 : 1 ≤ B := by omega
  have hl : ∀ i ≤ b + 1, B < 196609 * X B i := by
    intro i hi
    by_contra h
    exact hlow ⟨i, by omega, Nat.le_of_not_lt h⟩
  have hu : ∀ i ≤ b + 1, 4 * B - 1 ≤ Y B i := by
    intro i hi
    have e : Y B i = shortcutStep^[i + 2] (4 * B - 1) := by
      unfold Y; rw [iterate_add_apply, LowerArmOfMerged.two_step hB1]
    rw [e]; exact hlive (i + 2) (by omega)
  exact ⟨(floor_lower (by norm_num) hBn hl (b + 1) le_rfl).1,
    (floor_upper (by norm_num) hBn hu (b + 1) le_rfl).1⟩

theorem real_floor {x c n : ℕ} (hc : 0 < c) (h : 2 ^ n ≤ c * 3 ^ x) :
    θ * n - Real.log c / Real.log 3 ≤ x := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hR : (2 : ℝ) ^ n ≤ c * 3 ^ x := by exact_mod_cast h
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_pow, Real.log_mul hc'.ne' (by positivity), Real.log_pow] at hl
  rw [show θ = Real.log 2 / Real.log 3 from rfl, div_mul_eq_mul_div, ← sub_div, div_le_iff₀ h3]
  linarith

/-- **The floor in the exponent form used by the tilt count (L12, K2–K3).** Under the floor
hypotheses: `a_n ≥ θn − log₃(2K)`, `b_n ≥ θn − 2`, and `a_n + b_n ≥ 2θn − C_K` with
`C_K = log₃(2K) + 2`. -/
theorem floor_real {K B n : ℕ} (hK : 1 ≤ K) (hBn : K * n ≤ B)
    (hlow : ∀ i ≤ n, B < K * X B i) (hup : ∀ i ≤ n, 4 * B - 1 ≤ Y B i) :
    θ * n - Real.log (2 * K) / Real.log 3 ≤ aOf B n ∧
      θ * n - 2 ≤ bOf B n ∧
      2 * θ * n - (Real.log (2 * K) / Real.log 3 + 2) ≤ (aOf B n + bOf B n : ℝ) := by
  have ha := real_floor (by omega : 0 < 2 * K) (floor_lower hK hBn hlow n le_rfl).1
  have hb := real_floor (by norm_num : 0 < 3) (floor_upper hK hBn hup n le_rfl).1
  have h33 : Real.log ((3 : ℕ) : ℝ) / Real.log 3 = 1 := by
    push_cast; exact div_self (Real.log_pos (by norm_num)).ne'
  rw [h33] at hb
  push_cast at ha
  refine ⟨ha, by linarith, by linarith⟩

end CollatzConjecture.PairedAffineLift
