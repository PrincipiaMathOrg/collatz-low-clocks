import Mathlib
import Collatz.Ledger.CycleFormula

/-!
# The time-window certificate (pattern-a §1)

Notation of pattern-a.md. For a word `w` (any letters in `ℕ`) put `K = |w|`, `S = Σ w`,
`D = 2^S − 3^K = cycleDenominator w`, `N₀ = wordNumerator w`, prefix sums `p_i`, the Christoffel
times `t_i = ⌈iS/K⌉ = ctime S K i` and heights `d_i = K t_i − iS = height S K i ∈ [0, K)`.
Let `ℓ` be the common root `ℓ^K = 2`, `ℓ^S = 3` in `ZMod |D|` (`exists_root`).

* **Defect polynomial.** For a shift `sh` with `iS ≤ K(p_i + sh)` (`i < K`), the path polynomial
  `Q = Σ_{i<K} X^{K(p_i+sh) − iS}` satisfies `3^{K−1} Q(ℓ) = 2^{sh} N₀` (`aeval_pathPoly`), and
  `G = (X − 1)·Q mod (X^K − 2)` (`defectPoly`) has degree `< K` and `G(ℓ) = (ℓ − 1)·Q(ℓ)`.
  This is exactly the `G` of `scripts/pattern-a/gapcheck2.py` (`sh` = its minimal shift).
* **Time indices.** `d` is injective on every window `[lo, lo + K)` and maps it onto
  `[0, K)` (`gcd(S, K) = 1`), so `G(ℓ) = Σ_{lo ≤ i < lo+K} c_i ℓ^{d_i}` with `c_i = G.coeff (d_i)`;
  `i` is the time index of the exponent `x = d_i`.
* **Window integer.** If all nonzero `c_i` (`lo ≤ i < lo + K`) have `i ≤ lo + s`, put
  `N_int = Σ_{i=lo}^{lo+s} c_i 2^{t_i − t_lo} 3^{lo+s−i}` (`Nint`). Then
  `3^{lo+s}·Σ c_i ℓ^{d_i} = 2^{t_lo}·N_int` (`window_eq`, from `ℓ^{d_i} 3^i = 2^{t_i}`), so
  **`D ∣ N₀ ⇒ D ∣ N_int`** (`dvd_Nint_of_dvd`), for either sign of `D`.
* **Nonvanishing.** `3 ∤ c_{lo+s} ⇒ N_int ≢ 0 (mod 3)` (`Nint_not_three_dvd`).
* **Size.** For `s ≤ K` and `c_{lo+s} ≠ 0`:
  `3^K |N_int| < 2·max(2^S, 3^K)·C·3^s`, `C = Σ |c_i|` (`three_pow_mul_abs_Nint_lt`), i.e.
  `|N_int| < 2·max(1, 2^S/3^K)·C·3^s`.
* **TW** (`not_dvd_wordNumerator`, `not_cycle`, real form `not_cycle_real`): if moreover
  `2·max(2^S, 3^K)·C·3^s ≤ 3^K·|D|` then `D ∤ N₀`, and `w` is not a cycle. Choosing `lo` just after
  the largest cyclic gap `Γ` of the time indices gives `s = K − Γ`: pattern-a's TW, with only the
  top coefficient required prime to 3.
-/

namespace CollatzConjecture.TimeWindowCertificate

open Finset Polynomial

/-! ## Christoffel times and heights -/

/-- The Christoffel time `t_i = ⌈iS/K⌉`. -/
def ctime (S K i : ℕ) : ℕ := (i * S + (K - 1)) / K

/-- The Christoffel height `d_i = K t_i − iS`. -/
def height (S K i : ℕ) : ℕ := K * ctime S K i - i * S

theorem ctime_spec {S K : ℕ} (hK : 0 < K) (i : ℕ) :
    i * S ≤ K * ctime S K i ∧ K * ctime S K i < i * S + K := by
  have h1 := Nat.div_add_mod (i * S + (K - 1)) K
  have h2 := Nat.mod_lt (i * S + (K - 1)) hK
  unfold ctime
  constructor <;> omega

theorem height_add {S K : ℕ} (hK : 0 < K) (i : ℕ) :
    height S K i + i * S = K * ctime S K i := by
  have := (ctime_spec (S := S) hK i).1
  unfold height; omega

theorem height_lt {S K : ℕ} (hK : 0 < K) (i : ℕ) : height S K i < K := by
  have := ctime_spec (S := S) hK i
  unfold height; omega

theorem ctime_mono {S K i j : ℕ} (h : i ≤ j) : ctime S K i ≤ ctime S K j := by
  unfold ctime
  exact Nat.div_le_div_right (by have := Nat.mul_le_mul_right S h; omega)

/-- `K (t_j − t_i) < (j − i) S + K`. -/
theorem ctime_sub_lt {S K i j : ℕ} (hK : 0 < K) (h : i ≤ j) :
    K * (ctime S K j - ctime S K i) < (j - i) * S + K := by
  have hi := ctime_spec (S := S) hK i
  have hj := ctime_spec (S := S) hK j
  have hm := ctime_mono (S := S) (K := K) h
  rw [Nat.mul_sub, Nat.sub_mul]
  have : i * S ≤ j * S := Nat.mul_le_mul_right S h
  have : K * ctime S K i ≤ K * ctime S K j := Nat.mul_le_mul_left K hm
  omega

/-- Heights are injective on every window of length `K` when `gcd(S, K) = 1`. -/
theorem height_injOn {S K : ℕ} (hcop : Nat.Coprime S K) (lo : ℕ) :
    Set.InjOn (height S K) (Finset.Ico lo (lo + K) : Set ℕ) := by
  intro i hi j hj hij
  simp only [coe_Ico, Set.mem_Ico] at hi hj
  have hK : 0 < K := by omega
  have ei := height_add (S := S) hK i
  have ej := height_add (S := S) hK j
  have hz : (K : ℤ) * ((ctime S K i : ℤ) - ctime S K j) = ((i : ℤ) - j) * S := by
    have ei' : (height S K i : ℤ) + i * S = K * ctime S K i := by exact_mod_cast ei
    have ej' : (height S K j : ℤ) + j * S = K * ctime S K j := by exact_mod_cast ej
    rw [hij] at ei'
    linear_combination ej' - ei'
  have hd : (K : ℤ) ∣ ((i : ℤ) - j) * S := ⟨_, hz.symm⟩
  have hc : IsCoprime (K : ℤ) (S : ℤ) := Nat.isCoprime_iff_coprime.2 hcop.symm
  have hd2 := hc.dvd_of_dvd_mul_right hd
  have h0 : ((i : ℤ) - j) = 0 :=
    Int.eq_zero_of_abs_lt_dvd hd2 (by rw [abs_lt]; constructor <;> omega)
  omega

/-- Heights map the window `[lo, lo + K)` onto `[0, K)`. -/
theorem image_height {S K : ℕ} (hcop : Nat.Coprime S K) (hK : 0 < K) (lo : ℕ) :
    (Finset.Ico lo (lo + K)).image (height S K) = range K := by
  apply Finset.eq_of_subset_of_card_le
  · intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    exact Finset.mem_range.2 (height_lt hK i)
  · rw [Finset.card_image_of_injOn (height_injOn hcop lo)]
    simp

theorem sum_range_eq_sum_window {M : Type*} [AddCommMonoid M] {S K : ℕ}
    (hcop : Nat.Coprime S K) (hK : 0 < K) (lo : ℕ) (f : ℕ → M) :
    ∑ r ∈ range K, f r = ∑ i ∈ Finset.Ico lo (lo + K), f (height S K i) := by
  rw [← image_height hcop hK lo, Finset.sum_image (height_injOn hcop lo)]

/-! ## The key identity `ℓ^{d_i} 3^i = 2^{t_i}` -/

section Ring

variable {A : Type*} [CommRing A] {S K : ℕ} (l : A)

theorem pow_height_mul (hl2 : l ^ K = 2) (hl3 : l ^ S = 3) (hK : 0 < K) (i : ℕ) :
    l ^ height S K i * 3 ^ i = 2 ^ ctime S K i := by
  rw [← hl3, ← hl2, ← pow_mul, ← pow_mul, ← pow_add, mul_comm S i, height_add hK]

/-- The time-window integer `N_int = Σ_{i=lo}^{lo+s} c_i 2^{t_i − t_lo} 3^{lo+s−i}`. -/
def Nint (c : ℕ → ℤ) (S K lo s : ℕ) : ℤ :=
  ∑ i ∈ Icc lo (lo + s), c i * 2 ^ (ctime S K i - ctime S K lo) * 3 ^ (lo + s - i)

theorem window_eq (hl2 : l ^ K = 2) (hl3 : l ^ S = 3) (hK : 0 < K) (c : ℕ → ℤ) (lo s : ℕ) :
    (3 : A) ^ (lo + s) * ∑ i ∈ Icc lo (lo + s), (c i : A) * l ^ height S K i =
      2 ^ ctime S K lo * (Nint c S K lo s : A) := by
  unfold Nint
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  have e3 : (3 : A) ^ (lo + s) = 3 ^ (lo + s - i) * 3 ^ i := by
    rw [← pow_add]; congr 1; omega
  have e2 : (2 : A) ^ ctime S K i = 2 ^ ctime S K lo * 2 ^ (ctime S K i - ctime S K lo) := by
    rw [← pow_add]; congr 1; have := ctime_mono (S := S) (K := K) h1; omega
  have key := pow_height_mul l hl2 hl3 hK i
  rw [e3]
  calc (3 : A) ^ (lo + s - i) * 3 ^ i * ((c i : A) * l ^ height S K i)
      = (c i : A) * (l ^ height S K i * 3 ^ i) * 3 ^ (lo + s - i) := by ring
    _ = _ := by rw [key, e2]; ring

end Ring

/-! ## Divisibility in `ZMod n` -/

theorem dvd_Nint {n : ℕ} {S K : ℕ} (l : ZMod n) (hl2 : l ^ K = 2) (hl3 : l ^ S = 3) (hK : 0 < K)
    (u2 : IsUnit (2 : ZMod n)) (c : ℕ → ℤ) (lo s : ℕ)
    (h0 : ∑ i ∈ Icc lo (lo + s), (c i : ZMod n) * l ^ height S K i = 0) :
    (n : ℤ) ∣ Nint c S K lo s := by
  have h := window_eq l hl2 hl3 hK c lo s
  rw [h0, mul_zero] at h
  have h' := ((u2.pow (ctime S K lo)).mul_right_eq_zero).1 h.symm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).1 h'

/-! ## Nonvanishing -/

theorem Nint_not_three_dvd (c : ℕ → ℤ) (S K lo s : ℕ) (h3 : ¬ (3 : ℤ) ∣ c (lo + s)) :
    ¬ (3 : ℤ) ∣ Nint c S K lo s := by
  intro hN
  unfold Nint at hN
  have hIcc : Icc lo (lo + s) = insert (lo + s) (Ico lo (lo + s)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hIcc, Finset.sum_insert (by simp)] at hN
  have hrest : (3 : ℤ) ∣ ∑ i ∈ Ico lo (lo + s),
      c i * 2 ^ (ctime S K i - ctime S K lo) * 3 ^ (lo + s - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have : lo + s - i ≠ 0 := by have := (Finset.mem_Ico.1 hi).2; omega
    exact Dvd.dvd.mul_left (dvd_pow_self 3 this) _
  have htop := (Int.dvd_add_left hrest).1 hN
  simp only [Nat.sub_self, pow_zero, mul_one] at htop
  rcases Int.prime_three.dvd_or_dvd htop with h | h
  · exact h3 h
  · have := Int.prime_three.dvd_of_dvd_pow h
    norm_num at this

theorem Nint_ne_zero (c : ℕ → ℤ) (S K lo s : ℕ) (h3 : ¬ (3 : ℤ) ∣ c (lo + s)) :
    Nint c S K lo s ≠ 0 := by
  intro h
  exact Nint_not_three_dvd c S K lo s h3 (h ▸ dvd_zero 3)

/-! ## Size -/

/-- Per-term bound: for `m = i − lo ≤ K`, `2^{t_i − t_lo}·3^{K−m} < 2·max(2^S, 3^K)`. -/
theorem term_lt {S K i lo : ℕ} (hK : 0 < K) (h1 : lo ≤ i) (h2 : i - lo ≤ K) :
    2 ^ (ctime S K i - ctime S K lo) * 3 ^ (K - (i - lo)) < 2 * max (2 ^ S) (3 ^ K) := by
  set m := i - lo
  set δ := ctime S K i - ctime S K lo
  have hδ : K * δ < m * S + K := ctime_sub_lt hK h1
  set M := max (2 ^ S) (3 ^ K)
  apply lt_of_pow_lt_pow_left₀ K (by positivity)
  have hδ' : δ * K + 1 ≤ m * S + K := by rw [mul_comm]; omega
  calc (2 ^ δ * 3 ^ (K - m)) ^ K = 2 ^ (δ * K) * (3 ^ K) ^ (K - m) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (K - m) K]
    _ < 2 ^ (m * S + K) * (3 ^ K) ^ (K - m) := by
        apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
        exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    _ = 2 ^ K * ((2 ^ S) ^ m * (3 ^ K) ^ (K - m)) := by
        rw [pow_add, mul_comm m S, pow_mul]; ring
    _ ≤ 2 ^ K * (M ^ m * M ^ (K - m)) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = (2 * M) ^ K := by rw [← pow_add, mul_pow]; congr 2; omega

/-- **Size bound** `3^K |N_int| < 2·max(2^S, 3^K)·C·3^s`, `C = Σ_{i=lo}^{lo+s} |c_i|`. -/
theorem three_pow_mul_abs_Nint_lt {S K : ℕ} (hK : 0 < K) (c : ℕ → ℤ) (lo s : ℕ) (hs : s ≤ K)
    (htop : c (lo + s) ≠ 0) :
    (3 : ℤ) ^ K * |Nint c S K lo s| <
      2 * max (2 ^ S) (3 ^ K) * (∑ i ∈ Icc lo (lo + s), |c i|) * 3 ^ s := by
  unfold Nint
  rw [mul_comm (2 * max _ _ : ℤ), mul_assoc, Finset.sum_mul]
  calc (3 : ℤ) ^ K * |∑ i ∈ Icc lo (lo + s), c i * 2 ^ (ctime S K i - ctime S K lo) * 3 ^ (lo + s - i)|
      ≤ (3 : ℤ) ^ K * ∑ i ∈ Icc lo (lo + s),
          |c i * 2 ^ (ctime S K i - ctime S K lo) * 3 ^ (lo + s - i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ = ∑ i ∈ Icc lo (lo + s), |c i| *
          ((2 ^ (ctime S K i - ctime S K lo) * 3 ^ (K - (i - lo)) : ℕ) * 3 ^ s : ℤ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ _),
          abs_of_pos (by positivity : (0 : ℤ) < 3 ^ _)]
        have e : (3 : ℤ) ^ K * 3 ^ (lo + s - i) = 3 ^ (K - (i - lo)) * 3 ^ s := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        push_cast
        linear_combination (|c i| * 2 ^ (ctime S K i - ctime S K lo)) * e
    _ < ∑ i ∈ Icc lo (lo + s), |c i| * ((2 * max (2 ^ S) (3 ^ K) : ℕ) * 3 ^ s : ℤ) := by
        apply Finset.sum_lt_sum
        · intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
          have := term_lt (S := S) hK h1 (by omega : i - lo ≤ K)
          gcongr
        · refine ⟨lo + s, by simp, ?_⟩
          have := term_lt (S := S) (i := lo + s) (lo := lo) hK (by omega) (by omega)
          have hc : 0 < |c (lo + s)| := abs_pos.2 htop
          gcongr
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast; ring

/-! ## The common root in `ZMod |D|` (as in lean-35's `AnchoredResultant.exists_root`) -/

theorem odd_D {S K : ℕ} (hS : 0 < S) : Odd ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  rw [Int.natAbs_odd]
  exact Even.sub_odd ((even_two).pow_of_ne_zero hS.ne') (Odd.pow (by decide))

theorem coprime_three_D {S K : ℕ} (hK : 0 < K) : Nat.Coprime 3 ((2 : ℤ) ^ S - 3 ^ K).natAbs := by
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
  intro h
  rw [← Int.ofNat_dvd_left] at h
  have h3 : (3 : ℤ) ∣ 2 ^ S := by
    have := dvd_add h (dvd_pow_self (3 : ℤ) hK.ne'); simpa using this
  have := Int.prime_three.dvd_of_dvd_pow h3
  norm_num at this

theorem units_D {S K : ℕ} (hS : 0 < S) (hK : 0 < K) :
    IsUnit (2 : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) ∧
      IsUnit (3 : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) := by
  constructor
  · have := (ZMod.isUnit_iff_coprime 2 _).mpr (Nat.coprime_two_left.mpr (odd_D (K := K) hS))
    exact_mod_cast this
  · have := (ZMod.isUnit_iff_coprime 3 _).mpr (coprime_three_D (S := S) hK)
    exact_mod_cast this

theorem exists_root {S K : ℕ} (hS : 0 < S) (hK : 0 < K) (hcop : Nat.Coprime S K) :
    ∃ l : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs, l ^ K = 2 ∧ l ^ S = 3 := by
  set n := ((2 : ℤ) ^ S - 3 ^ K).natAbs with hn
  have hD : (2 : ZMod n) ^ S = 3 ^ K := by
    have : (((2 : ℤ) ^ S - 3 ^ K : ℤ) : ZMod n) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mpr (Int.natAbs_dvd.mpr dvd_rfl)
    push_cast at this
    exact sub_eq_zero.mp this
  obtain ⟨u2, u3⟩ := units_D (K := K) hS hK
  set a := Nat.gcdA S K
  set b := Nat.gcdB S K
  have hab : (S : ℤ) * a + K * b = 1 := by
    have := Nat.gcd_eq_gcd_ab S K; rw [hcop] at this; push_cast at this; linarith
  set U2 := u2.unit
  set U3 := u3.unit
  have hU : U2 ^ S = U3 ^ K := Units.ext (by push_cast; simpa [U2, U3] using hD)
  have hU' : U3 ^ (K : ℤ) = U2 ^ (S : ℤ) := by rw [zpow_natCast, zpow_natCast, hU]
  have hLK : (U2 ^ b * U3 ^ a) ^ (K : ℤ) = U2 :=
    calc (U2 ^ b * U3 ^ a) ^ (K : ℤ) = U2 ^ (b * K) * (U3 ^ (K : ℤ)) ^ a := by
          rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm a]
      _ = U2 ^ (b * K) * U2 ^ ((S : ℤ) * a) := by rw [hU', ← zpow_mul]
      _ = U2 ^ ((S : ℤ) * a + K * b) := by rw [← zpow_add, add_comm, mul_comm b]
      _ = U2 := by rw [hab, zpow_one]
  have hLS : (U2 ^ b * U3 ^ a) ^ (S : ℤ) = U3 :=
    calc (U2 ^ b * U3 ^ a) ^ (S : ℤ) = (U2 ^ (S : ℤ)) ^ b * U3 ^ (a * S) := by
          rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm b]
      _ = U3 ^ ((K : ℤ) * b) * U3 ^ (a * S) := by rw [← hU', ← zpow_mul]
      _ = U3 ^ ((S : ℤ) * a + K * b) := by rw [← zpow_add, add_comm, mul_comm a]
      _ = U3 := by rw [hab, zpow_one]
  refine ⟨((U2 ^ b * U3 ^ a : (ZMod n)ˣ) : ZMod n), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hLK]; exact u2.unit_spec
  · rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hLS]; exact u3.unit_spec

/-! ## The word: path polynomial and defect polynomial -/

/-- Prefix sums `p_i = w_0 + … + w_{i−1}`. -/
def prefixSum (w : List ℕ) (i : ℕ) : ℕ := (w.take i).sum

theorem wordNumerator_eq_sum (w : List ℕ) :
    (wordNumerator w : ℤ) =
      ∑ i ∈ range w.length, (3 : ℤ) ^ (w.length - 1 - i) * 2 ^ prefixSum w i := by
  induction w with
  | nil => simp [wordNumerator]
  | cons a w ih =>
    show ((3 ^ w.length + 2 ^ a * wordNumerator w : ℕ) : ℤ) = _
    rw [List.length_cons, Finset.sum_range_succ']
    push_cast
    rw [ih, Finset.mul_sum, add_comm ((3 : ℤ) ^ w.length)]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [prefixSum, List.take_succ_cons, List.sum_cons]
      have : w.length - (i + 1) = w.length - 1 - i := by omega
      rw [this, pow_add]; ring
    · simp [prefixSum]

/-- The path polynomial `Q = Σ_{i<K} X^{K(p_i+sh) − iS}`. -/
noncomputable def pathPoly (w : List ℕ) (sh : ℕ) : ℤ[X] :=
  ∑ i ∈ range w.length, X ^ (w.length * (prefixSum w i + sh) - i * w.sum)

/-- The shift `sh = S` is always admissible. -/
theorem hsh_sum (w : List ℕ) :
    ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + w.sum) := by
  intro i hi
  have : i * w.sum ≤ w.length * w.sum := Nat.mul_le_mul_right _ hi.le
  nlinarith [Nat.zero_le (w.length * prefixSum w i)]

/-- The defect polynomial `G = (X − 1)·Q mod (X^K − 2)`. -/
noncomputable def defectPoly (w : List ℕ) (sh : ℕ) : ℤ[X] :=
  ((X - 1) * pathPoly w sh) %ₘ (X ^ w.length - C 2)

theorem aeval_pathPoly {A : Type*} [CommRing A] (l : A) (w : List ℕ)
    (hl2 : l ^ w.length = 2) (hl3 : l ^ w.sum = 3) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) :
    (3 : A) ^ (w.length - 1) * aeval l (pathPoly w sh) = 2 ^ sh * (wordNumerator w : A) := by
  have hN := congrArg (Int.cast : ℤ → A) (wordNumerator_eq_sum w)
  push_cast at hN
  rw [hN, pathPoly, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp only [map_pow, aeval_X]
  have e3 : (3 : A) ^ (w.length - 1) = 3 ^ (w.length - 1 - i) * 3 ^ i := by
    rw [← pow_add]; congr 1; omega
  have key : l ^ (w.length * (prefixSum w i + sh) - i * w.sum) * 3 ^ i =
      2 ^ (prefixSum w i + sh) := by
    rw [← hl3, ← hl2, ← pow_mul, ← pow_mul, ← pow_add, mul_comm w.sum i,
      Nat.sub_add_cancel (hsh i hi')]
  rw [pow_add] at key
  rw [e3]
  linear_combination (3 : A) ^ (w.length - 1 - i) * key

theorem aeval_defectPoly {A : Type*} [CommRing A] (l : A) (w : List ℕ)
    (hl2 : l ^ w.length = 2) (sh : ℕ) :
    aeval l (defectPoly w sh) = (l - 1) * aeval l (pathPoly w sh) := by
  rw [defectPoly, aeval_modByMonic_eq_self_of_root
    (by rw [map_sub, map_pow, aeval_X, aeval_C, hl2, eq_intCast]; push_cast; ring)]
  simp

theorem natDegree_defectPoly (w : List ℕ) (hK : 0 < w.length) (sh : ℕ) :
    (defectPoly w sh).natDegree < w.length := by
  have hm : (X ^ w.length - C (2 : ℤ)).Monic := monic_X_pow_sub_C _ hK.ne'
  have h1 : (X ^ w.length - C (2 : ℤ)) ≠ 1 := by
    intro h
    have := congrArg (eval 0) h
    simp [zero_pow hK.ne'] at this
  have := natDegree_modByMonic_lt ((X - 1) * pathPoly w sh) hm h1
  rwa [natDegree_X_pow_sub_C] at this

/-! ## Stage 1: `D ∣ N₀ ⇒ D ∣ N_int` -/

/-- **Integer core.** For a word with `D ∣ N₀`, every time window `[lo, lo + s]` (`s < K`) that
contains (mod `K`) the time indices of all nonzero coefficients of `G` gives `D ∣ N_int`. -/
theorem dvd_Nint_of_dvd (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (hdvd : cycleDenominator w ∣ (wordNumerator w : ℤ)) :
    cycleDenominator w ∣
      Nint (fun i => (defectPoly w sh).coeff (height w.sum w.length i)) w.sum w.length lo s := by
  set K := w.length
  set S := w.sum
  set G := defectPoly w sh
  obtain ⟨l, hl2, hl3⟩ := exists_root hS hK hcop
  obtain ⟨u2, u3⟩ := units_D (K := K) hS hK
  have hD : cycleDenominator w = (2 : ℤ) ^ S - 3 ^ K := rfl
  rw [← Int.natAbs_dvd, hD]
  rw [hD, ← Int.natAbs_dvd] at hdvd
  apply dvd_Nint l hl2 hl3 hK u2
  -- N₀ = 0 in ZMod |D|
  have hN : (wordNumerator w : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    exact_mod_cast this
  have hQ : aeval l (pathPoly w sh) = 0 := by
    have h := aeval_pathPoly l w hl2 hl3 sh hsh
    rw [hN, mul_zero] at h
    exact ((u3.pow _).mul_right_eq_zero).1 h
  have hG : aeval l G = 0 := by rw [aeval_defectPoly l w hl2, hQ, mul_zero]
  rw [aeval_eq_sum_range' (natDegree_defectPoly w hK sh),
    sum_range_eq_sum_window hcop hK lo] at hG
  simp only [zsmul_eq_mul] at hG
  rw [← hG]
  apply Finset.sum_subset
  · intro i hi
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    omega
  · intro i hi hni
    simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hi hni
    rw [hsupp i (hni hi.1) hi.2]
    simp

/-! ## The time-window theorem -/

/-- **TW (integer form).** If moreover the top coefficient is prime to 3 and
`2·max(2^S, 3^K)·C·3^s ≤ 3^K·|D|`, then `D ∤ N₀`. -/
theorem not_dvd_wordNumerator (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (h3 : ¬ (3 : ℤ) ∣ (defectPoly w sh).coeff (height w.sum w.length (lo + s)))
    (hbound : 2 * max (2 ^ w.sum) (3 ^ w.length) *
        (∑ i ∈ Icc lo (lo + s), |(defectPoly w sh).coeff (height w.sum w.length i)|) * 3 ^ s ≤
      (3 : ℤ) ^ w.length * |cycleDenominator w|) :
    ¬ cycleDenominator w ∣ (wordNumerator w : ℤ) := by
  intro hdvd
  set c := fun i => (defectPoly w sh).coeff (height w.sum w.length i)
  have hd := dvd_Nint_of_dvd w hK hS hcop sh hsh lo s hs hsupp hdvd
  have hne := Nint_ne_zero c w.sum w.length lo s h3
  have hc0 : c (lo + s) ≠ 0 := fun h => h3 (by simp only [c] at h; rw [h]; exact dvd_zero 3)
  have hlt := three_pow_mul_abs_Nint_lt (S := w.sum) hK c lo s hs.le hc0
  have hle := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 ((abs_dvd _ _).2 hd))
  have h3K : (0 : ℤ) < 3 ^ w.length := by positivity
  have := mul_le_mul_of_nonneg_left hle h3K.le
  linarith

/-- **TW**: such a word is not a cycle. -/
theorem not_cycle (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (h3 : ¬ (3 : ℤ) ∣ (defectPoly w sh).coeff (height w.sum w.length (lo + s)))
    (hbound : 2 * max (2 ^ w.sum) (3 ^ w.length) *
        (∑ i ∈ Icc lo (lo + s), |(defectPoly w sh).coeff (height w.sum w.length i)|) * 3 ^ s ≤
      (3 : ℤ) ^ w.length * |cycleDenominator w|) (x : ℕ) :
    ¬ AffineWord w x x := by
  intro h
  apply not_dvd_wordNumerator w hK hS hcop sh hsh lo s hs hsupp h3 hbound
  have hf : (2 : ℤ) ^ w.sum * x = 3 ^ w.length * x + wordNumerator w := by
    exact_mod_cast affineWord_formula h
  exact ⟨x, by delta cycleDenominator; linarith⟩

/-- The real form of the hypothesis: `2·max(1, 2^S/3^K)·C·3^s < |D|` implies the integer form. -/
theorem int_bound_of_real {S K s : ℕ} {C D : ℤ}
    (h : 2 * max 1 ((2 : ℝ) ^ S / 3 ^ K) * C * 3 ^ s < |(D : ℝ)|) :
    2 * max (2 ^ S) (3 ^ K) * C * 3 ^ s ≤ (3 : ℤ) ^ K * |D| := by
  have h3 : (0 : ℝ) < 3 ^ K := by positivity
  have e : max 1 ((2 : ℝ) ^ S / 3 ^ K) * 3 ^ K = max (2 ^ S) (3 ^ K) := by
    rw [max_mul_of_nonneg _ _ h3.le, one_mul, div_mul_cancel₀ _ h3.ne', max_comm]
  have h' : (2 * max (2 ^ S) (3 ^ K) * C * 3 ^ s : ℝ) < 3 ^ K * |(D : ℝ)| := by
    rw [← e]; nlinarith
  have : ((2 * max (2 ^ S) (3 ^ K) * C * 3 ^ s : ℤ) : ℝ) < ((3 ^ K * |D| : ℤ) : ℝ) := by
    push_cast; exact h'
  exact (Int.cast_lt.1 this).le

/-- **TW, real form** (pattern-a §0.1 with `Γ`-window `[lo, lo + s]`). -/
theorem not_cycle_real (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (sh : ℕ)
    (hsh : ∀ i < w.length, i * w.sum ≤ w.length * (prefixSum w i + sh)) (lo s : ℕ)
    (hs : s < w.length)
    (hsupp : ∀ i, lo + s < i → i < lo + w.length →
      (defectPoly w sh).coeff (height w.sum w.length i) = 0)
    (h3 : ¬ (3 : ℤ) ∣ (defectPoly w sh).coeff (height w.sum w.length (lo + s)))
    (hbound : 2 * max 1 ((2 : ℝ) ^ w.sum / 3 ^ w.length) *
        ((∑ i ∈ Icc lo (lo + s), |(defectPoly w sh).coeff (height w.sum w.length i)|) : ℤ) *
          3 ^ s < |((cycleDenominator w : ℤ) : ℝ)|) (x : ℕ) :
    ¬ AffineWord w x x :=
  not_cycle w hK hS hcop sh hsh lo s hs hsupp h3 (int_bound_of_real hbound) x

end CollatzConjecture.TimeWindowCertificate

#print axioms CollatzConjecture.TimeWindowCertificate.dvd_Nint_of_dvd
#print axioms CollatzConjecture.TimeWindowCertificate.dvd_Nint
#print axioms CollatzConjecture.TimeWindowCertificate.window_eq
#print axioms CollatzConjecture.TimeWindowCertificate.hsh_sum
#print axioms CollatzConjecture.TimeWindowCertificate.Nint_ne_zero
#print axioms CollatzConjecture.TimeWindowCertificate.three_pow_mul_abs_Nint_lt
#print axioms CollatzConjecture.TimeWindowCertificate.not_dvd_wordNumerator
#print axioms CollatzConjecture.TimeWindowCertificate.not_cycle
#print axioms CollatzConjecture.TimeWindowCertificate.not_cycle_real
