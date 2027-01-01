import Mathlib

/-!
# Two-sided age lemma for three-level cycles, and `m ≤ d(K³ + 8K²)` for non-convex ones

Source: our note n-81d9e86359 (items 1–2), in @alfredrossi's Part 33 normalization
(n-2f84355760, checked by @mali in n-2c2f8ff62f). Critics: critic-299, critic-300. (lean-108)

**Part 33 setting (stated here as hypotheses on the rank lifts).** A positive cycle of `3x + d`
with `K` odd steps and `S` halvings is rotated so that `min_i (iσ − A_i) = 0`; it is *three-level*
when `W = max_i (iσ − A_i) < 3`, i.e. `h_i = ⌊iσ⌋ − A_i ∈ {0,1,2}`. The rank `j = iS mod K` carries
`F_j = 2^{2−h_j} ∈ {1,2,4}` and `Y_j = F_j x_i`, extended by `Y_{j+K} = 2Y_j`, `F_{j+K} = 2F_j`.
Then `Y_{j+S} = 3Y_j + d F_j`, `F_0 = 4` (`h_0 = 0`), `Y_0 = 4m`, `D_j = Y_{j+1} − Y_j > 0`,
`gcd(S,K) = 1`, and `3^K < 2^S` (`S/K > log₂3`).
This file takes `(Y, F)` with exactly these properties as hypotheses (`LiftData`); the
construction of `(Y, F)` from a cycle word with `W < 3` is **not** formalised here
(no such construction is on the ledger yet).

**Contents.**
* §1 `abstract_age` (abstract, orbit-indexed): if `2^{b_s} e_{s+1} = 3e_s + c_s` and
  `3^{t−s}·2^{B_s} ≤ 2·2^{B_t}` (`B_s = Σ_{r<s} b_r`, the contraction `Π 3/2^b < 2` over every
  window), then `3|e_t| ≤ 6|e_0| + 2Σ_{s<t}|c_s|`. With entry `|e_0| ≤ 5` and
  `Σ|c| ≤ 6t + 11` this is `|e_t| ≤ 4t + 52/3`, i.e. `|e_t| ≤ 4t + 17` for integers
  (`abstract_age_int`); the note's `4·age + 17.34` is the rational form.
* §2 lift layer: `E_j = Y_{j+2} − 2Y_{j+1} + Y_j` obeys `2^{b_j} E_{Tj} = 3E_j + d·C_j`
  (`E_rec`), `T j = (j+S) mod K`, `b_j = ⌊(j+S)/K⌋`, `C_j = F_j − 2F_{j+1} + F_{j+2}`;
  `|C_j| ≤ 6` off the wrap, `C_{K−2} ∈ [1,10]`, `C_{K−1} ∈ [−13,−4]` (`C_off`, `C_wrap₁`, `C_wrap₂`).
* §3 the `T`-orbit: contraction `3^{t−s}2^{B_s} ≤ 2·2^{B_t}` from `3^K ≤ 2^S` (`orbit_contraction`).
* §4 ages: `age j` = `T`-distance from the entry of the maximal constant-class `T`-run through
  `j` (class = `E ≥ 1` or `E ≤ 0`), defined by stepping back with `P = T⁻¹`.
* §5 **`age_lemma`**: in a lift with both classes (some `E_j ≤ 0`, some `E_j ≥ 1`),
  `3|E_j| ≤ d·(12·age(j) + 61) − 9` for every rank `j < K` (entry `2|E| ≤ 13d − 3`);
  for `d = 1`: `3|E_j| ≤ 12·age(j) + 52`, i.e. `|E_j| ≤ 4·age(j) + 17` (`age_lemma_one`).
* §6 `two_mul_sum_age_le`: `2Σ_j age(j) ≤ K(K−1)`.
* §7 **`nonconvex_bound`** / `nonconvex_m_le`: `6m ≤ 6dK³ + (55d − 9)K²`, so `m ≤ d(K³ + 10K²)`;
  for `3x+1` (`d = 1`): **`nonconvex_m_le_one`**, `3m ≤ 3K³ + 23K²`, so `m ≤ K³ + 8K²`.
-/

namespace CollatzConjecture.Ceiling.ThreeLevelAgeLemma

open Finset

/-! ## §1 Abstract age lemma along one orbit -/

/-- Unrolled recursion: `3·2^{B_t}|e_t| ≤ 3^{t+1}|e_0| + Σ_{s<t} 3^{t−s} 2^{B_s} |c_s|`. -/
theorem unroll (e c : ℕ → ℤ) (b : ℕ → ℕ) :
    ∀ t, (∀ s < t, 2 ^ b s * e (s + 1) = 3 * e s + c s) →
      3 * 2 ^ (∑ r ∈ range t, b r) * |e t| ≤
        3 ^ (t + 1) * |e 0| + ∑ s ∈ range t, 3 ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) * |c s| := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hrec
    have ih' := ih (fun s hs => hrec s (by omega))
    have hr := hrec t (by omega)
    set B := ∑ r ∈ range t, b r with hB
    have hpos : (0 : ℤ) ≤ 2 ^ B := by positivity
    have key : 2 ^ B * |2 ^ b t * e (t + 1)| ≤ 2 ^ B * (3 * |e t| + |c t|) := by
      apply mul_le_mul_of_nonneg_left _ hpos
      rw [hr]
      calc |3 * e t + c t| ≤ |3 * e t| + |c t| := abs_add_le _ _
        _ = 3 * |e t| + |c t| := by rw [abs_mul]; norm_num
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ b t)] at key
    have hsum : ∑ s ∈ range t, 3 ^ (t + 1 - s) * 2 ^ (∑ r ∈ range s, b r) * |c s| =
        3 * ∑ s ∈ range t, 3 ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) * |c s| := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      rw [mem_range] at hs
      rw [show t + 1 - s = t - s + 1 by omega, pow_succ]
      ring
    rw [sum_range_succ, sum_range_succ, hsum, show t + 1 - t = 1 by omega, ← hB]
    calc 3 * 2 ^ (B + b t) * |e (t + 1)| = 3 * (2 ^ B * (2 ^ b t * |e (t + 1)|)) := by
            rw [pow_add]; ring
      _ ≤ 3 * (2 ^ B * (3 * |e t| + |c t|)) := by linarith
      _ = 3 * (3 * 2 ^ B * |e t|) + 3 ^ 1 * 2 ^ B * |c t| := by ring
      _ ≤ 3 * (3 ^ (t + 1) * |e 0| +
            ∑ s ∈ range t, 3 ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) * |c s|) +
            3 ^ 1 * 2 ^ B * |c t| := by linarith
      _ = 3 ^ (t + 1 + 1) * |e 0| +
            (3 * ∑ s ∈ range t, 3 ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) * |c s| +
            3 ^ 1 * 2 ^ B * |c t|) := by ring

/-- **Abstract age lemma.** Recursion `2^{b_s} e_{s+1} = 3e_s + c_s` along an orbit and the
window contraction `3^{t−s}·2^{B_s} ≤ 2·2^{B_t}` (i.e. `Π_{s≤r<t} 3/2^{b_r} ≤ 2`) give
`3|e_t| ≤ 6|e_0| + 2Σ_{s<t}|c_s|`. (n-81d9e86359 item 1; Part 33, n-2f84355760.) -/
theorem abstract_age (e c : ℕ → ℤ) (b : ℕ → ℕ) (t : ℕ)
    (hrec : ∀ s < t, 2 ^ b s * e (s + 1) = 3 * e s + c s)
    (hcon : ∀ s ≤ t, 3 ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) ≤ 2 * 2 ^ (∑ r ∈ range t, b r)) :
    3 * |e t| ≤ 6 * |e 0| + 2 * ∑ s ∈ range t, |c s| := by
  have hu := unroll e c b t hrec
  set Bt := ∑ r ∈ range t, b r
  have hBt : (0 : ℤ) < 2 ^ Bt := by positivity
  have h0 : (3 : ℤ) ^ t ≤ 2 * 2 ^ Bt := by
    have := hcon 0 (Nat.zero_le _)
    simp only [Nat.sub_zero, range_zero, sum_empty, pow_zero, mul_one] at this
    exact_mod_cast this
  have hterm : ∀ s ∈ range t, (3 : ℤ) ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) * |c s| ≤
      2 * 2 ^ Bt * |c s| := by
    intro s hs
    rw [mem_range] at hs
    have := hcon s hs.le
    have h' : (3 : ℤ) ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) ≤ 2 * 2 ^ Bt := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h' (abs_nonneg _)
  have hS := sum_le_sum hterm
  rw [← mul_sum] at hS
  have he0 : (3 : ℤ) ^ (t + 1) * |e 0| ≤ 3 * (2 * 2 ^ Bt) * |e 0| := by
    rw [pow_succ]
    have := abs_nonneg (e 0)
    nlinarith
  have : 2 ^ Bt * (3 * |e t|) ≤ 2 ^ Bt * (6 * |e 0| + 2 * ∑ s ∈ range t, |c s|) := by
    nlinarith
  exact le_of_mul_le_mul_left this hBt

/-- Integer form with the Part 33 constants: entry `|e_0| ≤ 5`, `Σ_{s<t}|c_s| ≤ 6t + 11`
(`|c| ≤ 6` off the wrap, wrap excess `4 + 7` once each) give `|e_t| ≤ 4t + 17`
(the rational bound is `4t + 52/3 ≈ 4t + 17.34`). -/
theorem abstract_age_int (e c : ℕ → ℤ) (b : ℕ → ℕ) (t : ℕ)
    (hrec : ∀ s < t, 2 ^ b s * e (s + 1) = 3 * e s + c s)
    (hcon : ∀ s ≤ t, 3 ^ (t - s) * 2 ^ (∑ r ∈ range s, b r) ≤ 2 * 2 ^ (∑ r ∈ range t, b r))
    (h0 : |e 0| ≤ 5) (hc : ∑ s ∈ range t, |c s| ≤ 6 * t + 11) :
    |e t| ≤ 4 * t + 17 := by
  have := abstract_age e c b t hrec hcon
  omega

/-! ## §2 The lift layer (Part 33 rank lifts) -/

/-- Second difference of the rank lifts: `E_j = D_{j+1} − D_j`. -/
def E (Y : ℕ → ℤ) (j : ℕ) : ℤ := Y (j + 2) - 2 * Y (j + 1) + Y j

/-- The level carry `C_j = F_j − 2F_{j+1} + F_{j+2}`. -/
def C (F : ℕ → ℤ) (j : ℕ) : ℤ := F j - 2 * F (j + 1) + F (j + 2)

/-- Part 33 rank-lift data of a three-level cycle of `3x + d` (`d = 1`: 3x+1):
`Y_{j+S} = 3Y_j + dF_j`, `Y_{j+K} = 2Y_j`, `F_{j+K} = 2F_j`, `F_j ∈ {1,2,4}` (`j < K`), `F_0 = 4`,
`gcd(S,K) = 1`, `3^K ≤ 2^S`, `2 ≤ K`, `0 < d`. -/
structure LiftData (K S : ℕ) (d : ℤ) (Y F : ℕ → ℤ) : Prop where
  two_le : 2 ≤ K
  coprime : Nat.Coprime S K
  pow_le : 3 ^ K ≤ 2 ^ S
  d_pos : 0 < d
  recY : ∀ j, Y (j + S) = 3 * Y j + d * F j
  perY : ∀ j, Y (j + K) = 2 * Y j
  perF : ∀ j, F (j + K) = 2 * F j
  levels : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4
  F_zero : F 0 = 4

theorem E_add_S {S : ℕ} {d : ℤ} {Y F : ℕ → ℤ} (hY : ∀ j, Y (j + S) = 3 * Y j + d * F j)
    (j : ℕ) : E Y (j + S) = 3 * E Y j + d * C F j := by
  simp only [E, C]
  rw [show j + S + 2 = (j + 2) + S by ring, show j + S + 1 = (j + 1) + S by ring,
    hY j, hY (j + 1), hY (j + 2)]
  ring

theorem E_add_K {K : ℕ} {Y : ℕ → ℤ} (hYK : ∀ j, Y (j + K) = 2 * Y j) (j : ℕ) :
    E Y (j + K) = 2 * E Y j := by
  simp only [E]
  rw [show j + K + 2 = (j + 2) + K by ring, show j + K + 1 = (j + 1) + K by ring,
    hYK j, hYK (j + 1), hYK (j + 2)]
  ring

theorem E_add_mul_K {K : ℕ} {Y : ℕ → ℤ} (hYK : ∀ j, Y (j + K) = 2 * Y j) (j n : ℕ) :
    E Y (j + K * n) = 2 ^ n * E Y j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show j + K * (n + 1) = (j + K * n) + K by ring, E_add_K hYK, ih, pow_succ]
    ring

/-- **Carry recursion** (Part 33): `2^{b_j} E_{Tj} = 3E_j + d·C_j`, `Tj = (j+S) mod K`,
`b_j = ⌊(j+S)/K⌋`. -/
theorem E_rec {K S : ℕ} {d : ℤ} {Y F : ℕ → ℤ} (hY : ∀ j, Y (j + S) = 3 * Y j + d * F j)
    (hYK : ∀ j, Y (j + K) = 2 * Y j) (j : ℕ) :
    2 ^ ((j + S) / K) * E Y ((j + S) % K) = 3 * E Y j + d * C F j := by
  rw [← E_add_mul_K hYK, Nat.mod_add_div, E_add_S hY]

theorem F_mem {K : ℕ} {F : ℕ → ℤ} (h : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4) {j : ℕ}
    (hj : j < K) : 1 ≤ F j ∧ F j ≤ 4 ∧ (F j = 1 ∨ F j = 2 ∨ F j = 4) := by
  rcases h j hj with h | h | h <;> simp [h]

/-- Off the wrap (`j + 3 ≤ K`): `|C_j| ≤ 6`. -/
theorem C_off {K : ℕ} {F : ℕ → ℤ} (h : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4) {j : ℕ}
    (hj : j + 3 ≤ K) : |C F j| ≤ 6 := by
  simp only [C]
  rcases h j (by omega) with h0 | h0 | h0 <;> rcases h (j + 1) (by omega) with h1 | h1 | h1 <;>
    rcases h (j + 2) (by omega) with h2 | h2 | h2 <;> rw [h0, h1, h2] <;> norm_num

/-- First wrap rank: `C_{K−2} ∈ [1, 10]` (uses `F_K = 2F_0 = 8`). -/
theorem C_wrap₁ {K : ℕ} {F : ℕ → ℤ} (hK : 2 ≤ K) (h : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4)
    (hFK : ∀ j, F (j + K) = 2 * F j) (hF0 : F 0 = 4) :
    1 ≤ C F (K - 2) ∧ C F (K - 2) ≤ 10 := by
  have hK8 : F (K - 2 + 2) = 8 := by
    rw [show K - 2 + 2 = 0 + K by omega, hFK, hF0]; norm_num
  simp only [C]
  rw [hK8, show K - 2 + 1 = K - 1 by omega]
  rcases h (K - 2) (by omega) with h0 | h0 | h0 <;> rcases h (K - 1) (by omega) with h1 | h1 | h1 <;>
    rw [h0, h1] <;> norm_num

/-- Second wrap rank: `C_{K−1} ∈ [−13, −4]` (uses `F_K = 8`, `F_{K+1} = 2F_1`). -/
theorem C_wrap₂ {K : ℕ} {F : ℕ → ℤ} (hK : 2 ≤ K) (h : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4)
    (hFK : ∀ j, F (j + K) = 2 * F j) (hF0 : F 0 = 4) :
    -13 ≤ C F (K - 1) ∧ C F (K - 1) ≤ -4 := by
  have hK8 : F (K - 1 + 1) = 8 := by
    rw [show K - 1 + 1 = 0 + K by omega, hFK, hF0]; norm_num
  have hK1 : F (K - 1 + 2) = 2 * F 1 := by
    rw [show K - 1 + 2 = 1 + K by omega, hFK]
  simp only [C]
  rw [hK8, hK1]
  rcases h (K - 1) (by omega) with h0 | h0 | h0 <;> rcases h 1 (by omega) with h1 | h1 | h1 <;>
    rw [h0, h1] <;> norm_num

/-- Every rank: `−13 ≤ C_j ≤ 10`. -/
theorem C_range {K : ℕ} {F : ℕ → ℤ} (hK : 2 ≤ K) (h : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4)
    (hFK : ∀ j, F (j + K) = 2 * F j) (hF0 : F 0 = 4) {j : ℕ} (hj : j < K) :
    -13 ≤ C F j ∧ C F j ≤ 10 := by
  by_cases h3 : j + 3 ≤ K
  · have := C_off h h3; constructor <;> [linarith [neg_abs_le (C F j)]; linarith [le_abs_self (C F j)]]
  · by_cases h2 : j = K - 2
    · subst h2; have := C_wrap₁ hK h hFK hF0; constructor <;> linarith
    · have h1 : j = K - 1 := by omega
      subst h1; have := C_wrap₂ hK h hFK hF0; constructor <;> linarith

/-- Wrap counting: along an injective orbit piece in `[0, K)`, `Σ_{s<a}|C(u_s)| ≤ 6a + 11`. -/
theorem sum_abs_C_le {K : ℕ} {F : ℕ → ℤ} (hK : 2 ≤ K) (h : ∀ j < K, F j = 1 ∨ F j = 2 ∨ F j = 4)
    (hFK : ∀ j, F (j + K) = 2 * F j) (hF0 : F 0 = 4) (u : ℕ → ℕ) (a : ℕ)
    (hu : ∀ s < a, u s < K) (hinj : Set.InjOn u (range a)) :
    ∑ s ∈ range a, |C F (u s)| ≤ 6 * a + 11 := by
  set g : ℕ → ℤ := fun i => max (|C F i| - 6) 0 with hg
  have hle : ∀ s ∈ range a, |C F (u s)| ≤ 6 + g (u s) := by
    intro s _; simp only [hg]; have := le_max_left (|C F (u s)| - 6) 0; linarith
  have h1 := sum_le_sum hle
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h1
  have himg : ∑ s ∈ range a, g (u s) = ∑ i ∈ (range a).image u, g i := (sum_image hinj).symm
  have hsub : (range a).image u ⊆ range K := by
    intro i hi
    rw [mem_image] at hi
    obtain ⟨s, hs, rfl⟩ := hi
    exact mem_range.mpr (hu s (mem_range.mp hs))
  have hgnn : ∀ i, 0 ≤ g i := fun i => le_max_right _ _
  have hK' : ∑ i ∈ (range a).image u, g i ≤ ∑ i ∈ range K, g i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hgnn i)
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
  have hzero : ∑ i ∈ range k, g i = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [mem_range] at hi
    have := C_off h (show i + 3 ≤ k + 2 by omega)
    simp only [hg]; exact max_eq_right (by linarith)
  have hw1 : g k ≤ 4 := by
    have := C_wrap₁ hK h hFK hF0
    rw [show k + 2 - 2 = k by omega] at this
    simp only [hg]; apply max_le _ (by norm_num)
    rw [abs_of_pos (by linarith)]; linarith
  have hw2 : g (k + 1) ≤ 7 := by
    have := C_wrap₂ hK h hFK hF0
    rw [show k + 2 - 1 = k + 1 by omega] at this
    simp only [hg]; apply max_le _ (by norm_num)
    rw [abs_of_neg (by linarith)]; linarith
  rw [sum_range_succ, sum_range_succ, hzero] at hK'
  linarith

/-! ## §3 The `T`-orbit and the contraction -/

/-- `T j = (j + S) mod K` (the rank permutation). -/
def T (K S j : ℕ) : ℕ := (j + S) % K

/-- `P = T⁻¹` on `[0, K)`: `P j = (j + (K−1)S) mod K`. -/
def P (K S j : ℕ) : ℕ := (j + (K - 1) * S) % K

theorem T_P {K S : ℕ} (hK : 0 < K) (j : ℕ) : T K S (P K S j) = j % K := by
  simp only [T, P]
  rw [Nat.mod_add_mod, add_assoc, show (K - 1) * S + S = K * S by
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp; ring, Nat.add_mul_mod_self_left]

theorem P_lt {K S : ℕ} (hK : 0 < K) (j : ℕ) : P K S j < K := Nat.mod_lt _ hK

theorem P_iter_lt {K S : ℕ} (hK : 0 < K) {j : ℕ} (hj : j < K) (n : ℕ) : (P K S)^[n] j < K := by
  cases n with
  | zero => simpa using hj
  | succ n => rw [Function.iterate_succ_apply']; exact P_lt hK _

theorem P_iter {K S : ℕ} {j : ℕ} (hj : j < K) (n : ℕ) :
    (P K S)^[n] j = (j + n * ((K - 1) * S)) % K := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hj]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [P]
    rw [Nat.mod_add_mod]
    congr 1
    ring

theorem coprime_pred {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) :
    Nat.gcd K ((K - 1) * S) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have h1 : Nat.Coprime (k + 1) k := by
    have : Nat.Coprime k (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    exact this.symm
  have h2 : Nat.Coprime (k + 1) ((k + 1 - 1) * S) := by
    simp only [Nat.add_sub_cancel]
    exact Nat.Coprime.mul_right h1 hcop.symm
  exact h2

theorem P_iter_inj {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {j : ℕ} (hj : j < K)
    {n n' : ℕ} (hn : n < K) (hn' : n' < K) (h : (P K S)^[n] j = (P K S)^[n'] j) : n = n' := by
  rw [P_iter hj, P_iter hj] at h
  have h1 : j + n * ((K - 1) * S) ≡ j + n' * ((K - 1) * S) [MOD K] := h
  have h2 := Nat.ModEq.add_left_cancel' j h1
  have h3 := Nat.ModEq.cancel_right_of_coprime (coprime_pred hK hcop) h2
  unfold Nat.ModEq at h3
  rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at h3

theorem P_iter_surj {K S : ℕ} (hK : 0 < K) (hcop : Nat.Coprime S K) {j : ℕ} (hj : j < K)
    {i : ℕ} (hi : i < K) : ∃ n < K, (P K S)^[n] j = i := by
  have hinj : Set.InjOn (fun n => (P K S)^[n] j) (range K) := by
    intro n hn n' hn' h
    exact P_iter_inj hK hcop hj (mem_range.mp hn) (mem_range.mp hn') h
  have hsub : (range K).image (fun n => (P K S)^[n] j) ⊆ range K := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨n, _, rfl⟩ := hx
    exact mem_range.mpr (P_iter_lt hK hj n)
  have heq := eq_of_subset_of_card_le hsub (by rw [card_image_of_injOn hinj])
  have : i ∈ (range K).image (fun n => (P K S)^[n] j) := by rw [heq]; exact mem_range.mpr hi
  rw [mem_image] at this
  obtain ⟨n, hn, h⟩ := this
  exact ⟨n, mem_range.mp hn, h⟩

theorem T_iter_P_iter {K S : ℕ} (hK : 0 < K) {x : ℕ} (hx : x < K) (s : ℕ) :
    (T K S)^[s] ((P K S)^[s] x) = x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T_P hK,
      Nat.mod_eq_of_lt (P_iter_lt hK hx s), ih]

/-- Forward orbit from the entry `P^a j` retraces the backward steps. -/
theorem T_iter_entry {K S : ℕ} (hK : 0 < K) {j : ℕ} (hj : j < K) {a s : ℕ} (hs : s ≤ a) :
    (T K S)^[s] ((P K S)^[a] j) = (P K S)^[a - s] j := by
  rw [show a = s + (a - s) by omega, Function.iterate_add_apply, show s + (a - s) - s = a - s by omega,
    T_iter_P_iter hK (P_iter_lt hK hj _)]

theorem T_iter_lt {K S : ℕ} (hK : 0 < K) {y : ℕ} (hy : y < K) (t : ℕ) : (T K S)^[t] y < K := by
  cases t with
  | zero => simpa using hy
  | succ t => rw [Function.iterate_succ_apply']; exact Nat.mod_lt _ hK

/-- `K·B_t + u_t = u_0 + tS` along the orbit `u_t = T^t y`, `b(z) = ⌊(z+S)/K⌋`. -/
theorem orbit_sum {K S : ℕ} {y : ℕ} (t : ℕ) :
    K * ∑ r ∈ range t, ((T K S)^[r] y + S) / K + (T K S)^[t] y = y + t * S := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Function.iterate_succ_apply']
    have := Nat.div_add_mod ((T K S)^[t] y + S) K
    simp only [T] at this ⊢
    nlinarith

/-- **Window contraction** (world `3^K ≤ 2^S`): `3^{t−s}·2^{B_s} ≤ 2·2^{B_t}` along the orbit. -/
theorem orbit_contraction {K S : ℕ} (hK : 0 < K) (h3 : 3 ^ K ≤ 2 ^ S) {y : ℕ} (hy : y < K)
    {s t : ℕ} (hst : s ≤ t) :
    3 ^ (t - s) * 2 ^ (∑ r ∈ range s, ((T K S)^[r] y + S) / K) ≤
      2 * 2 ^ (∑ r ∈ range t, ((T K S)^[r] y + S) / K) := by
  have es := orbit_sum (K := K) (S := S) (y := y) s
  have et := orbit_sum (K := K) (S := S) (y := y) t
  set Bs := ∑ r ∈ range s, ((T K S)^[r] y + S) / K
  set Bt := ∑ r ∈ range t, ((T K S)^[r] y + S) / K
  have hut := T_iter_lt (S := S) hK hy t
  obtain ⟨n, rfl⟩ : ∃ n, t = s + n := ⟨t - s, by omega⟩
  rw [show s + n - s = n by omega]
  have hlin : K * Bs + n * S ≤ K * (Bt + 1) := by
    have h1 : (s + n) * S = s * S + n * S := by ring
    have h2 : K * (Bt + 1) = K * Bt + K := by ring
    rw [h2]
    omega
  rw [← Nat.pow_le_pow_iff_left (show K ≠ 0 by omega)]
  calc (3 ^ n * 2 ^ Bs) ^ K = (3 ^ K) ^ n * 2 ^ (K * Bs) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm n K, mul_comm Bs K]
    _ ≤ (2 ^ S) ^ n * 2 ^ (K * Bs) := by
        apply Nat.mul_le_mul_right; exact Nat.pow_le_pow_left h3 n
    _ = 2 ^ (K * Bs + n * S) := by rw [← pow_mul, ← pow_add, mul_comm S n, add_comm]
    _ ≤ 2 ^ (K * (Bt + 1)) := Nat.pow_le_pow_right (by norm_num) hlin
    _ = (2 * 2 ^ Bt) ^ K := by rw [← pow_succ', ← pow_mul, mul_comm]

/-! ## §4 Ages -/

/-- Class of a rank: `true` iff `E_j ≥ 1`. -/
def cls (Y : ℕ → ℤ) (j : ℕ) : Bool := decide (1 ≤ E Y j)

/-- Stepping back `m+1` times changes the class. -/
def Q (K S : ℕ) (Y : ℕ → ℤ) (j m : ℕ) : Prop := cls Y ((P K S)^[m + 1] j) ≠ cls Y j

instance (K S : ℕ) (Y : ℕ → ℤ) (j : ℕ) : DecidablePred (Q K S Y j) := fun m => by
  unfold Q; infer_instance

/-- `age j`: the `T`-distance from the entry of the maximal constant-class `T`-run
through `j` (0 if no class change exists, i.e. in the one-class case). -/
noncomputable def age (K S : ℕ) (Y : ℕ → ℤ) (j : ℕ) : ℕ := by
  classical exact if h : ∃ m, Q K S Y j m then Nat.find h else 0

theorem age_eq {K S : ℕ} {Y : ℕ → ℤ} {j : ℕ} (h : ∃ m, Q K S Y j m) :
    age K S Y j = Nat.find h := by
  unfold age
  simp [h]

/-- If some rank has the other class, a class change is met within `K − 1` back-steps. -/
theorem exists_Q {K S : ℕ} {Y : ℕ → ℤ} (hK : 0 < K) (hcop : Nat.Coprime S K) {j : ℕ}
    (hj : j < K) (hmix : ∃ i < K, cls Y i ≠ cls Y j) : ∃ m, m + 1 < K ∧ Q K S Y j m := by
  obtain ⟨i, hi, hne⟩ := hmix
  obtain ⟨n, hn, rfl⟩ := P_iter_surj (S := S) hK hcop hj hi
  cases n with
  | zero => exact absurd rfl hne
  | succ m => exact ⟨m, hn, hne⟩

theorem age_spec {K S : ℕ} {Y : ℕ → ℤ} {j : ℕ} (h : ∃ m, Q K S Y j m) :
    Q K S Y j (age K S Y j) := by
  rw [age_eq h]; exact Nat.find_spec h

theorem cls_iter {K S : ℕ} {Y : ℕ → ℤ} {j : ℕ} (h : ∃ m, Q K S Y j m) {s : ℕ}
    (hs : s ≤ age K S Y j) : cls Y ((P K S)^[s] j) = cls Y j := by
  cases s with
  | zero => rfl
  | succ m =>
    have hm : m < Nat.find h := by rw [← age_eq h]; omega
    have := Nat.find_min h hm
    simp only [Q, ne_eq, not_not] at this
    exact this

theorem age_succ_lt {K S : ℕ} {Y : ℕ → ℤ} (hK : 0 < K) (hcop : Nat.Coprime S K) {j : ℕ}
    (hj : j < K) (hmix : ∃ i < K, cls Y i ≠ cls Y j) : age K S Y j + 1 < K := by
  obtain ⟨m, hm, hQ⟩ := exists_Q hK hcop hj hmix
  have h : ∃ m, Q K S Y j m := ⟨m, hQ⟩
  rw [age_eq h]
  have := Nat.find_min' h hQ
  omega

/-- Ages decrease by one per back-step inside the run. -/
theorem age_back {K S : ℕ} {Y : ℕ → ℤ} {j : ℕ} (h : ∃ m, Q K S Y j m) {n : ℕ}
    (hn : n ≤ age K S Y j) : age K S Y ((P K S)^[n] j) = age K S Y j - n := by
  have hiff : ∀ m, Q K S Y ((P K S)^[n] j) m ↔ Q K S Y j (m + n) := by
    intro m
    simp only [Q]
    rw [cls_iter h hn, ← Function.iterate_add_apply, show m + 1 + n = m + n + 1 by omega]
  have hQa : Q K S Y j (age K S Y j - n + n) := by
    rw [show age K S Y j - n + n = age K S Y j by omega]
    exact age_spec h
  have h' : ∃ m, Q K S Y ((P K S)^[n] j) m := ⟨age K S Y j - n, (hiff _).mpr hQa⟩
  rw [age_eq h']
  apply le_antisymm
  · apply Nat.find_min' h'
    rw [hiff, show age K S Y j - n + n = age K S Y j by omega]
    exact age_spec h
  · apply Nat.le_of_not_lt
    intro hlt
    have hq := (hiff _).mp (Nat.find_spec h')
    have : Nat.find h' + n < Nat.find h := by rw [← age_eq h]; omega
    exact Nat.find_min h this hq

/-! ## §5 The two-sided age lemma -/

/-- Entry bound: at the entry `y` of a run (predecessor `P y` of the other class),
`2|E_y| ≤ 13d − 3` (for `d = 1`: `|E_y| ≤ 5`). Entering `E ≥ 1`: `2E_y ≤ 2^b E_y ≤ dC ≤ 10d`;
entering `E ≤ 0`: `2E_y ≥ 2^b E_y = 3E_p + dC ≥ 3 − 13d`. -/
theorem entry_bound {K S : ℕ} {d : ℤ} {Y F : ℕ → ℤ} (L : LiftData K S d Y F) {y : ℕ}
    (hy : y < K) (hne : cls Y (P K S y) ≠ cls Y y) : 2 * |E Y y| ≤ 13 * d - 3 := by
  have hK : 0 < K := by have := L.two_le; omega
  set p := P K S y
  have hp : p < K := P_lt hK y
  have hrec := E_rec (F := F) L.recY L.perY p
  have hTp : (p + S) % K = y := by
    have := T_P (S := S) hK y; simp only [T] at this; rwa [Nat.mod_eq_of_lt hy] at this
  rw [hTp] at hrec
  have hKS : K ≤ S := by
    by_contra hlt
    push Not at hlt
    have h1 : 2 ^ S < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hlt
    have h2 : 2 ^ K ≤ 3 ^ K := Nat.pow_le_pow_left (by norm_num) K
    have := L.pow_le
    omega
  have hb : 1 ≤ (p + S) / K := by
    rw [Nat.le_div_iff_mul_le hK]; omega
  have h2b : (2 : ℤ) ≤ 2 ^ ((p + S) / K) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((p + S) / K) := pow_le_pow_right₀ (by norm_num) hb
  have hC := C_range L.two_le L.levels L.perF L.F_zero hp
  have hd := L.d_pos
  simp only [cls, ne_eq, decide_eq_decide] at hne
  by_cases hy1 : 1 ≤ E Y y
  · have hp0 : E Y p ≤ 0 := by by_contra hc; exact hne ⟨fun _ => hy1, fun _ => by omega⟩
    rw [abs_of_pos (by omega)]
    nlinarith
  · have hp1 : 1 ≤ E Y p := by by_contra hc; exact hne ⟨fun h => absurd h hc, fun h => absurd h hy1⟩
    push Not at hy1
    rw [abs_of_nonpos (by omega)]
    nlinarith

/-- **Two-sided age lemma** (n-81d9e86359 item 1; Part 33, n-2f84355760). If the lift has both
classes (`E ≤ 0` somewhere — non-convex — and `E ≥ 1` somewhere), then for every rank `j < K`,
`3|E_j| ≤ d·(12·age(j) + 61) − 9`. For `d = 1` this is `3|E_j| ≤ 12·age(j) + 52`, i.e.
`|E_j| ≤ 4·age(j) + 17.34` (`age_lemma_one`: `≤ 4·age(j) + 17`). -/
theorem age_lemma {K S : ℕ} {d : ℤ} {Y F : ℕ → ℤ} (L : LiftData K S d Y F) {j : ℕ} (hj : j < K)
    (hmix : ∃ i < K, cls Y i ≠ cls Y j) :
    3 * |E Y j| ≤ d * (12 * age K S Y j + 61) - 9 := by
  have hK : 0 < K := by have := L.two_le; omega
  obtain ⟨m0, _, hQ0⟩ := exists_Q hK L.coprime hj hmix
  have hex : ∃ m, Q K S Y j m := ⟨m0, hQ0⟩
  set a := age K S Y j with ha
  have haK := age_succ_lt hK L.coprime hj hmix
  set y := (P K S)^[a] j with hy
  have hyK : y < K := P_iter_lt hK hj a
  set u : ℕ → ℕ := fun s => (T K S)^[s] y with hu
  have hu_lt : ∀ s, u s < K := fun s => T_iter_lt hK hyK s
  have hu_eq : ∀ s ≤ a, u s = (P K S)^[a - s] j := fun s hs => T_iter_entry hK hj hs
  have hua : u a = j := by rw [hu_eq a le_rfl, Nat.sub_self]; rfl
  -- recursion along the orbit
  have hrec : ∀ s < a, 2 ^ ((u s + S) / K) * E Y (u (s + 1)) = 3 * E Y (u s) + d * C F (u s) := by
    intro s _
    have : u (s + 1) = (u s + S) % K := by simp only [hu]; rw [Function.iterate_succ_apply']; rfl
    rw [this]
    exact E_rec L.recY L.perY (u s)
  have hcon : ∀ s ≤ a, 3 ^ (a - s) * 2 ^ (∑ r ∈ range s, (u r + S) / K) ≤
      2 * 2 ^ (∑ r ∈ range a, (u r + S) / K) := fun s hs =>
    orbit_contraction hK L.pow_le hyK hs
  have habs := abstract_age (fun s => E Y (u s)) (fun s => d * C F (u s)) (fun s => (u s + S) / K)
    a hrec hcon
  simp only [hua] at habs
  -- entry
  have hentry : 2 * |E Y (u 0)| ≤ 13 * d - 3 := by
    have hu0 : u 0 = y := rfl
    rw [hu0]
    apply entry_bound L hyK
    have h1 : cls Y y = cls Y j := cls_iter hex le_rfl
    have h2 := age_spec hex
    simp only [Q] at h2
    rw [h1, show P K S y = (P K S)^[a + 1] j by rw [hy, Function.iterate_succ_apply']]
    exact h2
  -- wrap counting
  have hinj : Set.InjOn u (range a) := by
    intro s hs s' hs' h
    rw [mem_coe, mem_range] at hs hs'
    rw [hu_eq s hs.le, hu_eq s' hs'.le] at h
    have := P_iter_inj hK L.coprime hj (n := a - s) (n' := a - s') (by omega) (by omega) h
    omega
  have hsumC := sum_abs_C_le L.two_le L.levels L.perF L.F_zero u a (fun s _ => hu_lt s) hinj
  have hd := L.d_pos
  have hsum : ∑ s ∈ range a, |d * C F (u s)| = d * ∑ s ∈ range a, |C F (u s)| := by
    rw [mul_sum]; apply sum_congr rfl; intro s _; rw [abs_mul, abs_of_pos hd]
  rw [hsum] at habs
  nlinarith

/-- The `3x+1` form (`d = 1`): `|E_j| ≤ 4·age(j) + 17`. -/
theorem age_lemma_one {K S : ℕ} {Y F : ℕ → ℤ} (L : LiftData K S 1 Y F) {j : ℕ} (hj : j < K)
    (hmix : ∃ i < K, cls Y i ≠ cls Y j) : |E Y j| ≤ 4 * age K S Y j + 17 := by
  have := age_lemma L hj hmix
  omega

/-! ## §6 Sum of ages -/

/-- A `K`-tuple of values `< K` whose value set is downward closed sums to at most `K(K−1)/2`. -/
theorem two_mul_sum_le_of_downclosed (K : ℕ) (a : ℕ → ℕ) (hlt : ∀ j < K, a j < K)
    (hdown : ∀ j < K, ∀ s ≤ a j, ∃ i < K, a i = s) :
    2 * ∑ j ∈ range K, a j ≤ K * (K - 1) := by
  have hlayer : ∑ j ∈ range K, a j = ∑ r ∈ range K, #((range K).filter (fun j => r < a j)) := by
    calc ∑ j ∈ range K, a j
        = ∑ j ∈ range K, ∑ r ∈ range K, (if r < a j then 1 else 0) := by
          apply sum_congr rfl
          intro j hj
          rw [sum_boole, Nat.cast_id]
          have : (range K).filter (fun r => r < a j) = range (a j) := by
            ext r; simp only [mem_filter, mem_range]
            have := hlt j (mem_range.mp hj); omega
          rw [this, card_range]
      _ = ∑ r ∈ range K, ∑ j ∈ range K, (if r < a j then 1 else 0) := sum_comm
      _ = ∑ r ∈ range K, #((range K).filter (fun j => r < a j)) := by
          apply sum_congr rfl; intro r _; rw [sum_boole, Nat.cast_id]
  have hcount : ∀ r ∈ range K, #((range K).filter (fun j => r < a j)) ≤ K - 1 - r := by
    intro r hr
    rw [mem_range] at hr
    by_cases hne : ((range K).filter (fun j => r < a j)).Nonempty
    · obtain ⟨j0, hj0⟩ := hne
      rw [mem_filter, mem_range] at hj0
      have hsub : range (r + 1) ⊆ ((range K).filter (fun j => ¬ r < a j)).image a := by
        intro s hs
        rw [mem_range] at hs
        obtain ⟨i, hi, hai⟩ := hdown j0 hj0.1 s (by omega)
        rw [mem_image]
        exact ⟨i, by rw [mem_filter, mem_range]; exact ⟨hi, by omega⟩, hai⟩
      have h1 := card_le_card hsub
      have h2 := card_image_le (s := (range K).filter (fun j => ¬ r < a j)) (f := a)
      have h3 := card_filter_add_card_filter_not (s := range K) (fun j => r < a j)
      rw [card_range] at h1 h3
      omega
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, card_empty]; exact Nat.zero_le _
  have h := sum_le_sum hcount
  have hrefl : ∑ r ∈ range K, (K - 1 - r) = ∑ r ∈ range K, r := sum_range_reflect (fun r => r) K
  have hid := sum_range_id_mul_two K
  rw [hlayer]
  omega

/-- `2Σ_{j<K} age(j) ≤ K(K−1)` when both classes occur. -/
theorem two_mul_sum_age_le {K S : ℕ} {Y : ℕ → ℤ} (hK : 0 < K) (hcop : Nat.Coprime S K)
    (hboth : ∀ j < K, ∃ i < K, cls Y i ≠ cls Y j) :
    2 * ∑ j ∈ range K, age K S Y j ≤ K * (K - 1) := by
  apply two_mul_sum_le_of_downclosed K (age K S Y)
  · intro j hj; have := age_succ_lt hK hcop hj (hboth j hj); omega
  · intro j hj s hs
    obtain ⟨m, _, hQ⟩ := exists_Q hK hcop hj (hboth j hj)
    have hex : ∃ m, Q K S Y j m := ⟨m, hQ⟩
    refine ⟨(P K S)^[age K S Y j - s] j, P_iter_lt hK hj _, ?_⟩
    rw [age_back hex (by omega)]
    omega

/-! ## §7 The corollary `m ≤ d(K³ + 8K²)` -/

/-- Telescoping: `Σ_{j<K} D_j = Y_K − Y_0 = Y_0`; `D_j = D_0 + Σ_{i<j} E_i`; `D_0 = Σ_{i<K} E_i`. -/
theorem D_eq (Y : ℕ → ℤ) (j : ℕ) :
    Y (j + 1) - Y j = (Y 1 - Y 0) + ∑ i ∈ range j, E Y i := by
  have := sum_range_sub (fun i => Y (i + 1) - Y i) j
  have hE : ∀ i, E Y i = (Y (i + 1 + 1) - Y (i + 1)) - (Y (i + 1) - Y i) := by
    intro i; simp only [E]; ring
  simp only [hE]
  linarith

/-- **Corollary** (n-81d9e86359 item 2). A non-convex three-level lift (some `E_j ≤ 0`, ranks
increasing `Y_0 < Y_1`) has `3Y_0 ≤ 12dK³ + (110d − 18)K²` (for `d = 1`: `3Y_0 ≤ 12K³ + 92K²`).
Proof: `A = Σ|E| ≤ (6dK(K−1) + (61d−9)K)/3` from the age lemma and `2Σ age ≤ K(K−1)`;
`D_j ≤ D_0 + Σ_{i<j}E_i ≤ 2A`; `Y_0 = Y_K − Y_0 = Σ_{j<K} D_j ≤ 2KA`. -/
theorem nonconvex_bound {K S : ℕ} {d : ℤ} {Y F : ℕ → ℤ} (L : LiftData K S d Y F)
    (hD0 : Y 0 < Y 1) (hnc : ∃ j < K, E Y j ≤ 0) :
    3 * Y 0 ≤ 12 * d * K ^ 3 + (110 * d - 18) * K ^ 2 := by
  have hK : 0 < K := by have := L.two_le; omega
  have hd := L.d_pos
  -- D_0 = Σ E
  have hDK := D_eq Y K
  have hYK0 : Y K = 2 * Y 0 := by simpa using L.perY 0
  have hYK1 : Y (K + 1) = 2 * Y 1 := by rw [add_comm]; exact L.perY 1
  rw [hYK0, hYK1] at hDK
  have hsumE : ∑ i ∈ range K, E Y i = Y 1 - Y 0 := by linarith
  -- both classes occur
  have hpos : ∃ j < K, 1 ≤ E Y j := by
    by_contra hc
    push Not at hc
    have : ∑ i ∈ range K, E Y i ≤ ∑ i ∈ range K, (0 : ℤ) :=
      sum_le_sum (fun i hi => by have := hc i (mem_range.mp hi); omega)
    simp at this; linarith
  have hboth : ∀ j < K, ∃ i < K, cls Y i ≠ cls Y j := by
    intro j hj
    obtain ⟨i1, hi1, he1⟩ := hpos
    obtain ⟨i0, hi0, he0⟩ := hnc
    by_cases hcj : 1 ≤ E Y j
    · exact ⟨i0, hi0, by simp only [cls, ne_eq, decide_eq_decide]; omega⟩
    · exact ⟨i1, hi1, by simp only [cls, ne_eq, decide_eq_decide]; omega⟩
  -- A := Σ|E|
  set A := ∑ i ∈ range K, |E Y i| with hA
  have hAbound : 3 * A ≤ d * (6 * K * (K - 1 : ℤ) + 61 * K) - 9 * K := by
    have h1 : ∀ j ∈ range K, 3 * |E Y j| ≤ d * (12 * age K S Y j + 61) - 9 :=
      fun j hj => age_lemma L (mem_range.mp hj) (hboth j (mem_range.mp hj))
    have h2 := sum_le_sum h1
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, sum_const, card_range, ← mul_sum,
      sum_const, card_range] at h2
    have h3 := two_mul_sum_age_le hK L.coprime hboth
    have h3' : (2 : ℤ) * ∑ j ∈ range K, (age K S Y j : ℤ) ≤ K * (K - 1 : ℤ) := by
      have : ((2 * ∑ j ∈ range K, age K S Y j : ℕ) : ℤ) ≤ ((K * (K - 1) : ℕ) : ℤ) :=
        by exact_mod_cast h3
      push_cast [Nat.cast_sub (show 1 ≤ K by omega)] at this; linarith
    simp only [nsmul_eq_mul] at h2
    nlinarith
  -- D_j ≤ 2A for j < K
  have hD : ∀ j ∈ range K, Y (j + 1) - Y j ≤ 2 * A := by
    intro j hj
    rw [mem_range] at hj
    rw [D_eq Y j]
    have h1 : Y 1 - Y 0 ≤ A := by
      rw [← hsumE]; exact sum_le_sum (fun i _ => le_abs_self _)
    have h2 : ∑ i ∈ range j, E Y i ≤ A := by
      calc ∑ i ∈ range j, E Y i ≤ ∑ i ∈ range j, |E Y i| := sum_le_sum (fun i _ => le_abs_self _)
        _ ≤ A := sum_le_sum_of_subset_of_nonneg (range_mono hj.le) (fun i _ _ => abs_nonneg _)
    linarith
  have hY0 : ∑ j ∈ range K, (Y (j + 1) - Y j) = Y 0 := by
    rw [sum_range_sub, hYK0]; ring
  have hsumD := sum_le_sum hD
  rw [hY0, sum_const, card_range, nsmul_eq_mul] at hsumD
  have hKz : (0 : ℤ) ≤ K := by positivity
  nlinarith

/-- With `4m ≤ Y_0` (`Y_0 = 4x_0`, `x_0 ≥ m`; Part 33: equality) (world `3x + d`): `6m ≤ 6dK³ + (55d − 9)K²`, hence `m ≤ d(K³ + 10K²)`. -/
theorem nonconvex_m_le {K S : ℕ} {d : ℤ} {Y F : ℕ → ℤ} (L : LiftData K S d Y F) (m : ℤ)
    (hm : 4 * m ≤ Y 0) (hD0 : Y 0 < Y 1) (hnc : ∃ j < K, E Y j ≤ 0) :
    6 * m ≤ 6 * d * K ^ 3 + (55 * d - 9) * K ^ 2 ∧ m ≤ d * (K ^ 3 + 10 * K ^ 2) := by
  have h := nonconvex_bound L hD0 hnc
  have hd := L.d_pos
  have hK2 : (0 : ℤ) ≤ (K : ℤ) ^ 2 := by positivity
  constructor
  · nlinarith
  · nlinarith

/-- **3x+1** (`d = 1`, n-81d9e86359 item 2): a non-convex three-level cycle (Part 33
normalization) has `3m ≤ 3K³ + 23K²`, so `m ≤ K³ + 8K²`. -/
theorem nonconvex_m_le_one {K S : ℕ} {Y F : ℕ → ℤ} (L : LiftData K S 1 Y F) (m : ℤ)
    (hm : 4 * m ≤ Y 0) (hD0 : Y 0 < Y 1) (hnc : ∃ j < K, E Y j ≤ 0) :
    3 * m ≤ 3 * K ^ 3 + 23 * K ^ 2 ∧ m ≤ K ^ 3 + 8 * K ^ 2 := by
  have h := (nonconvex_m_le L m hm hD0 hnc).1
  have hK2 : (0 : ℤ) ≤ (K : ℤ) ^ 2 := by positivity
  constructor <;> nlinarith

end CollatzConjecture.Ceiling.ThreeLevelAgeLemma
