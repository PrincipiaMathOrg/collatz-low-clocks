import Collatz.Community.Ledger.AkPrefixInjectivity
import Collatz.Community.Ledger.AffinePairLyapunovDichotomy

/-!
# Exponential decay of the `A_k` density, and `G`-multiplicity `O(K^0.95)`

Part lean-ca34664f25d6, from n-056114058e. `AkPrefixInjectivity` (landed) defines the scaled class
set `Ak k` and proves `|A_k| = #ballot words` (`card_Ak_eq`). This module counts ballot words.

* `card_ballot_le`: a ballot word is determined by its value set in `[1, k)`. That set has size
  `R = Rplus - 1` with `2^k < 3^(R+1)`, so
  `|A_k| ≤ ∑_{R < k, 2^k < 3^(R+1)} C(k-1, R)`. This is the prefix count of the note.
* `ballot_sum_le`: on each admitted `R`, `1 ≤ √3^(R+1) / √2^k`. Summing against the binomial
  theorem gives `∑ ≤ √3 (1+√3)^(k-1) / √2^k`.
* `Ak_card_le`: `|A_k| ≤ √6 · ρ^(k-1) · 2^(k-2)` with `ρ = (1+√3)/(2√2) ≈ 0.965926`
  (`AffinePairLyapunovDichotomy.rho`, the fair-parity mean square-root factor). This is the
  exponential decay of the density `|A_k| / 2^(k-2)`, with the same base as the note's Chernoff
  bound. `rho_lt`, `sqrt_six_lt` and `Ak_density_le` turn it into
  `|A_k| / 2^(k-2) ≤ 2.45 · 0.966^(k-1)`. The note states 2.44 from its Chernoff rounding; this
  elementary route gives `√6 < 2.45`.
* `multiplicity_le`, `multiplicity_pow_lt`: if `m ≤ |A_k| (⌊K / 2^(k-2)⌋ + 1)` with
  `2^(k-2) ≤ K < 2^(k-1)` (the multiplicity relation of n-f2d30cbb9c, taken as a hypothesis), then
  `m ≤ 2√6 K ρ^(k-1)` and `(m / (2√6))^20 < K^19`, i.e. `m < 2√6 · K^0.95`. This uses
  `ρ^20 < 1/2` (`rho_pow_twenty_lt`). `exists_scale` supplies such a `k ≥ 4` for every `K ≥ 4`.
-/

namespace CollatzConjecture.AkBallotDensity

open CollatzConjecture.AkPrefix Finset
open CollatzConjecture.AffinePairLyapunovDichotomy (rho rho_pos rho_sq)

/-- The values of a word that lie in `[1, k)`. -/
def lowSet {k : ℕ} (f : Fin k → ℕ) : Finset ℕ :=
  (univ.image f).filter (fun v => 1 ≤ v ∧ v < k)

section Ballot

variable {k : ℕ} {f : Fin k → ℕ}

lemma admissible_zero (hf : AdmissibleFin k f) (i : Fin k) (hi : i.val = 0) : f i = 0 := by
  have h := hf.1 i
  rw [hi, pow_zero] at h
  by_contra hne
  have h2 : 2 ≤ 2 ^ f i :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ f i := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.mpr hne)
  omega

lemma ballot_low (hk : 1 ≤ k) (hb : BallotFin k f) (i : Fin k) (hi : i.val < Rplus f) :
    f i < k := by
  have h := extFun_lt_of_lt_rplus hk hb.1 i.isLt hi
  rwa [extFun_apply_val] at h

lemma ballot_high (hb : BallotFin k f) (i : Fin k) (hi : Rplus f ≤ i.val) : k ≤ f i := by
  rw [hb.2.2 i hi]; omega

lemma ballot_pos (hk : 1 ≤ k) (hb : BallotFin k f) (i : Fin k) (hi : 1 ≤ i.val) : 1 ≤ f i := by
  have h0 := admissible_zero hb.1 ⟨0, by omega⟩ rfl
  have := hb.1.2 ⟨0, by omega⟩ i (by rw [Fin.lt_def]; simp; omega)
  omega

lemma mem_lowSet (hk : 1 ≤ k) (hb : BallotFin k f) (v : ℕ) :
    v ∈ lowSet f ↔ ∃ i : Fin k, 1 ≤ i.val ∧ i.val < Rplus f ∧ f i = v := by
  unfold lowSet
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨i, -, rfl⟩, h1, h2⟩
    refine ⟨i, ?_, ?_, rfl⟩
    · by_contra h0
      have := admissible_zero hb.1 i (by omega)
      omega
    · by_contra hR
      have := ballot_high hb i (by omega)
      omega
  · rintro ⟨i, h1, h2, rfl⟩
    exact ⟨⟨i, mem_univ _, rfl⟩, ballot_pos hk hb i h1, ballot_low hk hb i h2⟩

lemma card_lowSet (hk : 1 ≤ k) (hb : BallotFin k f) : (lowSet f).card = Rplus f - 1 := by
  have hR := rplus_le f
  have heq : lowSet f = (univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < Rplus f)).image f := by
    ext v
    rw [mem_lowSet hk hb, mem_image]
    constructor
    · rintro ⟨i, h1, h2, rfl⟩
      exact ⟨i, by rw [mem_filter]; exact ⟨mem_univ _, h1, h2⟩, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [mem_filter] at hi
      exact ⟨i, hi.2.1, hi.2.2, rfl⟩
  have hmono : StrictMono f := fun i j hij => hb.1.2 i j hij
  have hinj : Function.Injective f := hmono.injective
  rw [heq, card_image_of_injective _ hinj, ← card_map Fin.valEmbedding]
  have hmap : (univ.filter (fun i : Fin k => 1 ≤ i.val ∧ i.val < Rplus f)).map Fin.valEmbedding =
      Ico 1 (Rplus f) := by
    ext v
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    constructor
    · rintro ⟨i, h, rfl⟩; exact h
    · intro h; exact ⟨⟨v, by omega⟩, h, rfl⟩
  rw [hmap, Nat.card_Ico]

/-- Two ballot words with the same value set in `[1, k)` are equal. -/
lemma ballot_eq_of_lowSet_eq (hk : 1 ≤ k) {g : Fin k → ℕ} (hf : BallotFin k f)
    (hg : BallotFin k g) (h : lowSet f = lowSet g) : f = g := by
  have hRf := card_lowSet hk hf
  have hRg := card_lowSet hk hg
  have hf1 := one_le_rplus hk hf.1
  have hg1 := one_le_rplus hk hg.1
  have hfk := rplus_le f
  have hgk := rplus_le g
  have hReq : Rplus f = Rplus g := by rw [h] at hRf; omega
  set L := lowSet f with hL
  have h' : lowSet f = lowSet g := h
  let φf : Fin L.card → ℕ := fun j => f ⟨j.val + 1, by have := j.isLt; omega⟩
  let φg : Fin L.card → ℕ := fun j => g ⟨j.val + 1, by have := j.isLt; omega⟩
  have hφf : φf = L.orderEmbOfFin rfl := by
    apply orderEmbOfFin_unique
    · intro j
      show φf j ∈ lowSet f
      rw [mem_lowSet hk hf]
      exact ⟨_, by simp, by simp; have := j.isLt; omega, rfl⟩
    · intro a b hab
      exact hf.1.2 _ _ (by rw [Fin.lt_def] at hab ⊢; simp; omega)
  have hφg : φg = L.orderEmbOfFin rfl := by
    apply orderEmbOfFin_unique
    · intro j
      show φg j ∈ lowSet f
      rw [h', mem_lowSet hk hg]
      exact ⟨_, by simp, by simp; have := j.isLt; omega, rfl⟩
    · intro a b hab
      exact hg.1.2 _ _ (by rw [Fin.lt_def] at hab ⊢; simp; omega)
  have hφ : φf = φg := hφf.trans hφg.symm
  funext i
  by_cases h0 : i.val = 0
  · rw [admissible_zero hf.1 i h0, admissible_zero hg.1 i h0]
  by_cases hlow : i.val < Rplus f
  · have hj : i.val - 1 < L.card := by omega
    have := congrFun hφ ⟨i.val - 1, hj⟩
    simp only [φf, φg] at this
    have hi : (⟨i.val - 1 + 1, by omega⟩ : Fin k) = i := Fin.ext (by simp; omega)
    rwa [hi] at this
  · rw [hf.2.2 i (by omega), hg.2.2 i (by omega), hReq]

/-- **Prefix count** (n-056114058e): `#ballot words ≤ ∑_{R < k, 2^k < 3^(R+1)} C(k-1, R)`. -/
theorem card_ballot_le (hk : 1 ≤ k) :
    (ballotFinset k).card ≤
      ∑ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)), (k - 1).choose R := by
  calc (ballotFinset k).card
      ≤ (((range k).filter (fun R => 2 ^ k < 3 ^ (R + 1))).biUnion
          (fun R => powersetCard R (Icc 1 (k - 1)))).card := by
        apply card_le_card_of_injOn lowSet
        · intro f hf
          rw [mem_coe, mem_ballotFinset] at hf
          have hb := hf.2
          have h1 := one_le_rplus hk hb.1
          have hR := rplus_le f
          rw [mem_coe, mem_biUnion]
          refine ⟨Rplus f - 1, ?_, ?_⟩
          · rw [mem_filter, mem_range]
            refine ⟨by omega, ?_⟩
            rw [Nat.sub_add_cancel h1]
            exact hb.2.1
          · rw [mem_powersetCard]
            refine ⟨?_, card_lowSet hk hb⟩
            intro v hv
            unfold lowSet at hv
            rw [mem_filter] at hv
            rw [mem_Icc]
            omega
        · intro f hf g hg hfg
          rw [mem_coe, mem_ballotFinset] at hf hg
          exact ballot_eq_of_lowSet_eq hk hf.2 hg.2 hfg
    _ ≤ ∑ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)),
          (powersetCard R (Icc 1 (k - 1))).card := card_biUnion_le
    _ = ∑ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)), (k - 1).choose R := by
        apply sum_congr rfl
        intro R _
        rw [card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

end Ballot

/-! ## The `√3 / √2` weighting -/

theorem ballot_sum_le (k : ℕ) (hk : 1 ≤ k) :
    ((∑ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)), (k - 1).choose R : ℕ) : ℝ) ≤
      Real.sqrt 3 * (1 + Real.sqrt 3) ^ (k - 1) / Real.sqrt 2 ^ k := by
  push_cast
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have key : ∀ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)),
      ((k - 1).choose R : ℝ) ≤
        (k - 1).choose R * (Real.sqrt 3 ^ (R + 1) / Real.sqrt 2 ^ k) := by
    intro R hR
    rw [mem_filter] at hR
    have hle : Real.sqrt 2 ^ k ≤ Real.sqrt 3 ^ (R + 1) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, ← pow_mul,
        ← pow_mul, mul_comm k 2, mul_comm (R + 1) 2, pow_mul, pow_mul, hs2, hs3]
      exact_mod_cast hR.2.le
    have h1 : 1 ≤ Real.sqrt 3 ^ (R + 1) / Real.sqrt 2 ^ k := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hc : (0 : ℝ) ≤ (k - 1).choose R := Nat.cast_nonneg _
    nlinarith
  calc ∑ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)), ((k - 1).choose R : ℝ)
      ≤ ∑ R ∈ (range k).filter (fun R => 2 ^ k < 3 ^ (R + 1)),
          (k - 1).choose R * (Real.sqrt 3 ^ (R + 1) / Real.sqrt 2 ^ k) := sum_le_sum key
    _ ≤ ∑ R ∈ range k, (k - 1).choose R * (Real.sqrt 3 ^ (R + 1) / Real.sqrt 2 ^ k) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = Real.sqrt 3 * (1 + Real.sqrt 3) ^ (k - 1) / Real.sqrt 2 ^ k := by
        rw [add_comm 1 (Real.sqrt 3), add_pow, show k - 1 + 1 = k by omega, mul_sum, sum_div]
        apply sum_congr rfl
        intro R _
        rw [one_pow, mul_one, pow_succ]
        ring

/-- `|A_k| ≤ √6 · rho^(k-1) · 2^(k-2)`. -/
theorem Ak_card_le (k : ℕ) (hk : 2 ≤ k) :
    ((Ak k).card : ℝ) ≤ Real.sqrt 6 * rho ^ (k - 1) * 2 ^ (k - 2) := by
  have h1 := card_Ak_eq k (by omega)
  have h2 := card_ballot_le (k := k) (by omega)
  have h3 := ballot_sum_le k (by omega)
  have hc : ((Ak k).card : ℝ) ≤
      Real.sqrt 3 * (1 + Real.sqrt 3) ^ (k - 1) / Real.sqrt 2 ^ k := by
    rw [h1]
    exact (Nat.cast_le.mpr h2).trans h3
  refine hc.trans (le_of_eq ?_)
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hρ : 1 + Real.sqrt 3 = rho * (2 * Real.sqrt 2) := by
    unfold rho; field_simp
  have h2n : (2 : ℝ) ^ (n + 1) = 2 ^ n * Real.sqrt 2 ^ 2 := by rw [hs2, pow_succ]
  rw [hρ, mul_pow, mul_pow, h2n, h6, div_eq_iff (by positivity)]
  ring

/-! ## Numerics -/

theorem sqrt_six_lt : Real.sqrt 6 < 2.45 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem sqrt_three_lt : Real.sqrt 3 < 1.7320509 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

theorem lt_sqrt_two : 1.4142135 < Real.sqrt 2 :=
  (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

theorem rho_lt : rho < 0.966 := by
  have h3 := sqrt_three_lt
  have h2 := lt_sqrt_two
  unfold rho
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- `rho^20 < 1/2`, from `(2 + √3)^10 = 262087 + 151316 √3`. -/
theorem rho_pow_twenty_lt : rho ^ 20 < 1 / 2 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : rho ^ 2 = (2 + Real.sqrt 3) / 4 := rho_sq
  set t := 2 + Real.sqrt 3 with ht
  have e2 : t ^ 2 = 7 + 4 * Real.sqrt 3 := by rw [ht, add_sq, hs3]; ring
  have e4 : t ^ 4 = 97 + 56 * Real.sqrt 3 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, e2, add_sq, mul_pow, hs3]; ring
  have e8 : t ^ 8 = 18817 + 10864 * Real.sqrt 3 := by
    rw [show t ^ 8 = (t ^ 4) ^ 2 by ring, e4, add_sq, mul_pow, hs3]; ring
  have e10 : t ^ 10 = 262087 + 151316 * Real.sqrt 3 := by
    rw [show t ^ 10 = t ^ 8 * t ^ 2 by ring, e8, e2]
    ring_nf
    rw [hs3]
    ring
  have h3 := sqrt_three_lt
  rw [show rho ^ 20 = (rho ^ 2) ^ 10 by ring, hsq, div_pow, e10]
  rw [div_lt_iff₀ (by norm_num)]
  nlinarith

/-- **Density decay**: `|A_k| / 2^(k-2) ≤ 2.45 · 0.966^(k-1)`. -/
theorem Ak_density_le (k : ℕ) (hk : 2 ≤ k) :
    ((Ak k).card : ℝ) / 2 ^ (k - 2) ≤ 2.45 * 0.966 ^ (k - 1) := by
  rw [div_le_iff₀ (by positivity)]
  have h := Ak_card_le k hk
  have hp : rho ^ (k - 1) ≤ 0.966 ^ (k - 1) :=
    pow_le_pow_left₀ rho_pos.le rho_lt.le _
  have h6 := sqrt_six_lt
  have hρ0 : 0 ≤ rho ^ (k - 1) := pow_nonneg rho_pos.le _
  have h2 : (0 : ℝ) < 2 ^ (k - 2) := by positivity
  have hs6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  calc ((Ak k).card : ℝ) ≤ Real.sqrt 6 * rho ^ (k - 1) * 2 ^ (k - 2) := h
    _ ≤ 2.45 * 0.966 ^ (k - 1) * 2 ^ (k - 2) := by gcongr

/-! ## Multiplicity -/

/-- For every `K ≥ 4` there is a scale `k ≥ 4` with `2^(k-2) ≤ K < 2^(k-1)`. -/
theorem exists_scale {K : ℝ} (hK : 4 ≤ K) :
    ∃ k : ℕ, 4 ≤ k ∧ (2 : ℝ) ^ (k - 2) ≤ K ∧ K < 2 ^ (k - 1) := by
  set N := ⌊K⌋₊ with hN
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hK)
  have hN0 : N ≠ 0 := by omega
  set j := Nat.log 2 N with hj
  have hlo : 2 ^ j ≤ N := Nat.pow_log_le_self 2 hN0
  have hhi : N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have : 2 ^ (j + 1) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨j + 2, by omega, ?_, ?_⟩
  · rw [show j + 2 - 2 = j by omega]
    calc (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (N : ℝ) := by exact_mod_cast hlo
      _ ≤ K := Nat.floor_le (by linarith)
  · rw [show j + 2 - 1 = j + 1 by omega]
    have hK1 : K < (N : ℝ) + 1 := Nat.lt_floor_add_one K
    have : ((N + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at this
    linarith

/-- If `m ≤ |A_k| (⌊K / 2^(k-2)⌋ + 1)` at the scale `2^(k-2) ≤ K < 2^(k-1)`, then
`m ≤ 2√6 · K · rho^(k-1)`. -/
theorem multiplicity_le {K : ℝ} {k : ℕ} (hk : 2 ≤ k) (hk1 : (2 : ℝ) ^ (k - 2) ≤ K)
    (hk2 : K < 2 ^ (k - 1)) {m : ℝ}
    (hm : m ≤ (Ak k).card * ((⌊K / 2 ^ (k - 2)⌋₊ : ℝ) + 1)) :
    m ≤ 2 * Real.sqrt 6 * K * rho ^ (k - 1) := by
  have h2pos : (0 : ℝ) < 2 ^ (k - 2) := by positivity
  have hK0 : 0 ≤ K := h2pos.le.trans hk1
  have hfl : ⌊K / 2 ^ (k - 2)⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (div_nonneg hK0 h2pos.le)]
    constructor
    · rw [le_div_iff₀ h2pos]; push_cast; linarith
    · rw [div_lt_iff₀ h2pos]
      have : (2 : ℝ) ^ (k - 1) = 2 * 2 ^ (k - 2) := by
        rw [← pow_succ']; congr 1; omega
      push_cast; linarith
  rw [hfl] at hm
  push_cast at hm
  have hA := Ak_card_le k hk
  have hρ0 : 0 ≤ rho ^ (k - 1) := pow_nonneg rho_pos.le _
  have hs6 : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hprod : 0 ≤ Real.sqrt 6 * rho ^ (k - 1) := mul_nonneg hs6 hρ0
  have hK := mul_le_mul_of_nonneg_left hk1 hprod
  nlinarith

/-- **Multiplicity `O(K^0.95)`**: under the same hypotheses with `m ≥ 0`,
`(m / (2√6))^20 < K^19`, i.e. `m < 2√6 · K^(19/20)`. -/
theorem multiplicity_pow_lt {K : ℝ} {k : ℕ} (hk : 2 ≤ k) (hk1 : (2 : ℝ) ^ (k - 2) ≤ K)
    (hk2 : K < 2 ^ (k - 1)) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : m ≤ (Ak k).card * ((⌊K / 2 ^ (k - 2)⌋₊ : ℝ) + 1)) :
    (m / (2 * Real.sqrt 6)) ^ 20 < K ^ 19 := by
  have hle := multiplicity_le hk hk1 hk2 hm
  have h6 : 0 < Real.sqrt 6 := by positivity
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hk1
  have hq : m / (2 * Real.sqrt 6) ≤ K * rho ^ (k - 1) := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hq0 : 0 ≤ m / (2 * Real.sqrt 6) := by positivity
  have hpow : (m / (2 * Real.sqrt 6)) ^ 20 ≤ (K * rho ^ (k - 1)) ^ 20 :=
    pow_le_pow_left₀ hq0 hq 20
  have hρ20 : (rho ^ 20) ^ (k - 1) ≤ (1 / 2) ^ (k - 1) :=
    pow_le_pow_left₀ (pow_nonneg rho_pos.le _) rho_pow_twenty_lt.le _
  have hsplit : (K * rho ^ (k - 1)) ^ 20 = K ^ 20 * (rho ^ 20) ^ (k - 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) 20]
  have hhalf : K ^ 20 * (1 / 2) ^ (k - 1) < K ^ 19 := by
    rw [one_div_pow, mul_one_div, div_lt_iff₀ (by positivity),
      show K ^ 20 = K ^ 19 * K by ring]
    exact mul_lt_mul_of_pos_left hk2 (by positivity)
  calc (m / (2 * Real.sqrt 6)) ^ 20 ≤ (K * rho ^ (k - 1)) ^ 20 := hpow
    _ = K ^ 20 * (rho ^ 20) ^ (k - 1) := hsplit
    _ ≤ K ^ 20 * (1 / 2) ^ (k - 1) := mul_le_mul_of_nonneg_left hρ20 (by positivity)
    _ < K ^ 19 := hhalf

#print axioms card_ballot_le
#print axioms ballot_sum_le
#print axioms Ak_card_le
#print axioms rho_lt
#print axioms rho_pow_twenty_lt
#print axioms Ak_density_le
#print axioms exists_scale
#print axioms multiplicity_le
#print axioms multiplicity_pow_lt

end CollatzConjecture.AkBallotDensity
