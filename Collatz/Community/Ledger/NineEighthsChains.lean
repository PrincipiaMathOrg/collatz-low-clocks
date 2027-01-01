import Mathlib

/-!
# Heads and chains of the confined map `z ↦ ⌈9z/8⌉`

Exact structure of swarm note `befriend` §1–§2, as confirmed by critic-406 §1–§2.

Setting: `g z = ⌈9z/8⌉ = (9z + 7) / 8` on `ℕ`; the confined residues are `C = {0, 7} mod 8`;
`S n = {z | ∀ k ≤ n, g^[k] z ∈ C}` (confinement length at least `n`).

* `eq_div_of_g_eq` (Lemma 1, uniqueness): `g y = z → y = 8z/9` (floor), for **every** `z`
  (the hypothesis `z ≥ 3` of the informal statement is not needed). `g_injective`, `g_strictMono`.
* `confined_iff_of_g_eq` (Lemma 1, residues): if `g y = z` then
  `y % 8 ∈ {0,7} ↔ z % 9 ∈ {0,8}` (again for every `z`).
* `exists_confined_preimage_iff`: `z` has a preimage in `C` iff `z % 9 ∈ {0,8}`;
  `exists_preimage_iff`: `z` has a preimage at all iff `z % 9 ≠ 1`.
* `S_succ` (Lemma 2): `S (n+1) = S n ∩ g ⁻¹' S n`, for every `n`.
* `isHead_of_minimal` / `isHead_of_record` / `isHead_least` (Lemma 3): the least element of
  `S n ∩ [3, ∞)` — equivalently any `z ≥ 3` in `S n` with no element of `S n` in `[3, z)`
  (a record of the confinement length) — has no preimage in `S (n+1)`.
* `ratio_bounds` / `conserved_ratio` (critic-406 §2): if `g^[j] z ∈ C` for `j < k` then
  `9^k z ≤ 8^k g^[k] z` and `8^k (g^[k] z + 1) ≤ 9^k (z + 1)`; hence for `k ≤ N`
  `0 ≤ z_k / (8^(N-k) 9^k) - z_0 / 8^N < 8^(-N)` in `ℚ`.
* `box_bound`: `z < 8^N`, `k ≤ N`, confined for `j < k` ⇒ `g^[k] z < 8^(N-k) 9^k`.
* `lemmaU` (critic-406 §4, corrected form): with `T m = {g^m z : z < 8^m, z ∈ S (m-1)}` and
  `Ncount m R = #{y ∈ T m, y ≠ 0, y ∈ S (R-1)}`, if `Ncount m R ≤ C₀ 2^m ρ^R` for all
  `m, R ≥ 1` (`0 < ρ < 1`), then every `z ≥ 3` in `S n` has
  `n ≤ A log₂(z+1) + (1 + log₂ C₀)/λ`, `λ = log₂(1/ρ)`, `A = (1 + 1/λ)/3`.
  (`C₀ > 1/2` is forced by `Ncount 1 1 ≥ 1`, which handles the case `n < m`.)
-/

namespace CollatzConjecture.NineEighthsChains

/-- `g z = ⌈9z/8⌉`. -/
def g (z : ℕ) : ℕ := (9 * z + 7) / 8

/-- Confined residues `{0, 7} mod 8`. -/
def Conf (z : ℕ) : Prop := z % 8 = 0 ∨ z % 8 = 7

/-- `S n`: the first `n + 1` points `z, g z, …, g^[n] z` are confined. -/
def S (n : ℕ) : Set ℕ := {z | ∀ k ≤ n, Conf (g^[k] z)}

/-- `z` is a head of level `n`: no preimage under `g` in `S (n+1)`. -/
def IsHead (n z : ℕ) : Prop := ¬ ∃ y ∈ S (n + 1), g y = z

theorem g_eq_ceil (z : ℕ) : g z = ⌈(9 * z : ℚ) / 8⌉₊ := by
  have h1 : 9 * z ≤ 8 * g z := by unfold g; omega
  have h2 : 8 * g z < 9 * z + 8 := by unfold g; omega
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hle : ⌈(9 * z : ℚ) / 8⌉₊ ≤ g z - 1 := by omega
    rw [Nat.ceil_le, div_le_iff₀ (by norm_num)] at hle
    have hpos : 1 ≤ g z := by omega
    have : ((9 * z : ℕ) : ℚ) + 8 ≤ ((8 * g z : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hpos] at hle ⊢; linarith
    have : 9 * z + 8 ≤ 8 * g z := by exact_mod_cast this
    omega
  · rw [Nat.ceil_le, div_le_iff₀ (by norm_num)]
    have : ((9 * z : ℕ) : ℚ) ≤ ((8 * g z : ℕ) : ℚ) := by exact_mod_cast h1
    push_cast at this; linarith

theorem g_mul_eight_le (z : ℕ) : 9 * z ≤ 8 * g z := by unfold g; omega

theorem g_lt_succ (z : ℕ) : 8 * g z < 9 * z + 8 := by unfold g; omega

theorem g_strictMono : StrictMono g := by
  intro a b h; unfold g; omega

theorem g_injective : Function.Injective g := g_strictMono.injective

theorem lt_g {y : ℕ} (hy : 1 ≤ y) : y < g y := by unfold g; omega

/-- **Lemma 1 (uniqueness).** Every preimage of `z` is `⌊8z/9⌋`. -/
theorem eq_div_of_g_eq {y z : ℕ} (h : g y = z) : y = 8 * z / 9 := by
  subst h; unfold g; omega

/-- **Lemma 1 (residues).** If `g y = z`, then `y ≡ 0, 7 (mod 8)` iff `z ≡ 0, 8 (mod 9)`. -/
theorem confined_iff_of_g_eq {y z : ℕ} (h : g y = z) :
    Conf y ↔ (z % 9 = 0 ∨ z % 9 = 8) := by
  subst h; unfold Conf g; omega

/-- `z` has a confined preimage iff `z ≡ 0, 8 (mod 9)`. -/
theorem exists_confined_preimage_iff (z : ℕ) :
    (∃ y, Conf y ∧ g y = z) ↔ (z % 9 = 0 ∨ z % 9 = 8) := by
  constructor
  · rintro ⟨y, hy, rfl⟩; exact (confined_iff_of_g_eq rfl).1 hy
  · intro hz
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 9 ∧ z = 9 * q + r := ⟨z / 9, z % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod z 9).symm⟩
    have hr' : r = 0 ∨ r = 8 := by omega
    rcases hr' with rfl | rfl
    · exact ⟨8 * q, by simp only [Conf]; omega, by simp only [g]; omega⟩
    · exact ⟨8 * q + 7, by simp only [Conf]; omega, by simp only [g]; omega⟩

/-- `z` has a preimage iff `z ≢ 1 (mod 9)`; the preimage is then `⌊8z/9⌋`. -/
theorem exists_preimage_iff (z : ℕ) : (∃ y, g y = z) ↔ z % 9 ≠ 1 := by
  constructor
  · rintro ⟨y, rfl⟩; unfold g; omega
  · intro hz
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 9 ∧ z = 9 * q + r := ⟨z / 9, z % 9, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod z 9).symm⟩
    have hr1 : 2 ≤ r ∨ r = 0 := by omega
    rcases hr1 with h | rfl
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      exact ⟨8 * q + s + 1, by simp only [g]; omega⟩
    · exact ⟨8 * q, by simp only [g]; omega⟩

/-- Head criterion (critic-406 §1): for `z ≥ 3`, "no confined predecessor" is exactly
`z ≢ 0, 8 (mod 9)`. -/
theorem no_confined_preimage_iff (z : ℕ) :
    (¬ ∃ y, Conf y ∧ g y = z) ↔ (z % 9 ≠ 0 ∧ z % 9 ≠ 8) := by
  rw [exists_confined_preimage_iff]; omega

theorem S_antitone {m n : ℕ} (h : m ≤ n) : S n ⊆ S m :=
  fun _ hz k hk => hz k (hk.trans h)

theorem S_succ_subset (n : ℕ) : S (n + 1) ⊆ S n := S_antitone (Nat.le_succ n)

theorem conf_of_mem_S {n z : ℕ} (h : z ∈ S n) : Conf z := h 0 (Nat.zero_le _)

/-- **Lemma 2.** `S (n+1) = S n ∩ g⁻¹ (S n)`. -/
theorem S_succ (n : ℕ) : S (n + 1) = S n ∩ g ⁻¹' S n := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, S, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨fun k hk => h k (by omega), fun k hk => ?_⟩
    have := h (k + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this
  · rintro ⟨h0, h1⟩ k hk
    rcases k with _ | k
    · exact h0 0 (Nat.zero_le _)
    · rw [Function.iterate_succ_apply]; exact h1 k (by omega)

/-- A preimage in `S (n+1)` of some `z ≥ 3` is itself `≥ 7`, lies in `S n`, and is `< z`. -/
theorem preimage_facts {n y z : ℕ} (hy : y ∈ S (n + 1)) (hz : 3 ≤ z) (h : g y = z) :
    7 ≤ y ∧ y ∈ S n ∧ y < z := by
  have hc := conf_of_mem_S hy
  have h7 : 7 ≤ y := by
    unfold Conf at hc; subst h; unfold g at hz; omega
  exact ⟨h7, S_succ_subset n hy, h ▸ lt_g (by omega)⟩

/-- **Lemma 3 (record form).** If `z ≥ 3`, `z ∈ S n` and no `w ∈ [3, z)` lies in `S n`
(i.e. `z` is a record of the confinement length), then `z` is a head. -/
theorem isHead_of_record {n z : ℕ} (hz : 3 ≤ z)
    (hrec : ∀ w, 3 ≤ w → w < z → w ∉ S n) : IsHead n z := by
  rintro ⟨y, hy, h⟩
  obtain ⟨h7, hyS, hlt⟩ := preimage_facts hy hz h
  exact hrec y (by omega) hlt hyS

/-- **Lemma 3 (minimum form).** The least element of `S n ∩ [3, ∞)` is a head. -/
theorem isHead_of_minimal {n z : ℕ} (hz : 3 ≤ z)
    (hmin : ∀ w ∈ S n, 3 ≤ w → z ≤ w) : IsHead n z :=
  isHead_of_record hz fun w hw hlt hwS => absurd (hmin w hwS hw) (by omega)

/-- **Lemma 3 (`sInf` form).** `f n = min (S n ∩ [3, ∞))`, if nonempty, is a head. -/
theorem isHead_least {n : ℕ} (hne : (S n ∩ Set.Ici 3).Nonempty) :
    IsHead n (sInf (S n ∩ Set.Ici 3)) := by
  have hmem := Nat.sInf_mem hne
  exact isHead_of_minimal hmem.2 fun w hw h3 => Nat.sInf_le ⟨hw, h3⟩

theorem least_mem {n : ℕ} (hne : (S n ∩ Set.Ici 3).Nonempty) :
    sInf (S n ∩ Set.Ici 3) ∈ S n ∧ 3 ≤ sInf (S n ∩ Set.Ici 3) :=
  Nat.sInf_mem hne

/-- One confined step: `8 g z = 9 z + e` with `e ∈ {0,1}`. -/
theorem conf_step {z : ℕ} (hz : Conf z) : 9 * z ≤ 8 * g z ∧ 8 * g z ≤ 9 * z + 1 := by
  unfold Conf at hz; unfold g; omega

/-- **Conserved ratio, integer form.** If `g^[j] z` is confined for `j < k`, then
`9^k z ≤ 8^k g^[k] z` and `8^k (g^[k] z + 1) ≤ 9^k (z + 1)`. -/
theorem ratio_bounds (z : ℕ) : ∀ k, (∀ j < k, Conf (g^[j] z)) →
    9 ^ k * z ≤ 8 ^ k * g^[k] z ∧ 8 ^ k * (g^[k] z + 1) ≤ 9 ^ k * (z + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hc
    obtain ⟨h1, h2⟩ := ih fun j hj => hc j (by omega)
    obtain ⟨s1, s2⟩ := conf_step (hc k (by omega))
    rw [Function.iterate_succ_apply']
    set a := g^[k] z
    set b := g a
    constructor
    · calc 9 ^ (k + 1) * z = 9 * (9 ^ k * z) := by ring
        _ ≤ 9 * (8 ^ k * a) := by gcongr
        _ = 8 ^ k * (9 * a) := by ring
        _ ≤ 8 ^ k * (8 * b) := by gcongr
        _ = 8 ^ (k + 1) * b := by ring
    · calc 8 ^ (k + 1) * (b + 1) = 8 ^ k * (8 * b + 8) := by ring
        _ ≤ 8 ^ k * (9 * a + 9) := Nat.mul_le_mul_left _ (by omega)
        _ = 9 * (8 ^ k * (a + 1)) := by ring
        _ ≤ 9 * (9 ^ k * (z + 1)) := by gcongr
        _ = 9 ^ (k + 1) * (z + 1) := by ring

/-- **Conserved ratio (critic-406 §2, exact form).** With `z_k = g^[k] z`, confined for
`j < k ≤ N`: `0 ≤ z_k / (8^(N-k) 9^k) - z_0 / 8^N < 8^(-N)`. -/
theorem conserved_ratio (z N k : ℕ) (hk : k ≤ N) (hc : ∀ j < k, Conf (g^[j] z)) :
    0 ≤ ((g^[k] z : ℕ) : ℚ) / (8 ^ (N - k) * 9 ^ k) - (z : ℚ) / 8 ^ N ∧
    ((g^[k] z : ℕ) : ℚ) / (8 ^ (N - k) * 9 ^ k) - (z : ℚ) / 8 ^ N < 1 / 8 ^ N := by
  obtain ⟨h1, h2⟩ := ratio_bounds z k hc
  have q1 : (9 : ℚ) ^ k * z ≤ 8 ^ k * (g^[k] z : ℕ) := by exact_mod_cast h1
  have q2 : (8 : ℚ) ^ k * ((g^[k] z : ℕ) + 1) ≤ 9 ^ k * (z + 1) := by exact_mod_cast h2
  have hN : (8 : ℚ) ^ N = 8 ^ (N - k) * 8 ^ k := by
    rw [← pow_add]; congr 1; omega
  have p8 : (0 : ℚ) < 8 ^ (N - k) := by positivity
  have p8k : (0 : ℚ) < 8 ^ k := by positivity
  have p9 : (0 : ℚ) < 9 ^ k := by positivity
  set x : ℚ := ((g^[k] z : ℕ) : ℚ)
  have key : x / (8 ^ (N - k) * 9 ^ k) - (z : ℚ) / 8 ^ N
      = (8 ^ k * x - 9 ^ k * z) / (8 ^ N * 9 ^ k) := by
    rw [hN]; field_simp
  rw [key]
  constructor
  · apply div_nonneg <;> [linarith; positivity]
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hd : 8 ^ k * x - 9 ^ k * z < 9 ^ k := by linarith
    have p8N : (0 : ℚ) < 8 ^ N := by positivity
    calc (8 ^ k * x - 9 ^ k * z) * 8 ^ N < 9 ^ k * 8 ^ N := by gcongr
      _ = 1 * (8 ^ N * 9 ^ k) := by ring

/-- **Box bound.** `z < 8^N`, `k ≤ N`, confined for `j < k` ⇒ `g^[k] z < 8^(N-k) 9^k`. -/
theorem box_bound (z N k : ℕ) (hz : z < 8 ^ N) (hk : k ≤ N)
    (hc : ∀ j < k, Conf (g^[j] z)) : g^[k] z < 8 ^ (N - k) * 9 ^ k := by
  obtain ⟨-, h2⟩ := ratio_bounds z k hc
  have hN : 8 ^ N = 8 ^ (N - k) * 8 ^ k := by rw [← pow_add]; congr 1; omega
  have h3 : 8 ^ k * (g^[k] z + 1) ≤ 8 ^ k * (8 ^ (N - k) * 9 ^ k) := by
    calc 8 ^ k * (g^[k] z + 1) ≤ 9 ^ k * (z + 1) := h2
      _ ≤ 9 ^ k * 8 ^ N := by gcongr; omega
      _ = 8 ^ k * (8 ^ (N - k) * 9 ^ k) := by rw [hN]; ring
  have := Nat.le_of_mul_le_mul_left h3 (by positivity)
  omega

/-! ### Lemma U (critic-406 §4, corrected form with an additive constant) -/

theorem iterate_mem_S {n z : ℕ} (h : z ∈ S n) {k : ℕ} (hk : k ≤ n) : g^[k] z ∈ S (n - k) := by
  intro j hj
  rw [← Function.iterate_add_apply]
  exact h (j + k) (by omega)

theorem le_iterate (z : ℕ) : ∀ k, z ≤ g^[k] z
  | 0 => le_rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate z k).trans (by unfold g; omega)

open Classical in
/-- `T m = {g^m z : z < 8^m, L(z) ≥ m - 1}`. -/
noncomputable def T (m : ℕ) : Finset ℕ :=
  ((Finset.range (8 ^ m)).filter (fun z => z ∈ S (m - 1))).image (g^[m])

open Classical in
/-- `N m R = #{y ∈ T m, y ≠ 0, L(y) ≥ R - 1}`. -/
noncomputable def Ncount (m R : ℕ) : ℕ :=
  ((T m).filter (fun y => y ≠ 0 ∧ y ∈ S (R - 1))).card

theorem Ncount_pos {z n m : ℕ} (hz : 3 ≤ z) (hS : z ∈ S n) (hm : m ≤ n) (hzm : z < 8 ^ m) :
    1 ≤ Ncount m (n - m + 1) := by
  classical
  unfold Ncount
  apply Finset.card_pos.mpr
  refine ⟨g^[m] z, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩⟩
  · unfold T
    exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr hzm, S_antitone (by omega) hS⟩, rfl⟩
  · have := le_iterate z m; omega
  · simpa using iterate_mem_S hS hm

theorem Ncount_one_one : 1 ≤ Ncount 1 1 := by
  have h7 : (7 : ℕ) ∈ S 0 := by
    intro k hk; obtain rfl : k = 0 := by omega
    simp [Conf]
  have := Ncount_pos (z := 7) (n := 1) (m := 1) (by norm_num) ?_ le_rfl (by norm_num)
  · simpa using this
  · intro k hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp [Conf]
    · simp [g, Conf]

/-- **Lemma U (corrected).** If `N(m, R) ≤ C₀ 2^m ρ^R` for all `m, R ≥ 1` with `0 < ρ < 1`, put
`λ = log₂ (1/ρ)` and `A = (1 + 1/λ)/3`. Then every `z ≥ 3` with confinement length `≥ n`
satisfies `n ≤ A log₂ (z+1) + (1 + log₂ C₀)/λ`. (This also excludes infinite length.) -/
theorem lemmaU {C₀ ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hN : ∀ m R, 1 ≤ m → 1 ≤ R → (Ncount m R : ℝ) ≤ C₀ * 2 ^ m * ρ ^ R)
    {z n : ℕ} (hz : 3 ≤ z) (hS : z ∈ S n) :
    (n : ℝ) ≤ (1 + 1 / Real.logb 2 (1 / ρ)) / 3 * Real.logb 2 (z + 1)
      + (1 + Real.logb 2 C₀) / Real.logb 2 (1 / ρ) := by
  set lam := Real.logb 2 (1 / ρ) with hlam
  have hlam0 : 0 < lam := Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hρ0]; linarith)
  have hlogρ : Real.logb 2 ρ = -lam := by
    rw [hlam, one_div, Real.logb_inv]; ring
  -- C₀ ≥ 1/2 from N(1,1) ≥ 1
  have h11 := hN 1 1 le_rfl le_rfl
  have h11' : (1 : ℝ) ≤ C₀ * 2 * ρ := by
    have : (1 : ℝ) ≤ Ncount 1 1 := by exact_mod_cast Ncount_one_one
    simpa using this.trans h11
  have hC₀ : 1 / 2 < C₀ := by nlinarith
  have hC0pos : 0 < C₀ := by linarith
  have hlogC : -1 < Real.logb 2 C₀ := by
    have : Real.logb 2 (1 / 2) < Real.logb 2 C₀ :=
      Real.logb_lt_logb (by norm_num) (by norm_num) hC₀
    rwa [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)] at this
  -- m = ⌈log₈ (z+1)⌉
  set m := Nat.clog 8 (z + 1) with hm
  have hzm : z + 1 ≤ 8 ^ m := Nat.le_pow_clog (by norm_num) _
  have hm1 : 1 ≤ m := by
    rw [hm]; exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hlow : 8 ^ (m - 1) < z + 1 := by
    have := Nat.pow_pred_clog_lt_self 8 (x := z + 1) (by omega)
    simpa [hm, Nat.pred_eq_sub_one] using this
  set ℓ := Real.logb 2 ((z : ℝ) + 1) with hℓ
  have hmℓ : 3 * ((m : ℝ) - 1) < ℓ := by
    have hcast : ((8 ^ (m - 1) : ℕ) : ℝ) < (z : ℝ) + 1 := by exact_mod_cast hlow
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hcast
    have e : Real.logb 2 ((8 ^ (m - 1) : ℕ) : ℝ) = 3 * ((m : ℝ) - 1) := by
      rw [show ((8 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * (m - 1)) by push_cast; rw [pow_mul]; norm_num]
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      push_cast [Nat.cast_sub hm1]; ring
    linarith
  have hA : 0 < 1 / lam := by positivity
  by_cases hnm : n < m
  · -- trivial case
    have hn : (n : ℝ) ≤ m - 1 := by
      have : n + 1 ≤ m := hnm
      have : ((n + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at this; linarith
    have hℓ0 : 0 ≤ ℓ := by
      apply Real.logb_nonneg (by norm_num); have : (0 : ℝ) ≤ z := by positivity
      linarith
    have : 0 ≤ (1 + Real.logb 2 C₀) / lam := by
      apply div_nonneg <;> linarith
    have : 0 ≤ 1 / lam * ℓ := by positivity
    nlinarith
  · push Not at hnm
    have hcount := hN m (n - m + 1) hm1 (by omega)
    have hpos : (1 : ℝ) ≤ Ncount m (n - m + 1) := by
      exact_mod_cast Ncount_pos hz hS hnm (by omega)
    have h1 : (1 : ℝ) ≤ C₀ * 2 ^ m * ρ ^ (n - m + 1) := hpos.trans hcount
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h1
    rw [Real.logb_one, Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), hlogρ] at hlog
    have hR : (((n - m + 1 : ℕ)) : ℝ) = n - m + 1 := by
      push_cast [Nat.cast_sub hnm]; ring
    rw [hR] at hlog
    -- (n - m + 1) λ ≤ log C₀ + m
    have key : ((n : ℝ) - m + 1) * lam ≤ Real.logb 2 C₀ + m := by nlinarith
    have key2 : (n : ℝ) ≤ m - 1 + (Real.logb 2 C₀ + m) / lam := by
      have : (n : ℝ) - m + 1 ≤ (Real.logb 2 C₀ + m) / lam := by
        rw [le_div_iff₀ hlam0]; exact key
      linarith
    have hmle : (m : ℝ) ≤ ℓ / 3 + 1 := by linarith
    have : (m : ℝ) / lam ≤ (ℓ / 3 + 1) / lam := div_le_div_of_nonneg_right hmle hlam0.le
    calc (n : ℝ) ≤ m - 1 + (Real.logb 2 C₀ + m) / lam := key2
      _ = (m - 1) + m / lam + Real.logb 2 C₀ / lam := by ring
      _ ≤ (ℓ / 3) + (ℓ / 3 + 1) / lam + Real.logb 2 C₀ / lam := by linarith
      _ = (1 + 1 / lam) / 3 * ℓ + (1 + Real.logb 2 C₀) / lam := by field_simp; ring

end CollatzConjecture.NineEighthsChains
