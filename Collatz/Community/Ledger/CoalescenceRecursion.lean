import Collatz.Community.Ledger.BlockTwoCollisions

/-!
# The fibre recursion and the geometric-model collision sums (sf2 §1, critic-359)

Words are `List Bool` (`true` = odd letter), `c_w` is the landed `cw`, `Coll3` is the landed
`BlockTwoCollisions.Coll3`.  `X_w = 2^{−|w|}c_w mod 3^k` is expressed without inverses
(`c_w ≡ 2^ℓ·y`) or in `ZMod (3^k)` (`Xm`).

* **Prop 1** (`N_succ_succ`, `N_succ_zero`, `N_zero_zero`, `N_zero_succ`):
  `N_{ℓ+1,k+1}(y) = N_{ℓ,k+1}(2y) + [y ≡ 2 mod 3]·N_{ℓ,k}((2y−1)/3)`;
  `coll3_V_eq_sum_sq`: `Coll3_{ℓ,k} = Σ_{0≤y<3^k} N_{ℓ,k}(y)²` (generic: `coll3_eq_sum_sq`).
* **Geometric model, truncated** at gaps `≤ A` (finite; all terms `≥ 0`, increasing in `A` by
  `Lam_mono` to sf2's `Λ_s(ρ)`): `Lam A ρ s = Σ_{w,w'} ρ^{|w|+|w'|}[X_w ≡ X_{w'} mod 3^s]` over
  tight words with `s` odd letters (`Lam_eq_sum_sq`: `= Σ_y g_s(y)²`), `Mass A ρ = Σ_{a≤A} ρ^a`,
  `Lnorm = 3^sΛ_s/M^{2s}`.
* **Theorem 1(i)** `Lam_submul`, `Lnorm_submul`; **(ii)** `Lam_mono_step` (`M²Λ_s ≤ 3Λ_{s+1}`),
  `Lnorm_mono`; **(iii)** `coll3_le_Lam` (`ρ^{2ℓ}·Coll3_{ℓ,k} ≤ Λ^{(ℓ)}_k(ρ)`), `coll3_le_Lnorm`.
* Tools: `twist_le` (Cauchy–Schwarz over an affine twist in `ZMod M`), `collw_low`,
  `collw_high`, `collw_twist`, `collw_lift`, `Mass_le` (`M_A ≤ ρ/(1−ρ)`).
-/

namespace CollatzConjecture.Ledger.CoalescenceRecursion

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (cw cw_append)
open CollatzConjecture.Ledger.BlockTwoCollisions (Xc Coll Coll3 Xc_eq_double cw_concat
  isCoprime_three_two)

/-! ## Part 1. The type classes `V_{ℓ,k}` and the fibre recursion (Prop 1) -/

/-- `V_{ℓ,k}`: words of length `ℓ` with `k` odd letters, built by the last letter. -/
def V : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | 0, _ + 1 => ∅
  | ℓ + 1, 0 => (V ℓ 0).image (· ++ [false])
  | ℓ + 1, k + 1 => (V ℓ (k + 1)).image (· ++ [false]) ∪ (V ℓ k).image (· ++ [true])

theorem mem_V {ℓ k : ℕ} {w : List Bool} : w ∈ V ℓ k ↔ w.length = ℓ ∧ w.count true = k := by
  induction ℓ generalizing k w with
  | zero =>
    cases k with
    | zero =>
      simp only [V, mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
    | succ k =>
      simp only [V, Finset.notMem_empty, false_iff, not_and]
      intro h; rw [List.length_eq_zero_iff.mp h]; simp
  | succ ℓ ih =>
    constructor
    · intro hw
      cases k with
      | zero =>
        simp only [V, mem_image] at hw
        obtain ⟨u, hu, rfl⟩ := hw
        rw [ih] at hu; simp [hu.1, hu.2]
      | succ k =>
        simp only [V, mem_union, mem_image] at hw
        rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [ih] at hu; simp [hu.1, hu.2]
        · rw [ih] at hu; simp [hu.1, hu.2]
    · rintro ⟨hl, hc⟩
      rcases List.eq_nil_or_concat w with h | ⟨u, b, rfl⟩
      · subst h; simp at hl
      simp at hl
      cases b
      · have hu : u.count true = k := by simpa using hc
        cases k with
        | zero => simp only [V, mem_image]; exact ⟨u, ih.mpr ⟨hl, hu⟩, by simp⟩
        | succ k =>
          simp only [V, mem_union, mem_image]; exact Or.inl ⟨u, ih.mpr ⟨hl, hu⟩, by simp⟩
      · cases k with
        | zero => simp at hc
        | succ k =>
          have hu : u.count true = k := by simpa using hc
          simp only [V, mem_union, mem_image]; exact Or.inr ⟨u, ih.mpr ⟨hl, hu⟩, by simp⟩

/-- Fibre count of a set `P` of words of length `ℓ`: `#{w ∈ P : c_w ≡ 2^ℓ·y (mod 3^k)}`,
i.e. `#{w ∈ P : X_w ≡ y}` with `X_w = 2^{−ℓ}c_w mod 3^k`. -/
def Nfib (P : Finset (List Bool)) (ℓ k : ℕ) (y : ℤ) : ℕ :=
  (P.filter (fun w => cw w ≡ 2 ^ ℓ * y [ZMOD 3 ^ k])).card

/-- sf2's `N_{ℓ,k}(y) = #{w ∈ V_{ℓ,k} : X_w ≡ y (mod 3^k)}`. -/
def N (ℓ k : ℕ) (y : ℤ) : ℕ := Nfib (V ℓ k) ℓ k y

lemma cw_snoc_false (u : List Bool) : cw (u ++ [false]) = cw u := by
  rw [cw_append]; simp [cw]

lemma cw_snoc_true (u : List Bool) : cw (u ++ [true]) = 3 * cw u + 2 ^ u.length := by
  rw [cw_append]; simp [cw]

lemma snoc_injective (b : Bool) : Function.Injective (fun u : List Bool => u ++ [b]) :=
  fun _ _ h => List.append_cancel_right h

/-- The odd step of the recursion, as a congruence. -/
lemma odd_step (c y : ℤ) (ℓ k : ℕ) :
    (3 * c + 2 ^ ℓ ≡ 2 ^ (ℓ + 1) * y [ZMOD 3 ^ (k + 1)]) ↔
      (y % 3 = 2 ∧ c ≡ 2 ^ ℓ * ((2 * y - 1) / 3) [ZMOD 3 ^ k]) := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have e1 : 2 ^ (ℓ + 1) * y - (3 * c + 2 ^ ℓ) = 2 ^ ℓ * (2 * y - 1) - 3 * c := by ring
  rw [e1]
  constructor
  · intro h
    have h3 : (3 : ℤ) ∣ 2 ^ ℓ * (2 * y - 1) := by
      have : (3 : ℤ) ∣ 2 ^ ℓ * (2 * y - 1) - 3 * c :=
        (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans h
      simpa using dvd_add this (dvd_mul_right 3 c)
    have h3' : (3 : ℤ) ∣ 2 * y - 1 := by
      have := (isCoprime_three_two 1 ℓ).dvd_of_dvd_mul_left (by simpa using h3)
      simpa using this
    have hy : y % 3 = 2 := by omega
    refine ⟨hy, ?_⟩
    obtain ⟨z, hz⟩ := h3'
    have hz' : (2 * y - 1) / 3 = z := by rw [hz]; simp
    rw [hz']
    rw [hz, pow_succ'] at h
    have : (3 : ℤ) * 3 ^ k ∣ 3 * (2 ^ ℓ * z - c) := by convert h using 1; ring
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp this
  · rintro ⟨hy, h⟩
    have h3' : (3 : ℤ) ∣ 2 * y - 1 := by omega
    obtain ⟨z, hz⟩ := h3'
    have hz' : (2 * y - 1) / 3 = z := by rw [hz]; simp
    rw [hz'] at h
    rw [hz, pow_succ']
    have : (3 : ℤ) * 3 ^ k ∣ 3 * (2 ^ ℓ * z - c) := mul_dvd_mul_left 3 h
    convert this using 1; ring

/-- **Prop 1 (tree recursion), base cases.** -/
theorem N_zero_zero (y : ℤ) : N 0 0 y = 1 := by
  simp [N, Nfib, V, Int.modEq_one]

theorem N_zero_succ (k : ℕ) (y : ℤ) : N 0 (k + 1) y = 0 := by
  simp [N, Nfib, V]

/-- **Prop 1, no odd letters.** -/
theorem N_succ_zero (ℓ : ℕ) (y : ℤ) : N (ℓ + 1) 0 y = N ℓ 0 (2 * y) := by
  unfold N Nfib
  simp only [V]
  rw [filter_image, card_image_of_injective _ (snoc_injective false)]
  congr 1
  refine filter_congr (fun w _ => ?_)
  simp only [cw_snoc_false, pow_zero, Int.modEq_one]

/-- **Prop 1 (sf2 §1, tree recursion).**
`N_{ℓ+1,k+1}(y) = N_{ℓ,k+1}(2y) + [y ≡ 2 mod 3]·N_{ℓ,k}((2y−1)/3)`. -/
theorem N_succ_succ (ℓ k : ℕ) (y : ℤ) :
    N (ℓ + 1) (k + 1) y =
      N ℓ (k + 1) (2 * y) + if y % 3 = 2 then N ℓ k ((2 * y - 1) / 3) else 0 := by
  unfold N Nfib
  simp only [V]
  rw [filter_union, card_union_of_disjoint]
  · rw [filter_image, filter_image, card_image_of_injective _ (snoc_injective false),
      card_image_of_injective _ (snoc_injective true)]
    congr 1
    · congr 1
      refine filter_congr (fun w _ => ?_)
      simp only [cw_snoc_false]
      rw [pow_succ]; ring_nf
    · have hc : ∀ w ∈ V ℓ k, (cw (w ++ [true]) ≡ 2 ^ (ℓ + 1) * y [ZMOD 3 ^ (k + 1)]) ↔
          (y % 3 = 2 ∧ cw w ≡ 2 ^ ℓ * ((2 * y - 1) / 3) [ZMOD 3 ^ k]) := by
        intro w hw
        rw [cw_snoc_true, (mem_V.mp hw).1]
        exact odd_step _ _ _ _
      rw [filter_congr hc]
      split_ifs with hy
      · simp [hy]
      · simp [hy]
  · rw [disjoint_left]
    intro w h1 h2
    simp only [mem_filter, mem_image] at h1 h2
    obtain ⟨⟨u, _, rfl⟩, _⟩ := h1
    obtain ⟨⟨v, _, hv⟩, _⟩ := h2
    have := List.append_inj' hv rfl
    simp at this

/-! ### `Coll3` is the second moment of the fibre counts -/

/-- For every `c` there is exactly one `y ∈ [0,3^k)` with `c ≡ 2^ℓ·y (mod 3^k)`. -/
lemma exists_unique_y (c : ℤ) (ℓ k : ℕ) :
    ∃ y₀ ∈ range (3 ^ k), ∀ y ∈ range (3 ^ k),
      (c ≡ 2 ^ ℓ * (y : ℤ) [ZMOD 3 ^ k] ↔ y = y₀) := by
  obtain ⟨u, v, huv⟩ := (isCoprime_three_two k ℓ).symm
  have hpos : (0 : ℤ) < 3 ^ k := by positivity
  set t := (u * c) % 3 ^ k with ht
  have t0 : 0 ≤ t := Int.emod_nonneg _ hpos.ne'
  have t1 : t < 3 ^ k := Int.emod_lt_of_pos _ hpos
  have key : ∀ y : ℤ, c ≡ 2 ^ ℓ * y [ZMOD 3 ^ k] ↔ (3 : ℤ) ^ k ∣ y - t := by
    intro y
    rw [Int.modEq_iff_dvd]
    have hct : (3 : ℤ) ^ k ∣ u * c - t := by
      rw [ht]; exact ⟨u * c / 3 ^ k, by rw [Int.emod_def]; ring⟩
    constructor
    · intro h
      have h1 : (3 : ℤ) ^ k ∣ 2 ^ ℓ * (y - t) := by
        have : 2 ^ ℓ * (y - t) = (2 ^ ℓ * y - c) + (c - 2 ^ ℓ * t) := by ring
        rw [this]
        refine dvd_add h ?_
        have : c - 2 ^ ℓ * t = v * 3 ^ k * c + 2 ^ ℓ * (u * c - t) := by
          linear_combination (-c) * huv
        rw [this]
        exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right hct _)
      exact (isCoprime_three_two k ℓ).dvd_of_dvd_mul_left h1
    · intro h
      have : 2 ^ ℓ * y - c = 2 ^ ℓ * (y - t) - (v * 3 ^ k * c + 2 ^ ℓ * (u * c - t)) := by
        linear_combination c * huv
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right h _)
        (dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (dvd_mul_of_dvd_right hct _))
  refine ⟨t.toNat, ?_, ?_⟩
  · rw [mem_range, ← Int.ofNat_lt, Int.toNat_of_nonneg t0]; push_cast; exact t1
  · intro y hy
    rw [mem_range] at hy
    rw [key]
    constructor
    · intro h
      have hy' : (y : ℤ) < 3 ^ k := by exact_mod_cast hy
      have hy0 : (0 : ℤ) ≤ y := by positivity
      have := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; constructor <;> linarith)
      have : (y : ℤ) = t := by linarith
      rw [← Int.toNat_of_nonneg t0] at this
      exact_mod_cast this
    · intro h; subst h; rw [Int.toNat_of_nonneg t0]; simp

/-- **`Coll3` is the second moment of the fibre counts**: for any set `P` of words of one length
`ℓ`, `Coll3_k(P) = Σ_{y mod 3^k} N_P(y)²`. -/
theorem coll3_eq_sum_sq (P : Finset (List Bool)) (ℓ k : ℕ) (hP : ∀ w ∈ P, w.length = ℓ) :
    Coll3 k P = ∑ y ∈ range (3 ^ k), Nfib P ℓ k y ^ 2 := by
  have _ := hP
  unfold Coll3 Coll
  rw [Xc_eq_double]
  unfold Nfib
  have hsq : ∀ y : ℕ, (#{w ∈ P | cw w ≡ 2 ^ ℓ * (y : ℤ) [ZMOD 3 ^ k]}) ^ 2 =
      ∑ a ∈ P, ∑ b ∈ P, ((if cw a ≡ 2 ^ ℓ * (y : ℤ) [ZMOD 3 ^ k] then (1 : ℕ) else 0) *
        (if cw b ≡ 2 ^ ℓ * (y : ℤ) [ZMOD 3 ^ k] then 1 else 0)) := by
    intro y; rw [sq, card_filter, sum_mul_sum]
  simp_rw [hsq]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  obtain ⟨y₀, hy₀, hu⟩ := exists_unique_y (cw a) ℓ k
  rw [sum_eq_single_of_mem y₀ hy₀]
  · have ha : cw a ≡ 2 ^ ℓ * (y₀ : ℤ) [ZMOD 3 ^ k] := (hu y₀ hy₀).mpr rfl
    by_cases hab : cw b ≡ cw a [ZMOD 3 ^ k]
    · simp [ha, hab.trans ha, hab.symm]
    · have : ¬ cw b ≡ 2 ^ ℓ * (y₀ : ℤ) [ZMOD 3 ^ k] := fun h => hab (h.trans ha.symm)
      have hab' : ¬ cw a ≡ cw b [ZMOD 3 ^ k] := fun h => hab h.symm
      simp [hab', this]
  · intro y hy hne
    have : ¬ cw a ≡ 2 ^ ℓ * (y : ℤ) [ZMOD 3 ^ k] := fun h => hne ((hu y hy).mp h)
    simp [this]

/-- **`Coll3_{ℓ,k} = Σ_y N_{ℓ,k}(y)²`.** -/
theorem coll3_V_eq_sum_sq (ℓ k : ℕ) :
    Coll3 k (V ℓ k) = ∑ y ∈ range (3 ^ k), N ℓ k y ^ 2 :=
  coll3_eq_sum_sq _ ℓ k (fun _ hw => (mem_V.mp hw).1)

/-- `N_{ℓ,k}(y)` depends only on `y mod 3^k`. -/
theorem N_congr {ℓ k : ℕ} {y y' : ℤ} (h : y ≡ y' [ZMOD 3 ^ k]) : N ℓ k y = N ℓ k y' := by
  unfold N Nfib
  congr 1
  refine filter_congr (fun w _ => ?_)
  have : 2 ^ ℓ * y ≡ 2 ^ ℓ * y' [ZMOD 3 ^ k] := h.mul_left _
  exact ⟨fun h1 => h1.trans this, fun h1 => h1.trans this.symm⟩

/-! ## Part 2. The geometric model, truncated at gap length `A`

A tight word with `s` odd letters is coded by its gap list `g = [a_{s−1}−1, …, a_0−1]`
(read from the front): `gw g = 1 0^{g_0} 1 0^{g_1} ⋯`.  `GS A s` is the set of gap lists of
length `s` with entries `< A` (gaps `1 … A`).  The weight of a word is `ρ^{|w|}`. -/

/-- The block `1 0^a` (one odd letter followed by `a` even letters; gap `a + 1`). -/
def blk (a : ℕ) : List Bool := true :: List.replicate a false

/-- The tight word with gap list `g`. -/
def gw : List ℕ → List Bool
  | [] => []
  | a :: g => blk a ++ gw g

lemma gw_append (g g' : List ℕ) : gw (g ++ g') = gw g ++ gw g' := by
  induction g with
  | nil => rfl
  | cons a g ih => simp [gw, ih]

lemma count_gw (g : List ℕ) : (gw g).count true = g.length := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    simp only [gw, blk, List.cons_append, List.count_cons, List.count_append, ih,
      List.length_cons]
    simp [List.count_replicate]

lemma length_gw_cons (a : ℕ) (g : List ℕ) : (gw (a :: g)).length = a + 1 + (gw g).length := by
  simp [gw, blk]; omega

lemma lt_length_gw {g : List ℕ} {a : ℕ} (h : a ∈ g) : a < (gw g).length := by
  induction g with
  | nil => simp at h
  | cons b g ih =>
    rw [length_gw_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- Gap lists of length `s` with entries `< A`. -/
def GS (A : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | s + 1 => ((range A) ×ˢ GS A s).image (fun p => p.1 :: p.2)

theorem mem_GS {A s : ℕ} {g : List ℕ} : g ∈ GS A s ↔ g.length = s ∧ ∀ a ∈ g, a < A := by
  induction s generalizing g with
  | zero =>
    simp only [GS, mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨h, -⟩; exact List.length_eq_zero_iff.mp h
  | succ s ih =>
    simp only [GS, mem_image, mem_product, mem_range]
    constructor
    · rintro ⟨⟨a, g'⟩, ⟨ha, hg'⟩, rfl⟩
      rw [ih] at hg'
      refine ⟨by simp [hg'.1], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hg'.2 b hb
    · rintro ⟨hl, hA⟩
      cases g with
      | nil => simp at hl
      | cons a g' =>
        refine ⟨⟨a, g'⟩, ⟨hA a (by simp), ih.mpr ⟨by simpa using hl, ?_⟩⟩, rfl⟩
        intro b hb; exact hA b (by simp [hb])

lemma GS_mono {A A' s : ℕ} (h : A ≤ A') : GS A s ⊆ GS A' s := by
  intro g hg
  rw [mem_GS] at hg ⊢
  exact ⟨hg.1, fun a ha => lt_of_lt_of_le (hg.2 a ha) h⟩

lemma append_injOn_GS (A s' s : ℕ) :
    Set.InjOn (fun p : List ℕ × List ℕ => p.1 ++ p.2) ↑(GS A s' ×ˢ GS A s) := by
  rintro ⟨g, h⟩ hg ⟨g', h'⟩ hg' he
  simp only [coe_product, Set.mem_prod, mem_coe] at hg hg'
  have := List.append_inj (s₁ := g) (s₂ := g') he
    (by rw [(mem_GS.mp hg.1).1, (mem_GS.mp hg'.1).1])
  obtain ⟨h1, h2⟩ := this
  simp only at h2
  rw [h1, h2]

theorem GS_add (A s' s : ℕ) :
    GS A (s' + s) = (GS A s' ×ˢ GS A s).image (fun p => p.1 ++ p.2) := by
  ext g
  simp only [mem_image, mem_product, mem_GS]
  constructor
  · rintro ⟨hl, hA⟩
    refine ⟨⟨g.take s', g.drop s'⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, List.take_append_drop _ _⟩
    · simp [hl]
    · exact fun a ha => hA a (List.mem_of_mem_take ha)
    · simp [hl]
    · exact fun a ha => hA a (List.mem_of_mem_drop ha)
  · rintro ⟨⟨g₁, g₂⟩, ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩, rfl⟩
    refine ⟨by simp [h1, h2], ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h1' a ha
    · exact h2' a ha

/-- Weighted collision relation `X_w ≡ X_{w'} (mod 3^n)` for words of possibly different
lengths, `X_w = 2^{−|w|}c_w`, stated without inverses: `2^{|w'|}c_w ≡ 2^{|w|}c_{w'}`. -/
def collw (n : ℕ) (w w' : List Bool) : Prop :=
  2 ^ w'.length * cw w ≡ 2 ^ w.length * cw w' [ZMOD 3 ^ n]

instance (n : ℕ) (w w' : List Bool) : Decidable (collw n w w') := by
  unfold collw; infer_instance

/-- **`Λ_s(ρ)`, truncated at gaps `≤ A`**: the weighted collision sum
`Σ_{w,w'} ρ^{|w|+|w'|}·[X_w ≡ X_{w'} mod 3^s]` over tight words with `s` odd letters and all gaps
`≤ A`.  (`Lam_eq_sum_sq`: it equals `Σ_y g_s(y)²`.)  Since all terms are `≥ 0`, it increases with
`A` (`Lam_mono`) to sf2's `Λ_s(ρ)`. -/
noncomputable def Lam (A : ℕ) (ρ : ℝ) (s : ℕ) : ℝ :=
  ∑ g ∈ GS A s, ∑ g' ∈ GS A s,
    ρ ^ (gw g).length * ρ ^ (gw g').length * if collw s (gw g) (gw g') then 1 else 0

/-- Truncated mass of one gap: `M_A(ρ) = Σ_{a=1}^{A} ρ^a` (`→ ρ/(1−ρ)`). -/
noncomputable def Mass (A : ℕ) (ρ : ℝ) : ℝ := ∑ a ∈ range A, ρ ^ (a + 1)

/-- The normalised count `L_s = 3^s·Λ_s/M^{2s}` (truncated model). -/
noncomputable def Lnorm (A : ℕ) (ρ : ℝ) (s : ℕ) : ℝ := 3 ^ s * Lam A ρ s / Mass A ρ ^ (2 * s)

lemma Lam_nonneg (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) : 0 ≤ Lam A ρ s := by
  unfold Lam
  refine sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ?_))
  split_ifs
  · rw [mul_one]; positivity
  · rw [mul_zero]

/-- Truncation is monotone: `Λ^{(A)}_s ≤ Λ^{(A')}_s` for `A ≤ A'`. -/
theorem Lam_mono {A A' : ℕ} (h : A ≤ A') {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) :
    Lam A ρ s ≤ Lam A' ρ s := by
  unfold Lam
  have hnn : ∀ g g' : List ℕ, 0 ≤ ρ ^ (gw g).length * ρ ^ (gw g').length *
      (if collw s (gw g) (gw g') then (1 : ℝ) else 0) := by
    intro g g'
    split_ifs
    · rw [mul_one]; positivity
    · rw [mul_zero]
  calc _ ≤ ∑ g ∈ GS A s, ∑ g' ∈ GS A' s, ρ ^ (gw g).length * ρ ^ (gw g').length *
          (if collw s (gw g) (gw g') then (1 : ℝ) else 0) :=
        sum_le_sum (fun g _ => sum_le_sum_of_subset_of_nonneg (GS_mono h)
          (fun g' _ _ => hnn g g'))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (GS_mono h)
          (fun g _ _ => sum_nonneg (fun g' _ => hnn g g'))

/-- Total mass: `Σ_{g ∈ GS A s} ρ^{|gw g|} = M_A(ρ)^s`. -/
theorem mass_GS (A : ℕ) (ρ : ℝ) (s : ℕ) :
    ∑ g ∈ GS A s, ρ ^ (gw g).length = Mass A ρ ^ s := by
  induction s with
  | zero => simp [GS, gw]
  | succ s ih =>
    simp only [GS]
    rw [sum_image]
    · rw [sum_product, pow_succ, mul_comm, ← ih, Mass, sum_mul_sum]
      refine sum_congr rfl (fun a _ => sum_congr rfl (fun g _ => ?_))
      rw [length_gw_cons, pow_add]
    · rintro ⟨a, g⟩ _ ⟨a', g'⟩ _ he
      simp only [List.cons.injEq] at he
      rw [he.1, he.2]

/-! ### `X_w` in `ZMod (3^n)` and the Cauchy–Schwarz step -/

/-- `2⁻¹` in `ZMod (3^n)`. -/
noncomputable def hinv (n : ℕ) : ZMod (3 ^ n) := ((2 : ℕ) : ZMod (3 ^ n))⁻¹

lemma two_mul_hinv (n : ℕ) : (2 : ZMod (3 ^ n)) * hinv n = 1 := by
  have := ZMod.coe_mul_inv_eq_one 2 (Nat.Coprime.pow_right n (by norm_num : Nat.Coprime 2 3))
  simpa [hinv] using this

lemma two_pow_mul_hinv_pow (n m : ℕ) : (2 : ZMod (3 ^ n)) ^ m * hinv n ^ m = 1 := by
  rw [← mul_pow, two_mul_hinv, one_pow]

/-- `X_w = 2^{−|w|}·c_w ∈ ZMod (3^n)`. -/
noncomputable def Xm (n : ℕ) (w : List Bool) : ZMod (3 ^ n) := (cw w : ZMod (3 ^ n)) * hinv n ^ w.length

lemma unit_swap {R : Type*} [CommRing R] (t h C C' : R) (b b' : ℕ) (hth : t * h = 1) :
    t ^ b' * C = t ^ b * C' ↔ C * h ^ b = C' * h ^ b' := by
  have k : ∀ m : ℕ, t ^ m * h ^ m = 1 := fun m => by rw [← mul_pow, hth, one_pow]
  have kb := k b
  have kb' := k b'
  constructor
  · intro e
    linear_combination (h ^ b * h ^ b') * e - C * h ^ b * kb' + C' * h ^ b' * kb
  · intro e
    linear_combination (t ^ b * t ^ b') * e - t ^ b' * C * kb + t ^ b * C' * kb'

lemma zmod_three_pow_cast (n : ℕ) : ((3 : ℤ) ^ n) = (((3 ^ n : ℕ)) : ℤ) := by push_cast; rfl

/-- `collw n w w' ↔ X_w = X_{w'}` in `ZMod (3^n)`. -/
theorem collw_iff (n : ℕ) (w w' : List Bool) : collw n w w' ↔ Xm n w = Xm n w' := by
  unfold collw Xm
  rw [zmod_three_pow_cast, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact unit_swap _ _ _ _ _ _ (two_mul_hinv n)

/-- The weighted fibre function `G(y) = Σ_{i ∈ I} wt_i·[X_i = y]`. -/
noncomputable def gfun {ι : Type*} {M : ℕ} (I : Finset ι) (wt : ι → ℝ) (X : ι → ZMod M)
    (y : ZMod M) : ℝ :=
  ∑ i ∈ I, if X i = y then wt i else 0

lemma pair_sum_eq {ι : Type*} {M : ℕ} [NeZero M] (I : Finset ι) (wt : ι → ℝ) (X : ι → ZMod M)
    (f : ZMod M → ZMod M) :
    ∑ i ∈ I, ∑ j ∈ I, wt i * wt j * (if X j = f (X i) then (1 : ℝ) else 0) =
      ∑ y, gfun I wt X y * gfun I wt X (f y) := by
  unfold gfun
  simp_rw [sum_mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_eq_single (X i)]
  · split_ifs <;> simp_all
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

/-- **Cauchy–Schwarz over an affine twist**: for any weights, any `X : ι → ZMod M`, a unit `α`
and any `β`, `Σ_{i,j} wt_i wt_j [X_j = αX_i + β] ≤ Σ_{i,j} wt_i wt_j [X_j = X_i]`. -/
theorem twist_le {ι : Type*} {M : ℕ} [NeZero M] (I : Finset ι) (wt : ι → ℝ) (X : ι → ZMod M)
    (α β : ZMod M) (hα : IsUnit α) :
    ∑ i ∈ I, ∑ j ∈ I, wt i * wt j * (if X j = α * X i + β then 1 else 0) ≤
      ∑ i ∈ I, ∑ j ∈ I, wt i * wt j * (if X j = X i then 1 else 0) := by
  have h1 := pair_sum_eq I wt X (fun y => α * y + β)
  have h2 := pair_sum_eq I wt X id
  simp only [id] at h2
  rw [h1, h2]
  set G := gfun I wt X
  have hbij : Function.Bijective (fun y : ZMod M => α * y + β) := by
    have hinj : Function.Injective (fun y : ZMod M => α * y + β) := by
      intro y y' he
      simp only [add_left_inj] at he
      exact hα.mul_left_cancel he
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  have hsq : ∑ y, G (α * y + β) ^ 2 = ∑ y, G y ^ 2 :=
    hbij.sum_comp (fun y => G y ^ 2)
  have : ∀ y, G y * G (α * y + β) ≤ (G y ^ 2 + G (α * y + β) ^ 2) / 2 := by
    intro y; nlinarith [sq_nonneg (G y - G (α * y + β))]
  calc ∑ y, G y * G (α * y + β) ≤ ∑ y, (G y ^ 2 + G (α * y + β) ^ 2) / 2 :=
        sum_le_sum (fun y _ => this y)
    _ = ∑ y, G y * G y := by
        rw [← sum_div, sum_add_distrib, hsq]; simp_rw [sq]; ring

/-- `Λ_s = Σ_{y ∈ ℤ/3^s} g_s(y)²`, `g_s(y) = Σ_{g} ρ^{|gw g|}·[X_{gw g} = y]`. -/
theorem Lam_eq_sum_sq (A : ℕ) (ρ : ℝ) (s : ℕ) :
    Lam A ρ s = ∑ y, gfun (GS A s) (fun g => ρ ^ (gw g).length) (fun g => Xm s (gw g)) y ^ 2 := by
  have h := pair_sum_eq (GS A s) (fun g => ρ ^ (gw g).length) (fun g => Xm s (gw g)) id
  simp only [id] at h
  simp_rw [sq]
  rw [← h, Lam]
  refine sum_congr rfl (fun g _ => sum_congr rfl (fun g' _ => ?_))
  by_cases hc : Xm s (gw g) = Xm s (gw g')
  · have := (collw_iff s (gw g) (gw g')).mpr hc
    simp [this, hc.symm]
  · have : ¬ collw s (gw g) (gw g') := fun h => hc ((collw_iff _ _ _).mp h)
    have hc' : ¬ Xm s (gw g') = Xm s (gw g) := fun h => hc h.symm
    simp [this, hc']

/-! ## Part 3. Theorem 1 (i)–(iii) in the truncated model -/

lemma wt_append (ρ : ℝ) (g g' : List ℕ) :
    ρ ^ (gw (g ++ g')).length = ρ ^ (gw g).length * ρ ^ (gw g').length := by
  rw [gw_append, List.length_append, pow_add]

lemma count_of_mem_GS {A s : ℕ} {g : List ℕ} (h : g ∈ GS A s) : (gw g).count true = s := by
  rw [count_gw, (mem_GS.mp h).1]

/-- The basic identity for a pair of concatenations `uv`, `u'v'` (`v, v'` with `s` odd letters):
`collw n (uv) (u'v') ↔ 3^n ∣ 3^s·(2^{a+b}c_{u'} − 2^{a'+b'}c_u) + 2^{a+a'}·(2^b c_{v'} − 2^{b'}c_v)`. -/
lemma collw_append_iff {u u' v v' : List Bool} {s n : ℕ} (hv : v.count true = s)
    (hv' : v'.count true = s) :
    collw n (u ++ v) (u' ++ v') ↔
      (3 : ℤ) ^ n ∣ 3 ^ s * (2 ^ (u.length + v.length) * cw u' -
          2 ^ (u'.length + v'.length) * cw u) +
        2 ^ (u.length + u'.length) * (2 ^ v.length * cw v' - 2 ^ v'.length * cw v) := by
  unfold collw
  rw [Int.modEq_iff_dvd, cw_concat rfl hv, cw_concat rfl hv']
  simp only [List.length_append]
  constructor <;> intro h <;> convert h using 1 <;> ring

lemma collw_iff_dvd (n : ℕ) (v v' : List Bool) :
    collw n v v' ↔ (3 : ℤ) ^ n ∣ 2 ^ v.length * cw v' - 2 ^ v'.length * cw v := by
  unfold collw; rw [Int.modEq_iff_dvd]

/-- Mod `3^s`, the prefix blocks are invisible: `X_{uv} ≡ X_{u'v'} ⇔ X_v ≡ X_{v'} (mod 3^s)`. -/
theorem collw_low {u u' v v' : List Bool} {s : ℕ} (hv : v.count true = s)
    (hv' : v'.count true = s) : collw s (u ++ v) (u' ++ v') ↔ collw s v v' := by
  rw [collw_append_iff hv hv', collw_iff_dvd]
  constructor
  · intro h
    have h2 := dvd_sub h (dvd_mul_right ((3 : ℤ) ^ s) (2 ^ (u.length + v.length) * cw u' -
          2 ^ (u'.length + v'.length) * cw u))
    rw [add_sub_cancel_left] at h2
    exact (isCoprime_three_two s _).dvd_of_dvd_mul_left h2
  · intro h
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right h _)

/-- A collision mod `3^{s'+s}` restricts to a collision of the suffixes mod `3^s` (nestedness). -/
theorem collw_high {u u' v v' : List Bool} {s s' : ℕ} (hv : v.count true = s)
    (hv' : v'.count true = s) (h : collw (s' + s) (u ++ v) (u' ++ v')) : collw s v v' := by
  rw [← collw_low (u := u) (u' := u') hv hv', collw_append_iff hv hv']
  rw [collw_append_iff hv hv'] at h
  exact (pow_dvd_pow 3 (Nat.le_add_left s s')).trans h

/-- Given the suffix collision `2^b c_{v'} − 2^{b'} c_v = 3^s e`, a collision of `uv, u'v'`
mod `3^{s'+s}` is an affine relation `X_{u'} = α·X_u + β` mod `3^{s'}`, with
`α = 2^{b'}·2^{−b}` (a unit) and `β = −e·2^{−b}` depending only on `(v, v')`. -/
theorem collw_twist {u u' v v' : List Bool} {s s' : ℕ} (hv : v.count true = s)
    (hv' : v'.count true = s) {e : ℤ}
    (he : 2 ^ v.length * cw v' - 2 ^ v'.length * cw v = 3 ^ s * e)
    (hcol : collw (s' + s) (u ++ v) (u' ++ v')) :
    Xm s' u' = (2 ^ v'.length * hinv s' ^ v.length) * Xm s' u + (-(e : ZMod (3 ^ s')) *
      hinv s' ^ v.length) := by
  rw [collw_append_iff hv hv', he] at hcol
  have h2 : (3 : ℤ) ^ s * 3 ^ s' ∣ 3 ^ s * ((2 ^ (u.length + v.length) * cw u' -
      2 ^ (u'.length + v'.length) * cw u) + 2 ^ (u.length + u'.length) * e) := by
    rw [← pow_add, add_comm s s']; convert hcol using 1; ring
  have h3 := (mul_dvd_mul_iff_left (by positivity : (3 : ℤ) ^ s ≠ 0)).mp h2
  rw [zmod_three_pow_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
  push_cast at h3
  unfold Xm
  have kP := two_pow_mul_hinv_pow s' u.length
  have kQ := two_pow_mul_hinv_pow s' v.length
  have kR := two_pow_mul_hinv_pow s' u'.length
  set t : ZMod (3 ^ s') := 2
  set η := hinv s'
  set a := u.length
  set b := v.length
  set a' := u'.length
  set b' := v'.length
  set C : ZMod (3 ^ s') := (cw u : ZMod (3 ^ s'))
  set C' : ZMod (3 ^ s') := (cw u' : ZMod (3 ^ s'))
  linear_combination (η ^ a * η ^ a' * η ^ b) * h3 - (C' * η ^ a' + (e : ZMod (3 ^ s')) * η ^ b) * kP -
    (t ^ a * η ^ a * C' * η ^ a') * kQ +
    (t ^ b' * η ^ b * η ^ a * C - t ^ a * η ^ a * (e : ZMod (3 ^ s')) * η ^ b) * kR

lemma isUnit_two (n : ℕ) : IsUnit (2 : ZMod (3 ^ n)) := IsUnit.of_mul_eq_one _ (two_mul_hinv n)

lemma isUnit_hinv (n : ℕ) : IsUnit (hinv n) :=
  IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact two_mul_hinv n)

/-- `Λ` written with `X`: `Λ_s = Σ_{g,g'} ρ^{|g|+|g'|}·[X_{g'} = X_g]`. -/
lemma Lam_eq_Xm (A : ℕ) (ρ : ℝ) (s : ℕ) :
    Lam A ρ s = ∑ g ∈ GS A s, ∑ g' ∈ GS A s, ρ ^ (gw g).length * ρ ^ (gw g').length *
      (if Xm s (gw g') = Xm s (gw g) then 1 else 0) := by
  unfold Lam
  refine sum_congr rfl (fun g _ => sum_congr rfl (fun g' _ => ?_))
  by_cases hc : Xm s (gw g) = Xm s (gw g')
  · have := (collw_iff s (gw g) (gw g')).mpr hc
    simp [this, hc.symm]
  · have : ¬ collw s (gw g) (gw g') := fun h => hc ((collw_iff _ _ _).mp h)
    have hc' : ¬ Xm s (gw g') = Xm s (gw g) := fun h => hc h.symm
    simp [this, hc']

/-- `Λ_{s'+s}` as a sum over pairs of block pairs. -/
lemma Lam_add_eq (A : ℕ) (ρ : ℝ) (s' s : ℕ) :
    Lam A ρ (s' + s) = ∑ g₂ ∈ GS A s, ∑ g₂' ∈ GS A s, ∑ g₁ ∈ GS A s', ∑ g₁' ∈ GS A s',
      ρ ^ (gw g₁).length * ρ ^ (gw g₂).length * (ρ ^ (gw g₁').length * ρ ^ (gw g₂').length) *
        (if collw (s' + s) (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂') then 1 else 0) := by
  unfold Lam
  rw [GS_add, sum_image (append_injOn_GS A s' s), sum_product_right]
  refine sum_congr rfl (fun g₂ _ => ?_)
  simp_rw [sum_image (append_injOn_GS A s' s), sum_product_right]
  rw [sum_comm]
  refine sum_congr rfl (fun g₂' _ => sum_congr rfl (fun g₁ _ => sum_congr rfl (fun g₁' _ => ?_)))
  rw [wt_append, wt_append, gw_append, gw_append]

/-- **Theorem 1(i) (sub-multiplicativity)**: `Λ_{s'+s} ≤ Λ_{s'}·Λ_s` (every truncation `A`). -/
theorem Lam_submul (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s' s : ℕ) :
    Lam A ρ (s' + s) ≤ Lam A ρ s' * Lam A ρ s := by
  set W : List ℕ → ℝ := fun g => ρ ^ (gw g).length with hWdef
  have hW : ∀ g, 0 ≤ W g := fun g => pow_nonneg hρ _
  rw [Lam_add_eq]
  have key : ∀ g₂ ∈ GS A s, ∀ g₂' ∈ GS A s,
      ∑ g₁ ∈ GS A s', ∑ g₁' ∈ GS A s', W g₁ * W g₂ * (W g₁' * W g₂') *
        (if collw (s' + s) (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂') then (1 : ℝ) else 0) ≤
      W g₂ * W g₂' * (if collw s (gw g₂) (gw g₂') then 1 else 0) * Lam A ρ s' := by
    intro g₂ hg₂ g₂' hg₂'
    have hv := count_of_mem_GS hg₂
    have hv' := count_of_mem_GS hg₂'
    by_cases hc : collw s (gw g₂) (gw g₂')
    · obtain ⟨e, he⟩ := (collw_iff_dvd s _ _).mp hc
      set α : ZMod (3 ^ s') := 2 ^ (gw g₂').length * hinv s' ^ (gw g₂).length
      set β : ZMod (3 ^ s') := -(e : ZMod (3 ^ s')) * hinv s' ^ (gw g₂).length
      have hα : IsUnit α := ((isUnit_two s').pow _).mul ((isUnit_hinv s').pow _)
      have hpt : ∀ g₁ g₁' : List ℕ, W g₁ * W g₂ * (W g₁' * W g₂') *
          (if collw (s' + s) (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂') then (1 : ℝ) else 0) ≤
          W g₂ * W g₂' * (W g₁ * W g₁' *
            (if Xm s' (gw g₁') = α * Xm s' (gw g₁) + β then 1 else 0)) := by
        intro g₁ g₁'
        by_cases h : collw (s' + s) (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂')
        · have := collw_twist hv hv' he h
          rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _
            (eq_true (show Xm s' (gw g₁') = α * Xm s' (gw g₁) + β from this))]
          exact le_of_eq (by ring)
        · simp only [h, ↓reduceIte, mul_zero]
          have := hW g₁; have := hW g₁'; have := hW g₂; have := hW g₂'
          split_ifs <;> positivity
      calc _ ≤ ∑ g₁ ∈ GS A s', ∑ g₁' ∈ GS A s', W g₂ * W g₂' * (W g₁ * W g₁' *
            (if Xm s' (gw g₁') = α * Xm s' (gw g₁) + β then 1 else 0)) :=
            sum_le_sum (fun g₁ _ => sum_le_sum (fun g₁' _ => hpt g₁ g₁'))
        _ = W g₂ * W g₂' * ∑ g₁ ∈ GS A s', ∑ g₁' ∈ GS A s', W g₁ * W g₁' *
            (if Xm s' (gw g₁') = α * Xm s' (gw g₁) + β then 1 else 0) := by
            rw [mul_sum]; simp_rw [mul_sum]
        _ ≤ W g₂ * W g₂' * ∑ g₁ ∈ GS A s', ∑ g₁' ∈ GS A s', W g₁ * W g₁' *
            (if Xm s' (gw g₁') = Xm s' (gw g₁) then 1 else 0) :=
            mul_le_mul_of_nonneg_left
              (twist_le (GS A s') W (fun g => Xm s' (gw g)) α β hα)
              (mul_nonneg (hW g₂) (hW g₂'))
        _ = _ := by rw [Lam_eq_Xm]; simp only [hc, ↓reduceIte, mul_one]; rfl
    · simp only [hc, ↓reduceIte, mul_zero, zero_mul]
      refine le_of_eq (sum_eq_zero (fun g₁ _ => sum_eq_zero (fun g₁' _ => ?_)))
      have : ¬ collw (s' + s) (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂') :=
        fun h => hc (collw_high hv hv' h)
      simp only [this, ↓reduceIte, mul_zero]
  calc _ ≤ ∑ g₂ ∈ GS A s, ∑ g₂' ∈ GS A s,
        W g₂ * W g₂' * (if collw s (gw g₂) (gw g₂') then 1 else 0) * Lam A ρ s' :=
        sum_le_sum (fun g₂ hg₂ => sum_le_sum (fun g₂' hg₂' => key g₂ hg₂ g₂' hg₂'))
    _ = (∑ g₂ ∈ GS A s, ∑ g₂' ∈ GS A s,
        W g₂ * W g₂' * (if collw s (gw g₂) (gw g₂') then 1 else 0)) * Lam A ρ s' := by
        rw [sum_mul]; simp_rw [sum_mul]
    _ = Lam A ρ s' * Lam A ρ s := by rw [mul_comm]; rfl

/-- `3^s·x = 3^s·(x mod 3)` in `ZMod (3^{s+1})`. -/
lemma three_pow_mul_mod (s : ℕ) (x : ZMod (3 ^ (s + 1))) :
    (3 : ZMod (3 ^ (s + 1))) ^ s * x = 3 ^ s * ((x.val % 3 : ℕ) : ZMod (3 ^ (s + 1))) := by
  have h0 : (3 : ZMod (3 ^ (s + 1))) ^ (s + 1) = 0 := by
    exact_mod_cast ZMod.natCast_self (3 ^ (s + 1))
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div x.val 3]
  push_cast
  linear_combination ((x.val / 3 : ℕ) : ZMod (3 ^ (s + 1))) * h0

/-- A collision mod `3^s` lifts to one of three shifted collisions mod `3^{s+1}`. -/
lemma collw_lift {w w' : List Bool} {s : ℕ} (hc : collw s w w') :
    ∃ j < 3, Xm (s + 1) w' = 1 * Xm (s + 1) w + (3 : ZMod (3 ^ (s + 1))) ^ s * (j : ℕ) := by
  obtain ⟨q, hq⟩ := (collw_iff_dvd s _ _).mp hc
  have H : ((2 ^ w.length * cw w' - 2 ^ w'.length * cw w : ℤ) : ZMod (3 ^ (s + 1))) =
      ((3 ^ s * q : ℤ) : ZMod (3 ^ (s + 1))) := by rw [hq]
  push_cast at H
  set x : ZMod (3 ^ (s + 1)) := (q : ZMod (3 ^ (s + 1))) * hinv (s + 1) ^ w.length *
    hinv (s + 1) ^ w'.length
  refine ⟨x.val % 3, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [← three_pow_mul_mod]
  unfold Xm
  have kb := two_pow_mul_hinv_pow (s + 1) w.length
  have kb' := two_pow_mul_hinv_pow (s + 1) w'.length
  linear_combination (hinv (s + 1) ^ w.length * hinv (s + 1) ^ w'.length) * H -
    (cw w' : ZMod (3 ^ (s + 1))) * hinv (s + 1) ^ w'.length * kb +
    (cw w : ZMod (3 ^ (s + 1))) * hinv (s + 1) ^ w.length * kb'

/-- **Theorem 1(ii), weighted form**: `M_A(ρ)²·Λ_s ≤ 3·Λ_{s+1}` (critic-359's Cauchy–Schwarz:
the mass of `g_{s+1}` over a class mod `3^s` is `M·g_s`, and a class mod `3^s` has 3 lifts). -/
theorem Lam_mono_step (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℕ) :
    Mass A ρ ^ 2 * Lam A ρ s ≤ 3 * Lam A ρ (s + 1) := by
  set W : List ℕ → ℝ := fun g => ρ ^ (gw g).length with hWdef
  have hW : ∀ g, 0 ≤ W g := fun g => pow_nonneg hρ _
  -- `M²Λ_s` as a sum over `GS A (1 + s)` of the collisions mod `3^s`
  have hM : Mass A ρ = ∑ g ∈ GS A 1, W g := by rw [mass_GS, pow_one]
  have h1 : Mass A ρ ^ 2 * Lam A ρ s = ∑ g₂ ∈ GS A s, ∑ g₂' ∈ GS A s, ∑ g₁ ∈ GS A 1,
      ∑ g₁' ∈ GS A 1, W g₁ * W g₂ * (W g₁' * W g₂') *
        (if collw s (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂') then 1 else 0) := by
    rw [hM, sq, Lam, mul_sum]
    refine sum_congr rfl (fun g₂ hg₂ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun g₂' hg₂' => ?_)
    simp only [collw_low (count_of_mem_GS hg₂) (count_of_mem_GS hg₂')]
    rw [sum_mul_sum, sum_mul]
    refine sum_congr rfl (fun g₁ _ => ?_)
    rw [sum_mul]
    refine sum_congr rfl (fun g₁' _ => ?_)
    simp only [hWdef]
    ring
  -- the same sum over `GS A (1+s)`
  have h2 : ∑ g₂ ∈ GS A s, ∑ g₂' ∈ GS A s, ∑ g₁ ∈ GS A 1, ∑ g₁' ∈ GS A 1,
      W g₁ * W g₂ * (W g₁' * W g₂') *
        (if collw s (gw g₁ ++ gw g₂) (gw g₁' ++ gw g₂') then (1 : ℝ) else 0) =
      ∑ g ∈ GS A (1 + s), ∑ g' ∈ GS A (1 + s), W g * W g' *
        (if collw s (gw g) (gw g') then 1 else 0) := by
    rw [GS_add, sum_image (append_injOn_GS A 1 s), sum_product_right]
    refine sum_congr rfl (fun g₂ _ => ?_)
    simp_rw [sum_image (append_injOn_GS A 1 s), sum_product_right]
    rw [sum_comm]
    refine sum_congr rfl (fun g₂' _ => sum_congr rfl (fun g₁ _ => sum_congr rfl (fun g₁' _ => ?_)))
    simp only [hWdef]
    rw [wt_append, wt_append, gw_append, gw_append]
  rw [h1, h2, ← add_comm s 1]
  -- pointwise: a collision mod `3^s` is one of three shifted collisions mod `3^{s+1}`
  have hpt : ∀ g g' : List ℕ, W g * W g' * (if collw s (gw g) (gw g') then (1 : ℝ) else 0) ≤
      ∑ j ∈ range 3, W g * W g' * (if Xm (s + 1) (gw g') = 1 * Xm (s + 1) (gw g) +
        (3 : ZMod (3 ^ (s + 1))) ^ s * (j : ℕ) then 1 else 0) := by
    intro g g'
    have hnn : ∀ j ∈ range 3, 0 ≤ W g * W g' * (if Xm (s + 1) (gw g') = 1 * Xm (s + 1) (gw g) +
        (3 : ZMod (3 ^ (s + 1))) ^ s * (j : ℕ) then (1 : ℝ) else 0) := by
      intro j _; have := hW g; have := hW g'; split_ifs <;> positivity
    by_cases hc : collw s (gw g) (gw g')
    · obtain ⟨j, hj, hjx⟩ := collw_lift hc
      have := single_le_sum hnn (mem_range.mpr hj)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hjx)] at this
      simp only [hc, ↓reduceIte]; exact this
    · simp only [hc, ↓reduceIte, mul_zero]; exact sum_nonneg hnn
  calc _ ≤ ∑ g ∈ GS A (s + 1), ∑ g' ∈ GS A (s + 1), ∑ j ∈ range 3, W g * W g' *
        (if Xm (s + 1) (gw g') = 1 * Xm (s + 1) (gw g) +
          (3 : ZMod (3 ^ (s + 1))) ^ s * (j : ℕ) then 1 else 0) :=
        sum_le_sum (fun g _ => sum_le_sum (fun g' _ => hpt g g'))
    _ = ∑ j ∈ range 3, ∑ g ∈ GS A (s + 1), ∑ g' ∈ GS A (s + 1), W g * W g' *
        (if Xm (s + 1) (gw g') = 1 * Xm (s + 1) (gw g) +
          (3 : ZMod (3 ^ (s + 1))) ^ s * (j : ℕ) then 1 else 0) := by
        symm; rw [sum_comm]; refine sum_congr rfl (fun _ _ => ?_); rw [sum_comm]
    _ ≤ ∑ _j ∈ range 3, Lam A ρ (s + 1) := by
        refine sum_le_sum (fun j _ => ?_)
        rw [Lam_eq_Xm]
        exact twist_le _ W (fun g => Xm (s + 1) (gw g)) 1 _ isUnit_one
    _ = 3 * Lam A ρ (s + 1) := by simp

/-- **Theorem 1(i) for `L`**: `L_{s'+s} ≤ L_{s'}·L_s`. -/
theorem Lnorm_submul (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (s' s : ℕ) :
    Lnorm A ρ (s' + s) ≤ Lnorm A ρ s' * Lnorm A ρ s := by
  unfold Lnorm
  have hc : (0 : ℝ) ≤ 3 ^ (s' + s) / Mass A ρ ^ (2 * (s' + s)) := by
    have : 0 ≤ Mass A ρ := sum_nonneg (fun _ _ => pow_nonneg hρ _)
    positivity
  calc 3 ^ (s' + s) * Lam A ρ (s' + s) / Mass A ρ ^ (2 * (s' + s))
      = 3 ^ (s' + s) / Mass A ρ ^ (2 * (s' + s)) * Lam A ρ (s' + s) := by ring
    _ ≤ 3 ^ (s' + s) / Mass A ρ ^ (2 * (s' + s)) * (Lam A ρ s' * Lam A ρ s) :=
        mul_le_mul_of_nonneg_left (Lam_submul A hρ s' s) hc
    _ = _ := by rw [mul_add, pow_add, pow_add]; field_simp

/-- **Theorem 1(ii)**: `L_s` is non-decreasing in `s` (for `M_A(ρ) > 0`, i.e. `A ≥ 1`, `ρ > 0`). -/
theorem Lnorm_mono (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : 0 < Mass A ρ) (s : ℕ) :
    Lnorm A ρ s ≤ Lnorm A ρ (s + 1) := by
  unfold Lnorm
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have := Lam_mono_step A hρ s
  have e : Mass A ρ ^ (2 * (s + 1)) = Mass A ρ ^ (2 * s) * Mass A ρ ^ 2 := by
    rw [← pow_add]; ring_nf
  rw [e]
  have hp : (0 : ℝ) ≤ 3 ^ s * Mass A ρ ^ (2 * s) := by positivity
  calc 3 ^ s * Lam A ρ s * (Mass A ρ ^ (2 * s) * Mass A ρ ^ 2)
      = 3 ^ s * Mass A ρ ^ (2 * s) * (Mass A ρ ^ 2 * Lam A ρ s) := by ring
    _ ≤ 3 ^ s * Mass A ρ ^ (2 * s) * (3 * Lam A ρ (s + 1)) := mul_le_mul_of_nonneg_left this hp
    _ = _ := by ring

lemma Mass_pos {A : ℕ} (hA : 1 ≤ A) {ρ : ℝ} (hρ : 0 < ρ) : 0 < Mass A ρ := by
  unfold Mass
  exact sum_pos (fun _ _ => pow_pos hρ _) ⟨0, mem_range.mpr hA⟩

/-! ### Theorem 1(iii): transfer to type classes -/

/-- Strip the leading even letters and read off the gap list: `w = 0^e ++ gw g`. -/
def strip : List Bool → ℕ × List ℕ
  | [] => (0, [])
  | false :: w => ((strip w).1 + 1, (strip w).2)
  | true :: w => (0, (strip w).1 :: (strip w).2)

lemma strip_spec (w : List Bool) : w = List.replicate (strip w).1 false ++ gw (strip w).2 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [strip, List.replicate_succ, List.cons_append]; rw [← ih]
    · simp only [strip, List.replicate_zero, List.nil_append, gw, blk, List.cons_append]
      rw [← ih]

lemma cw_replicate_false (e : ℕ) : cw (List.replicate e false) = 0 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [List.replicate_succ, cw, ih]

lemma cw_pad (e : ℕ) (t : List Bool) : cw (List.replicate e false ++ t) = 2 ^ e * cw t := by
  rw [cw_append, cw_replicate_false]; simp

/-- **Theorem 1(iii)**: `ρ^{2ℓ}·Coll3_{ℓ,k} ≤ Λ_k(ρ)` (truncated at `A = ℓ`, hence for every
`A ≥ ℓ` by `Lam_mono`, and for sf2's untruncated `Λ_k(ρ)`), for `0 ≤ ρ ≤ 1`. -/
theorem coll3_le_Lam (ℓ k : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ρ ^ (2 * ℓ) * (Coll3 k (V ℓ k) : ℝ) ≤ Lam ℓ ρ k := by
  set st : List Bool → List ℕ := fun w => (strip w).2 with hst
  have hspec : ∀ w ∈ V ℓ k, (strip w).1 + (gw (st w)).length = ℓ ∧ (st w).length = k := by
    intro w hw
    obtain ⟨hl, hc⟩ := mem_V.mp hw
    have := strip_spec w
    constructor
    · rw [← hl]; conv_rhs => rw [this]
      simp [hst]
    · rw [← count_gw, ← hc]; conv_rhs => rw [this]
      simp [hst, List.count_replicate]
  have hmem : ∀ w ∈ V ℓ k, st w ∈ GS ℓ k := by
    intro w hw
    rw [mem_GS]
    refine ⟨(hspec w hw).2, fun a ha => ?_⟩
    have := lt_length_gw ha
    have := (hspec w hw).1
    omega
  have hlen : ∀ w ∈ V ℓ k, (gw (st w)).length ≤ ℓ := fun w hw => by
    have := (hspec w hw).1; omega
  have hinj : Set.InjOn st ↑(V ℓ k) := by
    intro w hw w' hw' he
    simp only [mem_coe] at hw hw'
    have e1 := (hspec w hw).1
    have e2 := (hspec w' hw').1
    have he' : (strip w).2 = (strip w').2 := he
    rw [hst] at e1 e2
    simp only at e1 e2
    rw [he'] at e1
    have : (strip w).1 = (strip w').1 := by omega
    rw [strip_spec w, strip_spec w', this, he']
  have hcoll : ∀ w ∈ V ℓ k, ∀ w' ∈ V ℓ k, cw w ≡ cw w' [ZMOD 3 ^ k] →
      collw k (gw (st w)) (gw (st w')) := by
    intro w hw w' hw' h
    have h' := Int.ModEq.dvd h
    rw [strip_spec w, strip_spec w', cw_pad, cw_pad] at h'
    rw [collw_iff_dvd]
    have e1 := (hspec w hw).1
    have e2 := (hspec w' hw').1
    set e := (strip w).1
    set e' := (strip w').1
    set t := gw (st w)
    set t' := gw (st w')
    have p1 : (2 : ℤ) ^ ℓ = 2 ^ e * 2 ^ t.length := by rw [← pow_add, e1]
    have p2 : (2 : ℤ) ^ ℓ = 2 ^ e' * 2 ^ t'.length := by rw [← pow_add, e2]
    have : (3 : ℤ) ^ k ∣ 2 ^ (e + e') * (2 ^ t.length * cw t' - 2 ^ t'.length * cw t) := by
      have : 2 ^ (e + e') * (2 ^ t.length * cw t' - 2 ^ t'.length * cw t) =
          2 ^ ℓ * (2 ^ e' * cw t' - 2 ^ e * cw t) := by
        rw [pow_add]
        linear_combination (-(2 : ℤ) ^ e' * cw t') * p1 + ((2 : ℤ) ^ e * cw t) * p2
      rw [this]; exact dvd_mul_of_dvd_right h' _
    exact (isCoprime_three_two k _).dvd_of_dvd_mul_left this
  set F : List ℕ → List ℕ → ℝ := fun g g' => ρ ^ (gw g).length * ρ ^ (gw g').length *
    (if collw k (gw g) (gw g') then 1 else 0) with hF
  have hFnn : ∀ g g', 0 ≤ F g g' := by
    intro g g'; simp only [hF]; split_ifs
    · rw [mul_one]; positivity
    · rw [mul_zero]
  unfold Coll3 Coll
  rw [Xc_eq_double]
  push_cast
  rw [mul_sum]
  calc ∑ w ∈ V ℓ k, ρ ^ (2 * ℓ) * ∑ w' ∈ V ℓ k, (if cw w ≡ cw w' [ZMOD 3 ^ k] then (1 : ℝ) else 0)
      ≤ ∑ w ∈ V ℓ k, ∑ w' ∈ V ℓ k, F (st w) (st w') := by
        refine sum_le_sum (fun w hw => ?_)
        rw [mul_sum]
        refine sum_le_sum (fun w' hw' => ?_)
        by_cases h : cw w ≡ cw w' [ZMOD 3 ^ k]
        · simp only [hF, h, hcoll w hw w' hw' h, ↓reduceIte, mul_one]
          rw [show 2 * ℓ = ℓ + ℓ by ring, pow_add]
          exact mul_le_mul (pow_le_pow_of_le_one h0 h1 (hlen w hw))
            (pow_le_pow_of_le_one h0 h1 (hlen w' hw')) (by positivity) (by positivity)
        · simp only [h, ↓reduceIte, mul_zero]; exact hFnn _ _
    _ = ∑ g ∈ (V ℓ k).image st, ∑ g' ∈ (V ℓ k).image st, F g g' := by
        rw [sum_image hinj]
        refine sum_congr rfl (fun w _ => ?_)
        rw [sum_image hinj]
    _ ≤ ∑ g ∈ GS ℓ k, ∑ g' ∈ GS ℓ k, F g g' := by
        have hsub : (V ℓ k).image st ⊆ GS ℓ k := by
          intro g hg
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hg
          exact hmem w hw
        calc _ ≤ ∑ g ∈ (V ℓ k).image st, ∑ g' ∈ GS ℓ k, F g g' :=
              sum_le_sum (fun g _ => sum_le_sum_of_subset_of_nonneg hsub
                (fun g' _ _ => hFnn g g'))
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
                (fun g _ _ => sum_nonneg (fun g' _ => hFnn g g'))
    _ = Lam ℓ ρ k := rfl

/-- **Theorem 1(iii), normalised**: `ρ^{2ℓ}·3^k·Coll3_{ℓ,k} ≤ M_ℓ(ρ)^{2k}·L_k(ρ)`
(`0 < ρ ≤ 1`, `ℓ ≥ 1`). -/
theorem coll3_le_Lnorm (ℓ k : ℕ) (hℓ : 1 ≤ ℓ) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) :
    ρ ^ (2 * ℓ) * 3 ^ k * (Coll3 k (V ℓ k) : ℝ) ≤ Mass ℓ ρ ^ (2 * k) * Lnorm ℓ ρ k := by
  have hM := Mass_pos hℓ h0
  have := coll3_le_Lam ℓ k h0.le h1
  unfold Lnorm
  rw [mul_div_cancel₀ _ (by positivity)]
  nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]

/-- The truncated mass is at most the full mass `ρ/(1−ρ)`. -/
theorem Mass_le (A : ℕ) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : Mass A ρ ≤ ρ / (1 - ρ) := by
  unfold Mass
  have hg := geom_sum_eq h1.ne A
  rw [le_div_iff₀ (by linarith)]
  have : ∑ a ∈ range A, ρ ^ (a + 1) = ρ * ∑ a ∈ range A, ρ ^ a := by
    rw [mul_sum]; simp_rw [pow_succ]; refine sum_congr rfl (fun _ _ => ?_); ring
  rw [this, hg]
  have hA : 0 ≤ ρ ^ A := pow_nonneg h0 A
  have : (ρ ^ A - 1) / (ρ - 1) * (1 - ρ) = 1 - ρ ^ A := by
    field_simp [sub_ne_zero.mpr h1.ne]; ring
  nlinarith [this]

end CollatzConjecture.Ledger.CoalescenceRecursion
