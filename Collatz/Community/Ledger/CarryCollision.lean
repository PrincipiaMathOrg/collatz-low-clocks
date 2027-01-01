import Mathlib

/-!
# Carry lemma and sharp pigeonhole for H2 collisions (breakout-collision §2, Prop 3.1)

Digits `a : ℕ → ℤ`. The integer partial sums and the rational carries are
`S a u = Σ_{v ≤ u} a v · 3^v · 2^(u−v)` and `B_{−1} = 0`, `B_u = (2 B_{u−1} + a_u) / 3`.

* `B_eq`: `3^(u+1) · B_u = S_u` exactly.
* `carry_lemma` (breakout-collision §2, carry lemma, at level `j+1`):
  every carry `B_0, …, B_j` is an integer iff `3^(j+1) ∣ S_j`.
* `carry_lemma_sum`: the same with `S_j` written as the sum.
* `carry_lemma_zmod`: in `ZMod (3^(j+1))`, with `t` any inverse of `2`,
  `Σ_{u ≤ j} a_u (3t)^u = 0` (that is `f(3/2) ≡ 0`) iff every carry is an integer.
* `card_le_of_modEq`: a set of integers in `[lo, hi]` that are pairwise congruent mod `M > 0`
  has at most `(hi − lo)/M + 1` points.
* `card_le_window` (Prop 3.1, abstract): points of `[L·2^k, L·3^k]`, `L ≥ 1`,
  pairwise congruent mod `3^(k+1)`, number at most `(L+2)/3 = ⌈L/3⌉`.
* `fibre_card_le` : for `W` injective on `T` with values in that window, every class
  mod `3^(k+1)` has at most `⌈L/3⌉` preimages. With `L = 2^e − 1` and the note's `k−1` as `k`
  this is `N_{k,e}(y) ≤ ⌈(2^e − 1)/3⌉`.

Not formalised: the definition of `W(τ)` for excess-unit multisets, its injectivity, the
transducer, and the closed form `E_{k,2} = 3k² − 3k + 6`. Together with
`EnergyCollisionIdentity.energy_zmod_three_count` (`E = 9·Coll_k − 3·Coll_{k−1}`), the bound
here gives `Coll_k ≤ ⌈L/3⌉ · #T` once the excess-unit map is supplied.
-/

namespace CollatzConjecture.CarryCollision

open Finset

/-- `S a u = Σ_{v ≤ u} a v · 3^v · 2^(u−v)`, by its recursion. -/
def S (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => a 0
  | u + 1 => 2 * S a u + 3 ^ (u + 1) * a (u + 1)

/-- The carries: `B_0 = a_0/3`, `B_{u+1} = (2 B_u + a_{u+1})/3` (i.e. `B_{−1} = 0`). -/
def B (a : ℕ → ℤ) : ℕ → ℚ
  | 0 => (a 0 : ℚ) / 3
  | u + 1 => (2 * B a u + a (u + 1)) / 3

theorem carry_rec (a : ℕ → ℤ) (u : ℕ) : 3 * B a (u + 1) = 2 * B a u + a (u + 1) := by
  simp only [B]; ring

theorem S_eq_sum (a : ℕ → ℤ) (u : ℕ) :
    S a u = ∑ v ∈ range (u + 1), a v * 3 ^ v * 2 ^ (u - v) := by
  induction u with
  | zero => simp [S]
  | succ u ih =>
    rw [S, ih, sum_range_succ _ (u + 1), mul_sum]
    congr 1
    · apply sum_congr rfl
      intro v hv
      have hv : v ≤ u := Nat.lt_succ_iff.mp (mem_range.mp hv)
      rw [show u + 1 - v = (u - v) + 1 by omega, pow_succ]; ring
    · simp; ring

theorem B_eq (a : ℕ → ℤ) (u : ℕ) : (3 : ℚ) ^ (u + 1) * B a u = S a u := by
  induction u with
  | zero => simp [B, S]; ring
  | succ u ih =>
    simp only [B, S]; push_cast; rw [← ih]; ring

/-- Later digits only change `S` by multiples of `3^(u+1)`. -/
theorem S_sub_dvd (a : ℕ → ℤ) {u w : ℕ} (h : u ≤ w) :
    (3 : ℤ) ^ (u + 1) ∣ S a w - 2 ^ (w - u) * S a u := by
  induction w, h using Nat.le_induction with
  | base => simp
  | succ w hw ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨2 * c + 3 ^ (w - u) * a (w + 1), ?_⟩
    have e1 : w + 1 - u = (w - u) + 1 := by omega
    have e2 : (3 : ℤ) ^ (w + 1) = 3 ^ (u + 1) * 3 ^ (w - u) := by
      rw [← pow_add]; congr 1; omega
    rw [S, e1, e2, pow_succ (2 : ℤ) (w - u)]
    linear_combination 2 * hc

theorem isInt_B_iff (a : ℕ → ℤ) (u : ℕ) :
    (∃ z : ℤ, B a u = z) ↔ (3 : ℤ) ^ (u + 1) ∣ S a u := by
  have h3 : (3 : ℚ) ^ (u + 1) ≠ 0 := by positivity
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have := B_eq a u
    rw [hz] at this
    exact_mod_cast this.symm
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have := B_eq a u
    rw [hz] at this
    push_cast at this
    exact mul_left_cancel₀ h3 this

theorem coprime_three_pow_two_pow (m n : ℕ) : IsCoprime ((3 : ℤ) ^ m) ((2 : ℤ) ^ n) :=
  IsCoprime.pow (⟨1, -1, by norm_num⟩ : IsCoprime (3 : ℤ) 2)

/-- **Carry lemma.** All carries `B_0, …, B_j` are integers iff `3^(j+1) ∣ S_j`. -/
theorem carry_lemma (a : ℕ → ℤ) (j : ℕ) :
    (∀ u ≤ j, ∃ z : ℤ, B a u = z) ↔ (3 : ℤ) ^ (j + 1) ∣ S a j := by
  constructor
  · intro h; exact (isInt_B_iff a j).mp (h j le_rfl)
  · intro h u hu
    rw [isInt_B_iff]
    have h1 : (3 : ℤ) ^ (u + 1) ∣ S a j :=
      (pow_dvd_pow 3 (by omega)).trans h
    have h2 : (3 : ℤ) ^ (u + 1) ∣ 2 ^ (j - u) * S a u := by
      have := S_sub_dvd a hu
      have h3 := dvd_sub h1 this
      simpa using h3
    exact (coprime_three_pow_two_pow (u + 1) (j - u)).dvd_of_dvd_mul_left h2

theorem carry_lemma_sum (a : ℕ → ℤ) (j : ℕ) :
    (∀ u ≤ j, ∃ z : ℤ, B a u = z) ↔
      (3 : ℤ) ^ (j + 1) ∣ ∑ v ∈ range (j + 1), a v * 3 ^ v * 2 ^ (j - v) := by
  rw [carry_lemma, S_eq_sum]

/-- **Carry lemma, `ZMod` form.** With `t = 2⁻¹` in `ZMod (3^(j+1))`,
`f(3/2) = Σ_{u ≤ j} a_u (3t)^u` vanishes iff every carry `B_0, …, B_j` is an integer. -/
theorem carry_lemma_zmod (a : ℕ → ℤ) (j : ℕ) (t : ZMod (3 ^ (j + 1)))
    (ht : (2 : ZMod (3 ^ (j + 1))) * t = 1) :
    (∑ u ∈ range (j + 1), (a u : ZMod (3 ^ (j + 1))) * (3 * t) ^ u = 0) ↔
      ∀ u ≤ j, ∃ z : ℤ, B a u = z := by
  have hd : ((S a j : ℤ) : ZMod (3 ^ (j + 1))) = 0 ↔ (3 : ℤ) ^ (j + 1) ∣ S a j := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  rw [carry_lemma, ← hd, S_eq_sum]
  push_cast
  have hu : IsUnit ((2 : ZMod (3 ^ (j + 1))) ^ j) := (IsUnit.of_mul_eq_one _ ht).pow j
  have key : (2 : ZMod (3 ^ (j + 1))) ^ j *
      ∑ u ∈ range (j + 1), (a u : ZMod (3 ^ (j + 1))) * (3 * t) ^ u =
      ∑ v ∈ range (j + 1), (a v : ZMod (3 ^ (j + 1))) * 3 ^ v * 2 ^ (j - v) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v hv
    have hv : v ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hv)
    have : (2 : ZMod (3 ^ (j + 1))) ^ j = 2 ^ (j - v) * 2 ^ v := by
      rw [← pow_add]; congr 1; omega
    rw [this, mul_pow, show (2 : ZMod (3 ^ (j + 1))) ^ (j - v) * 2 ^ v *
        ((a v : ZMod _) * (3 ^ v * t ^ v)) = (a v : ZMod _) * 3 ^ v * 2 ^ (j - v) * (2 * t) ^ v
        by ring, ht, one_pow, mul_one]
  rw [← key]
  exact ⟨fun h => by rw [h, mul_zero], fun h => (hu.mul_right_eq_zero).mp h⟩

/-- Pairwise congruent integers in `[lo, hi]` number at most `(hi − lo)/M + 1`. -/
theorem card_le_of_modEq {M : ℤ} (hM : 0 < M) (s : Finset ℤ) (lo hi : ℤ)
    (hs : ∀ x ∈ s, lo ≤ x ∧ x ≤ hi) (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [ZMOD M]) :
    s.card ≤ ((hi - lo) / M + 1).toNat := by
  have hinj : Set.InjOn (fun x : ℤ => (x - lo) / M) s := by
    intro x hx y hy hxy
    simp only at hxy
    have hm : (x - lo) % M = (y - lo) % M := Int.ModEq.sub_right lo (hc x hx y hy)
    have ex := Int.mul_ediv_add_emod (x - lo) M
    have ey := Int.mul_ediv_add_emod (y - lo) M
    rw [hxy, hm] at ex
    linarith
  have hsub : s.image (fun x : ℤ => (x - lo) / M) ⊆ Icc 0 ((hi - lo) / M) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨h1, h2⟩ := hs x hx
    exact mem_Icc.mpr ⟨Int.ediv_nonneg (by linarith) hM.le,
      Int.ediv_le_ediv hM (by linarith)⟩
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Int.card_Icc, sub_zero] at this
  exact this

/-- **Prop 3.1, abstract.** Points of `[L·2^k, L·3^k]` (`L ≥ 1`) pairwise congruent
mod `3^(k+1)` number at most `(L+2)/3 = ⌈L/3⌉`. -/
theorem card_le_window {L : ℤ} (hL : 1 ≤ L) (k : ℕ) (s : Finset ℤ)
    (hs : ∀ x ∈ s, L * 2 ^ k ≤ x ∧ x ≤ L * 3 ^ k)
    (hc : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [ZMOD 3 ^ (k + 1)]) :
    (s.card : ℤ) ≤ (L + 2) / 3 := by
  have h3k : (0 : ℤ) < 3 ^ k := by positivity
  have h2k : (0 : ℤ) < 2 ^ k := by positivity
  have hM : (0 : ℤ) < 3 ^ (k + 1) := by positivity
  have hcard := card_le_of_modEq hM s _ _ hs hc
  set q := (L * 3 ^ k - L * 2 ^ k) / 3 ^ (k + 1) with hq
  have h23 : (2 : ℤ) ^ k ≤ 3 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hq0 : 0 ≤ q := Int.ediv_nonneg (by nlinarith) hM.le
  have hqm : q * 3 ^ (k + 1) ≤ L * 3 ^ k - L * 2 ^ k := Int.ediv_mul_le _ hM.ne'
  have hlt : (3 * q) * 3 ^ k < L * 3 ^ k := by
    rw [pow_succ] at hqm; nlinarith
  have h3q : 3 * q < L := lt_of_mul_lt_mul_right hlt h3k.le
  have hc' : (s.card : ℤ) ≤ q + 1 := by
    have := Int.toNat_of_nonneg (show 0 ≤ q + 1 by linarith)
    calc (s.card : ℤ) ≤ ((q + 1).toNat : ℤ) := by exact_mod_cast hcard
      _ = q + 1 := this
  have : q + 1 ≤ (L + 2) / 3 := (Int.le_ediv_iff_mul_le (by norm_num)).mpr (by linarith)
  linarith

/-- **Fibre bound.** If `W` is injective on `T` with values in `[L·2^k, L·3^k]`, every class
mod `3^(k+1)` has at most `⌈L/3⌉` preimages in `T`. (`N_{k,e}(y) ≤ ⌈(2^e−1)/3⌉` with
`L = 2^e − 1`.) -/
theorem fibre_card_le {ι : Type*} [DecidableEq ι] {L : ℤ} (hL : 1 ≤ L) (k : ℕ)
    (T : Finset ι) (W : ι → ℤ) (hW : Set.InjOn W T)
    (hr : ∀ t ∈ T, L * 2 ^ k ≤ W t ∧ W t ≤ L * 3 ^ k) (y : ℤ) :
    ((T.filter (fun t => W t ≡ y [ZMOD 3 ^ (k + 1)])).card : ℤ) ≤ (L + 2) / 3 := by
  set F := T.filter (fun t => W t ≡ y [ZMOD 3 ^ (k + 1)])
  have hinj : Set.InjOn W F := hW.mono (fun t ht => (mem_filter.mp ht).1)
  rw [← card_image_of_injOn hinj]
  apply card_le_window hL k
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    exact hr t (mem_filter.mp ht).1
  · intro x hx z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨t', ht', rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp ht).2.trans (mem_filter.mp ht').2.symm

end CollatzConjecture.CarryCollision
