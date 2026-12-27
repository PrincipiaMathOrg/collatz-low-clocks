import Mathlib
import Collatz.Community.Ledger.NinefoldOrder

/-!
# Two cycles in one ninefold interval have proportional `(K, S)`

Rossi, part 34 §1 (n-bbcd8f9aa0). Let `A`, `B` be finite sets of odd naturals, each closed under
an odd successor `f` with `3z+1 = 2^(e z) f z`, `f` injective on `A ∪ B`, and all elements in
`[a, 9a]`. Then `S_A K_B = S_B K_A`, where `K = card` and `S = Σ e`.

The proof: `g(u,v) = ⌊log₂(u/v)⌋` is unchanged by `(u,v) ↦ (3u+1, 3v+1)` on `A ∪ B`
(`NinefoldOrder.order_mono`); writing `3x+1 = 2^(e x) f x` and summing over `A × B`, the
permutation `f` cancels the `g` terms and leaves `K_B S_A - K_A S_B = 0`.
-/

namespace CollatzConjecture.NinefoldSlope

open Finset NinefoldOrder

/-- `⌊log₂ (u / v)⌋`. -/
noncomputable def g (u v : ℕ) : ℤ := Int.log 2 ((u : ℚ) / v)

theorem two_zpow_le_iff {p q x y : ℕ} (hy : 0 < y) :
    (2 : ℚ) ^ ((p : ℤ) - q) ≤ (x : ℚ) / y ↔ 2 ^ p * y ≤ 2 ^ q * x := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast,
    div_le_div_iff₀ (by positivity) (by exact_mod_cast hy)]
  constructor
  · intro h
    have h' : ((2 ^ p * y : ℕ) : ℚ) ≤ ((2 ^ q * x : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h'
  · intro h
    have : ((2 ^ p * y : ℕ) : ℚ) ≤ ((2 ^ q * x : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at this; linarith

theorem log_eq_of_iff {X Y : ℚ} (hX : 0 < X) (hY : 0 < Y)
    (h : ∀ j : ℤ, (2 : ℚ) ^ j ≤ X ↔ (2 : ℚ) ^ j ≤ Y) : Int.log 2 X = Int.log 2 Y := by
  have hX' := fun j : ℤ => Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) (x := j) hX
  have hY' := fun j : ℤ => Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) (x := j) hY
  push_cast at hX' hY'
  apply le_antisymm
  · exact (hY' _).1 ((h _).1 ((hX' _).2 le_rfl))
  · exact (hX' _).1 ((h _).2 ((hY' _).2 le_rfl))

theorem log_two_pow_mul (a : ℕ) {r : ℚ} (hr : 0 < r) :
    Int.log 2 ((2 : ℚ) ^ a * r) = a + Int.log 2 r := by
  have h1 := fun j : ℤ => Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) (x := j)
    (show 0 < (2 : ℚ) ^ a * r by positivity)
  have h2 := fun j : ℤ => Int.zpow_le_iff_le_log (R := ℚ) (b := 2) (by norm_num) (x := j) hr
  push_cast at h1 h2
  have key : ∀ j : ℤ, j ≤ Int.log 2 ((2 : ℚ) ^ a * r) ↔ j ≤ a + Int.log 2 r := by
    intro j
    rw [← h1 j, show j ≤ (a : ℤ) + Int.log 2 r ↔ j - a ≤ Int.log 2 r by omega, ← h2 (j - a),
      zpow_sub₀ (by norm_num), zpow_natCast, div_le_iff₀ (by positivity), mul_comm]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-- `g` is invariant under the step. -/
theorem g_step {O : Set ℕ} {a : ℕ} {f : ℕ → ℕ}
    (hO : ∀ z ∈ O, z % 2 = 1 ∧ a ≤ z ∧ z ≤ 9 * a)
    (hf : ∀ z ∈ O, f z ∈ O ∧ ∃ e, 3 * z + 1 = 2 ^ e * f z)
    (hinj : ∀ z ∈ O, ∀ w ∈ O, f z = f w → z = w)
    {x y : ℕ} (hx : x ∈ O) (hy : y ∈ O) : g (3 * x + 1) (3 * y + 1) = g x y := by
  have hx0 : 0 < x := by have := (hO x hx).1; omega
  have hy0 : 0 < y := by have := (hO y hy).1; omega
  -- natural-number form of the comparison
  have hnat : ∀ p q : ℕ, 2 ^ p * y ≤ 2 ^ q * x ↔ 2 ^ p * (3 * y + 1) ≤ 2 ^ q * (3 * x + 1) := by
    intro p q
    constructor
    · intro h
      rcases h.lt_or_eq with hlt | heq
      · exact (order_mono hO hf hinj hy hx hlt).le
      · have hxy : y = x := odd_part_unique (hO y hy).1 (hO x hx).1 heq
        subst hxy
        have : 2 ^ p = 2 ^ q := Nat.eq_of_mul_eq_mul_right hy0 heq
        rw [this]
    · intro h
      by_contra hc
      push Not at hc
      have := order_mono hO hf hinj hx hy hc
      omega
  unfold g
  apply log_eq_of_iff (by positivity) (by positivity)
  intro j
  have hj : j = ((j.toNat : ℕ) : ℤ) - (((-j).toNat : ℕ) : ℤ) := by omega
  rw [hj, two_zpow_le_iff hy0, two_zpow_le_iff (by omega : 0 < 3 * y + 1)]
  push_cast
  exact (hnat _ _).symm

theorem g_pow {a b u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    g (2 ^ a * u) (2 ^ b * v) = ((a : ℤ) - b) + g u v := by
  unfold g
  have e1 : ((2 ^ a * u : ℕ) : ℚ) / ((2 ^ b * v : ℕ) : ℚ)
      = (2 : ℚ) ^ a * (((u : ℚ) / v) / 2 ^ b) := by push_cast; field_simp
  have hr : 0 < ((u : ℚ) / v) / 2 ^ b := by positivity
  rw [e1, log_two_pow_mul a hr]
  have e2 : ((u : ℚ) / v) = (2 : ℚ) ^ b * (((u : ℚ) / v) / 2 ^ b) := by field_simp
  have := log_two_pow_mul b hr
  rw [← e2] at this
  linarith

theorem image_eq {A : Finset ℕ} {f : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (hinj : Set.InjOn f A) : A.image f = A :=
  eq_of_subset_of_card_le (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz; exact hA x hx)
    (by rw [card_image_of_injOn hinj])

/-- **Proportional `(K, S)` on a common ninefold interval** (Rossi, part 34 §1). -/
theorem slope_eq {A B : Finset ℕ} {a : ℕ} {f e : ℕ → ℕ}
    (hO : ∀ z ∈ A ∪ B, z % 2 = 1 ∧ a ≤ z ∧ z ≤ 9 * a)
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (hinj : ∀ z ∈ A ∪ B, ∀ w ∈ A ∪ B, f z = f w → z = w) :
    (∑ x ∈ A, e x) * B.card = (∑ y ∈ B, e y) * A.card := by
  set O : Set ℕ := ↑(A ∪ B) with hOd
  have hO' : ∀ z ∈ O, z % 2 = 1 ∧ a ≤ z ∧ z ≤ 9 * a := fun z hz => hO z hz
  have hf' : ∀ z ∈ O, f z ∈ O ∧ ∃ k, 3 * z + 1 = 2 ^ k * f z := by
    intro z hz
    have hz' : z ∈ A ∪ B := hz
    refine ⟨?_, e z, he z hz'⟩
    show f z ∈ A ∪ B
    rcases mem_union.1 hz' with h | h
    · exact mem_union_left _ (hA z h)
    · exact mem_union_right _ (hB z h)
  have hinj' : ∀ z ∈ O, ∀ w ∈ O, f z = f w → z = w := fun z hz w hw => hinj z hz w hw
  have pos : ∀ z ∈ A ∪ B, 0 < f z := by
    intro z hz
    rcases Nat.eq_zero_or_pos (f z) with h | h
    · have := he z hz; rw [h] at this; omega
    · exact h
  -- per pair: g x y = (e x - e y) + g (f x) (f y)
  have pair : ∀ x ∈ A, ∀ y ∈ B, g x y = ((e x : ℤ) - e y) + g (f x) (f y) := by
    intro x hx y hy
    have hx' : x ∈ A ∪ B := mem_union_left _ hx
    have hy' : y ∈ A ∪ B := mem_union_right _ hy
    rw [← g_step hO' hf' hinj' (show x ∈ O from hx') (show y ∈ O from hy'), he x hx', he y hy',
      g_pow (pos x hx') (pos y hy')]
  have injA : Set.InjOn f A := fun z hz w hw h =>
    hinj z (mem_union_left _ hz) w (mem_union_left _ hw) h
  have injB : Set.InjOn f B := fun z hz w hw h =>
    hinj z (mem_union_right _ hz) w (mem_union_right _ hw) h
  -- the permutation leaves the double sum of `g` unchanged
  have perm : ∑ x ∈ A, ∑ y ∈ B, g (f x) (f y) = ∑ x ∈ A, ∑ y ∈ B, g x y := by
    have h1 : ∀ x, ∑ y ∈ B, g x (f y) = ∑ y ∈ B, g x y := by
      intro x
      rw [← sum_image (f := fun y => g x y) (fun y hy w hw h => injB hy hw h), image_eq hB injB]
    calc ∑ x ∈ A, ∑ y ∈ B, g (f x) (f y) = ∑ x ∈ A, ∑ y ∈ B, g (f x) y :=
          sum_congr rfl (fun x _ => h1 (f x))
      _ = ∑ x ∈ A, ∑ y ∈ B, g x y := by
          rw [← sum_image (f := fun x => ∑ y ∈ B, g x y) (fun x hx w hw h => injA hx hw h),
            image_eq hA injA]
  have total : ∑ x ∈ A, ∑ y ∈ B, g x y
      = ∑ x ∈ A, ∑ y ∈ B, (((e x : ℤ) - e y) + g (f x) (f y)) :=
    sum_congr rfl (fun x hx => sum_congr rfl (fun y hy => pair x hx y hy))
  simp only [sum_add_distrib] at total
  rw [perm] at total
  have hz : ∑ x ∈ A, ∑ y ∈ B, ((e x : ℤ) - e y) = 0 := by linarith
  have h3 : ∑ x ∈ A, ∑ y ∈ B, ((e x : ℤ) - e y)
      = ∑ x ∈ A, ((B.card : ℤ) * e x - ∑ y ∈ B, (e y : ℤ)) :=
    sum_congr rfl (fun x _ => by rw [sum_sub_distrib, sum_const, nsmul_eq_mul])
  rw [h3, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hz
  have h4 : ((∑ x ∈ A, e x : ℕ) : ℤ) * B.card = ((∑ y ∈ B, e y : ℕ) : ℤ) * A.card := by
    push_cast; linarith
  exact_mod_cast h4

end CollatzConjecture.NinefoldSlope
