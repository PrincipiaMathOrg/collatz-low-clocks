import Mathlib
import Collatz.Community.Ledger.NinefoldSlope
import Collatz.Community.Ledger.TwoLevelNarrowMin

/-!
# Two cycles with different slopes: the steeper one has a small minimum

Let `A`, `B` be finite sets of positive naturals, each mapped injectively into itself by `f`, with
`3z+1 = 2^(e z) f z` (for example the odd states of two cycles, with `K = card`, `S = Σ e`).
If `S_B / K_B < S_A / K_A` (strictly), every element of `A` is `≥ m` and `B ≠ ∅`, then
`3m < 2 K_A K_B`.

Proof: `2^{S_A} (3m)^{K_A} ≤ (3m+1)^{K_A} 3^{K_A}` (the product identity of `A`), and
`3^{K_B} < 2^{S_B}` (that of `B`). Raising to the powers `K_B`, `K_A` and using
`S_A K_B ≥ S_B K_A + 1` gives `2 (3m)^N < (3m+1)^N` with `N = K_A K_B`, which Bernoulli's bound
`(3m+1)^N (3m-N) ≤ (3m)^{N+1}` rules out when `2N ≤ 3m`.

This is the integer core of Rossi's period count (part 34 §3, n-bbcd8f9aa0), without a height
hypothesis.
-/

namespace CollatzConjecture.SteepCycleMin

open Finset

theorem prod_identity {A : Finset ℕ} {f e : ℕ → ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x) :
    ∏ x ∈ A, (3 * x + 1) = 2 ^ (∑ x ∈ A, e x) * ∏ x ∈ A, x := by
  rw [prod_congr rfl he, prod_mul_distrib, prod_pow_eq_pow_sum]
  congr 1
  rw [← prod_image (f := fun x => x) (fun x hx y hy h => injA hx hy h),
    NinefoldSlope.image_eq hA injA]

theorem upper {A : Finset ℕ} {f e : ℕ → ℕ} {m : ℕ} (hA : ∀ x ∈ A, f x ∈ A)
    (injA : Set.InjOn f A) (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hm : ∀ x ∈ A, m ≤ x) (hpos : ∀ x ∈ A, 0 < x) :
    2 ^ (∑ x ∈ A, e x) * (3 * m) ^ A.card ≤ (3 * m + 1) ^ A.card * 3 ^ A.card := by
  have hP := prod_identity hA injA he
  have hF : (∏ x ∈ A, (3 * x + 1)) * (3 * m) ^ A.card
      ≤ (3 * m + 1) ^ A.card * ∏ x ∈ A, (3 * x) := by
    calc (∏ x ∈ A, (3 * x + 1)) * (3 * m) ^ A.card
        = ∏ x ∈ A, ((3 * x + 1) * (3 * m)) := by
          rw [prod_mul_distrib (f := fun x => 3 * x + 1) (g := fun _ => 3 * m), prod_const]
      _ ≤ ∏ x ∈ A, ((3 * m + 1) * (3 * x)) :=
          prod_le_prod' (fun x hx => by have := hm x hx; nlinarith)
      _ = (3 * m + 1) ^ A.card * ∏ x ∈ A, (3 * x) := by
          rw [prod_mul_distrib (f := fun _ => 3 * m + 1) (g := fun x => 3 * x), prod_const]
  have h3 : ∏ x ∈ A, (3 * x) = 3 ^ A.card * ∏ x ∈ A, x := by
    rw [prod_mul_distrib, prod_const]
  have hPx : 0 < ∏ x ∈ A, x := prod_pos hpos
  rw [hP, h3] at hF
  have : (2 ^ (∑ x ∈ A, e x) * (3 * m) ^ A.card) * ∏ x ∈ A, x
      ≤ ((3 * m + 1) ^ A.card * 3 ^ A.card) * ∏ x ∈ A, x := by
    calc (2 ^ (∑ x ∈ A, e x) * (3 * m) ^ A.card) * ∏ x ∈ A, x
        = 2 ^ (∑ x ∈ A, e x) * (∏ x ∈ A, x) * (3 * m) ^ A.card := by ring
      _ ≤ (3 * m + 1) ^ A.card * (3 ^ A.card * ∏ x ∈ A, x) := hF
      _ = ((3 * m + 1) ^ A.card * 3 ^ A.card) * ∏ x ∈ A, x := by ring
  exact Nat.le_of_mul_le_mul_right this hPx

theorem lower {B : Finset ℕ} {f e : ℕ → ℕ} (hB : ∀ y ∈ B, f y ∈ B)
    (injB : Set.InjOn f B) (he : ∀ y ∈ B, 3 * y + 1 = 2 ^ e y * f y)
    (hpos : ∀ y ∈ B, 0 < y) (hne : B.Nonempty) :
    3 ^ B.card < 2 ^ (∑ y ∈ B, e y) := by
  have hP := prod_identity hB injB he
  have hlt : ∏ y ∈ B, (3 * y) < ∏ y ∈ B, (3 * y + 1) := by
    obtain ⟨y0, hy0⟩ := hne
    rw [← mul_prod_erase B (fun y => 3 * y) hy0, ← mul_prod_erase B (fun y => 3 * y + 1) hy0]
    have hp : 0 < ∏ y ∈ B.erase y0, (3 * y) :=
      prod_pos (fun y hy => by have := hpos y (mem_of_mem_erase hy); omega)
    calc 3 * y0 * ∏ y ∈ B.erase y0, (3 * y) < (3 * y0 + 1) * ∏ y ∈ B.erase y0, (3 * y) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hp
      _ ≤ (3 * y0 + 1) * ∏ y ∈ B.erase y0, (3 * y + 1) :=
          Nat.mul_le_mul_left _ (prod_le_prod' (fun y _ => by omega))
  rw [prod_mul_distrib, prod_const, hP] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **The steeper of two cycles has minimum below `(2/3) K_A K_B`.** -/
theorem steep_min_small {A B : Finset ℕ} {f e : ℕ → ℕ} {m : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (hB : ∀ y ∈ B, f y ∈ B)
    (he : ∀ z ∈ A ∪ B, 3 * z + 1 = 2 ^ e z * f z)
    (injA : Set.InjOn f A) (injB : Set.InjOn f B)
    (hpos : ∀ z ∈ A ∪ B, 0 < z) (hBne : B.Nonempty) (hm : ∀ x ∈ A, m ≤ x)
    (hslope : (∑ y ∈ B, e y) * A.card < (∑ x ∈ A, e x) * B.card) :
    3 * m < 2 * (A.card * B.card) := by
  have hKB : 0 < B.card := card_pos.2 hBne
  have hKA : 0 < A.card := by
    rcases Nat.eq_zero_or_pos A.card with h | h
    · rw [card_eq_zero.1 h] at hslope; simp at hslope
    · exact h
  have hU := upper hA injA (fun x hx => he x (mem_union_left _ hx)) hm
    (fun x hx => hpos x (mem_union_left _ hx))
  have hL := lower hB injB (fun y hy => he y (mem_union_right _ hy))
    (fun y hy => hpos y (mem_union_right _ hy)) hBne
  generalize A.card = KA at hU hslope hKA ⊢
  generalize B.card = KB at hL hslope hKB ⊢
  generalize (∑ x ∈ A, e x) = SA at hU hslope
  generalize (∑ y ∈ B, e y) = SB at hL hslope
  have hU' : 2 ^ (SA * KB) * (3 * m) ^ (KA * KB) ≤ (3 * m + 1) ^ (KA * KB) * 3 ^ (KA * KB) := by
    have := Nat.pow_le_pow_left hU KB
    rwa [mul_pow (2 ^ SA), mul_pow ((3 * m + 1) ^ KA), ← pow_mul, ← pow_mul, ← pow_mul,
      ← pow_mul] at this
  have hL' : 3 ^ (KA * KB) < 2 ^ (SB * KA) := by
    have := Nat.pow_lt_pow_left hL hKA.ne'
    rwa [← pow_mul, ← pow_mul, mul_comm KB KA] at this
  have hNpos : 0 < KA * KB := Nat.mul_pos hKA hKB
  generalize KA * KB = N at hU' hL' hNpos ⊢
  have hS : SB * KA + 1 ≤ SA * KB := hslope
  have h2 : 2 * 3 ^ N < 2 ^ (SA * KB) := by
    calc 2 * 3 ^ N < 2 * 2 ^ (SB * KA) := by omega
      _ = 2 ^ (SB * KA + 1) := by ring
      _ ≤ 2 ^ (SA * KB) := Nat.pow_le_pow_right (by norm_num) hS
  have key : 2 * (3 * m) ^ N < (3 * m + 1) ^ N := by
    have : (2 * (3 * m) ^ N) * 3 ^ N < ((3 * m + 1) ^ N) * 3 ^ N := by
      rcases Nat.eq_zero_or_pos ((3 * m) ^ N) with h0 | h0
      · rw [h0]; simp
      calc (2 * (3 * m) ^ N) * 3 ^ N = (2 * 3 ^ N) * (3 * m) ^ N := by ring
        _ < 2 ^ (SA * KB) * (3 * m) ^ N := Nat.mul_lt_mul_of_pos_right h2 h0
        _ ≤ (3 * m + 1) ^ N * 3 ^ N := hU'
    exact Nat.lt_of_mul_lt_mul_right this
  by_contra hcon
  push Not at hcon
  have hB := TwoLevelNarrowMin.bern m N (by omega)
  have hd : 3 * m ≤ 2 * (3 * m - N) := by omega
  have : 2 * (3 * m) ^ N * (3 * m) < 2 * (3 * m) ^ N * (3 * m) := by
    calc 2 * (3 * m) ^ N * (3 * m) < (3 * m + 1) ^ N * (3 * m) := by
          apply Nat.mul_lt_mul_of_pos_right key; omega
      _ ≤ (3 * m + 1) ^ N * (2 * (3 * m - N)) := Nat.mul_le_mul_left _ hd
      _ = 2 * ((3 * m + 1) ^ N * (3 * m - N)) := by ring
      _ ≤ 2 * (3 * m) ^ (N + 1) := Nat.mul_le_mul_left _ hB
      _ = 2 * (3 * m) ^ N * (3 * m) := by ring
  exact lt_irrefl _ this

end CollatzConjecture.SteepCycleMin
