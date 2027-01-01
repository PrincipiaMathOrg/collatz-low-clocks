import Mathlib

/-!
# Constant term of the Fejér cube: `c₀(G) ≥ 1/(3N) ≥ 1/(32N)`

By `FejerKernelExpansion`, `f = N^{-2} ∑_{a,b<N} e(θ(a-b))`, so `G = f^3` has constant Fourier
coefficient `c₀(G) = N^{-6} · #{(a,b) ∈ [0,N)^3 × [0,N)^3 : a₁+a₂+a₃ = b₁+b₂+b₃}`.
Grouping by the common sum `s < 3N` and Cauchy–Schwarz give `N^6 ≤ 3N · #{…}`, hence
`c₀(G) ≥ 1/(3N) ≥ 1/(32N)` (lean-3e6238a44e65).
-/

namespace CollatzConjecture.FejerCubeConstantTerm


open Finset

/-- Triples in `[0,N)^3`. -/
def A (N : ℕ) : Finset (ℕ × ℕ × ℕ) := range N ×ˢ range N ×ˢ range N

/-- Coordinate sum. -/
def σ (x : ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 + x.2.2

/-- Number of triples with sum `s`. -/
def r (N s : ℕ) : ℕ := ((A N).filter (fun x => σ x = s)).card

/-- Pairs of triples with equal sums. -/
def pairs (N : ℕ) : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (A N ×ˢ A N).filter (fun p => σ p.1 = σ p.2)

theorem mapsTo (N : ℕ) : ∀ x ∈ A N, σ x ∈ range (3 * N) := by
  intro x hx
  simp only [A, mem_product, mem_range] at hx
  simp only [σ, mem_range]
  omega

theorem sum_r (N : ℕ) : ∑ s ∈ range (3 * N), r N s = N ^ 3 := by
  unfold r
  rw [← card_eq_sum_card_fiberwise (mapsTo N)]
  simp [A, card_product]
  ring

theorem card_pairs (N : ℕ) : (pairs N).card = ∑ s ∈ range (3 * N), r N s ^ 2 := by
  rw [card_eq_sum_card_fiberwise (s := pairs N) (f := fun p => σ p.1) (t := range (3 * N))
    (fun p hp => mapsTo N p.1 (mem_product.1 (mem_filter.1 hp).1).1)]
  apply sum_congr rfl
  intro s _
  rw [sq, r, ← card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [pairs, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, hxy⟩, hs⟩
    exact ⟨⟨hx, hs⟩, hy, by rw [← hxy]; exact hs⟩
  · rintro ⟨⟨hx, hs⟩, hy, hs'⟩
    exact ⟨⟨⟨hx, hy⟩, hs.trans hs'.symm⟩, hs⟩

/-- `N^6 ≤ 3N · #{a₁+a₂+a₃ = b₁+b₂+b₃}`. -/
theorem pow_six_le (N : ℕ) : N ^ 6 ≤ 3 * N * (pairs N).card := by
  have cs := sum_mul_sq_le_sq_mul_sq (range (3 * N)) (fun _ => (1 : ℤ)) (fun s => (r N s : ℤ))
  have cs' : (∑ s ∈ range (3 * N), (r N s : ℤ)) ^ 2 ≤
      (3 * N : ℤ) * ∑ s ∈ range (3 * N), (r N s : ℤ) ^ 2 := by simpa using cs
  have hs : (∑ s ∈ range (3 * N), (r N s : ℤ)) = (N : ℤ) ^ 3 := by exact_mod_cast sum_r N
  rw [card_pairs]
  zify
  push_cast
  rw [hs] at cs'
  nlinarith [cs']

/-- `c₀(G) = #{…}/N^6 ≥ 1/(3N) ≥ 1/(32N)`. -/
theorem constant_term_ge {N : ℕ} (hN : 1 ≤ N) :
    1 / (32 * (N : ℝ)) ≤ ((pairs N).card : ℝ) / (N : ℝ) ^ 6 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := pow_six_le N
  have h' : (N : ℝ) ^ 6 ≤ 3 * N * (pairs N).card := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h', pow_pos hN' 6, Nat.cast_nonneg (α := ℝ) (pairs N).card]

end CollatzConjecture.FejerCubeConstantTerm
