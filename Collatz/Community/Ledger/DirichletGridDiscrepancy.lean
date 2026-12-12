import Mathlib

/-! # Dirichlet-grid discrepancy bound for rotations (generic)

(n-d6da3a4496, long clocks; part lean-6e5e4f3ef793.)

For real `α, θ`, naturals `1 ≤ q ≤ Q`, an integer `p` coprime to `q` with
`|α - p/q| ≤ 1/(qQ)`, and `J` intervals `[a_i, b_i)` with `a_i ≤ b_i` and total length
`v = ∑ (b_i - a_i)`:
`#{t < N : fract(θ + tα) ∈ ⋃ [a_i,b_i)} ≤ N (v + 2J/Q + 2J/q) + q`.

Proof: in a block of `q` consecutive times the points are the grid `θ' + s p/q` moved by
at most `1/Q`, and `s ↦ s p - q⌊·⌋` is injective, so each interval receives at most
`q(b - a + 2/Q) + 1` of them; summing over intervals and blocks gives the bound. -/

namespace CollatzConjecture.DirichletGridDiscrepancy

open Finset

private theorem small_shift {α : ℝ} {p : ℤ} {q Q : ℕ} (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (happ : |α - p/q| ≤ 1/(q*Q)) {s : ℕ} (hs : s < q) : |(s:ℝ)*(α - p/q)| ≤ 1/Q := by
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq0 : (q:ℝ) ≠ 0 := hqpos.ne'
  have hQ0 : (Q:ℝ) ≠ 0 := hQpos.ne'
  have hsq : (s:ℝ) ≤ q := by exact_mod_cast hs.le
  rw [abs_mul, Nat.abs_cast]
  calc (s:ℝ) * |α - p/q| ≤ q * (1/(q*Q)) :=
        mul_le_mul hsq happ (abs_nonneg _) hqpos.le
    _ = 1/Q := by field_simp

private theorem icc_card {A B : ℝ} (h : A ≤ B) :
    ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) ≤ B - A + 1 := by
  rw [Int.card_Icc]
  by_cases h0 : ⌊B⌋ + 1 - ⌈A⌉ ≤ 0
  · rw [Int.toNat_of_nonpos h0]
    push_cast
    linarith
  · have e : (((⌊B⌋ + 1 - ⌈A⌉).toNat : ℕ) : ℝ) = ((⌊B⌋ + 1 - ⌈A⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e]
    push_cast
    linarith [Int.floor_le B, Int.le_ceil A]

/-- One block of `q` consecutive times and one interval `[a,b)`. -/
theorem block_interval {α θ : ℝ} {p : ℤ} {q Q : ℕ} (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (hcop : IsCoprime p (q:ℤ)) (happ : |α - p/q| ≤ 1/(q*Q)) (t0 : ℕ) {a b : ℝ}
    (hab : a ≤ b) :
    (((range q).filter (fun s => a ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < b)).card : ℝ) ≤ q*(b - a + 2/Q) + 1 := by
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hQpos : (0:ℝ) < Q := by exact_mod_cast hQ
  have hq0 : (q:ℝ) ≠ 0 := hqpos.ne'
  have hqq : (q:ℝ) * (p/q) = p := by field_simp
  have hQinv : (0:ℝ) ≤ 1/Q := by positivity
  set A : ℝ := q*(a - 1/Q - (θ + t0*α)) with hA
  set B : ℝ := q*(b + 1/Q - (θ + t0*α)) with hB
  have hAB : A ≤ B := by
    rw [hA, hB]
    exact mul_le_mul_of_nonneg_left (by linarith) hqpos.le
  have hmaps : ∀ s ∈ (range q).filter (fun s => a ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
      Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < b),
      (s:ℤ)*p - (q:ℤ)*⌊θ + ((t0 + s : ℕ) : ℝ)*α⌋ ∈ Finset.Icc ⌈A⌉ ⌊B⌋ := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hsq, hlo, hhi⟩ := hs
    have hsh := small_shift hq hQ happ hsq
    rw [abs_le] at hsh
    have hf : (((s:ℤ)*p - (q:ℤ)*⌊θ + ((t0 + s : ℕ) : ℝ)*α⌋ : ℤ) : ℝ) =
        q*(Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) - s*(α - p/q)) - q*(θ + t0*α) := by
      unfold Int.fract
      push_cast
      linear_combination (-(s:ℝ)) * hqq
    refine Finset.mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
    · rw [hf, hA]
      have := mul_le_mul_of_nonneg_left
        (show a - 1/Q ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) - s*(α - p/q) by linarith)
        hqpos.le
      linarith
    · rw [hf, hB]
      have := mul_le_mul_of_nonneg_left
        (show Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) - s*(α - p/q) ≤ b + 1/Q by linarith)
        hqpos.le
      linarith
  have hinj : Set.InjOn (fun s : ℕ => (s:ℤ)*p - (q:ℤ)*⌊θ + ((t0 + s : ℕ) : ℝ)*α⌋)
      ((range q).filter (fun s => a ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < b) : Finset ℕ) := by
    intro s1 hs1 s2 hs2 heq
    have h1 : s1 < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).1
    have h2 : s2 < q := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).1
    try simp only at heq
    have hdvd : (q:ℤ) ∣ p * ((s1:ℤ) - s2) :=
      ⟨⌊θ + ((t0 + s1 : ℕ) : ℝ)*α⌋ - ⌊θ + ((t0 + s2 : ℕ) : ℝ)*α⌋, by linear_combination heq⟩
    obtain ⟨c, hc⟩ := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hq' : (0:ℤ) ≤ q := by positivity
    rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
    · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) hq'
      omega
    · rw [hc0, mul_zero] at hc
      omega
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) hq'
      omega
  have hcard := Finset.card_le_card_of_injOn _ (fun s hs => hmaps s hs) hinj
  calc _ ≤ ((Finset.Icc ⌈A⌉ ⌊B⌋).card : ℝ) := by exact_mod_cast hcard
    _ ≤ B - A + 1 := icc_card hAB
    _ = q*(b - a + 2/Q) + 1 := by rw [hA, hB]; ring

/-- One block of `q` consecutive times and the whole union of `J` intervals. -/
theorem block_union {α θ : ℝ} {p : ℤ} {q Q J : ℕ} (hq : 1 ≤ q) (hQ : 1 ≤ Q)
    (hcop : IsCoprime p (q:ℤ)) (happ : |α - p/q| ≤ 1/(q*Q))
    (I : Fin J → ℝ × ℝ) (hI : ∀ i, (I i).1 ≤ (I i).2) (t0 : ℕ) :
    (((range q).filter (fun s => ∃ i, (I i).1 ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) ≤
      q*((∑ i, ((I i).2 - (I i).1)) + 2*J/Q) + J := by
  have hsub : (range q).filter (fun s => ∃ i, (I i).1 ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < (I i).2) ⊆
      Finset.univ.biUnion (fun i => (range q).filter (fun s =>
        (I i).1 ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < (I i).2)) := by
    intro s hs
    rw [Finset.mem_filter] at hs
    obtain ⟨hr, i, hi⟩ := hs
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hr, hi⟩⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin J)),
      (q:ℝ)*((I i).2 - (I i).1 + 2/Q) + 1 = q*((I i).2 - (I i).1) + (q*(2/Q) + 1) := by
    intro i _
    ring
  calc _ ≤ ((Finset.univ.biUnion (fun i => (range q).filter (fun s =>
        (I i).1 ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < (I i).2))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ i, (((range q).filter (fun s =>
        (I i).1 ≤ Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t0 + s : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ i, ((q:ℝ)*((I i).2 - (I i).1 + 2/Q) + 1) :=
        Finset.sum_le_sum (fun i _ => block_interval hq hQ hcop happ t0 (hI i))
    _ = q*((∑ i, ((I i).2 - (I i).1)) + 2*J/Q) + J := by
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **The discrepancy bound.** -/
theorem discrepancy {α θ : ℝ} {p : ℤ} {q Q J : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ Q)
    (hcop : IsCoprime p (q:ℤ)) (happ : |α - p/q| ≤ 1/(q*Q))
    (I : Fin J → ℝ × ℝ) (hI : ∀ i, (I i).1 ≤ (I i).2) (N : ℕ) :
    (((range N).filter (fun t => ∃ i, (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) ≤
      N*((∑ i, ((I i).2 - (I i).1)) + 2*J/Q + 2*J/q) + q := by
  have hQ : 1 ≤ Q := le_trans hq hqQ
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  have hq0 : (q:ℝ) ≠ 0 := hqpos.ne'
  have hV : 0 ≤ ∑ i, ((I i).2 - (I i).1) :=
    Finset.sum_nonneg (fun i _ => sub_nonneg.mpr (hI i))
  set X : ℝ := q*((∑ i, ((I i).2 - (I i).1)) + 2*J/Q) + J with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    exact add_nonneg (mul_nonneg hqpos.le (add_nonneg hV (by positivity))) (Nat.cast_nonneg J)
  have main : ∀ N : ℕ, (q:ℝ) * (((range N).filter (fun t => ∃ i,
      (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
        Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) ≤ N*X + q*q := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      by_cases hN : N < q
      · have hc : ((range N).filter (fun t => ∃ i,
            (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
            Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card ≤ q := by
          calc _ ≤ (range N).card := Finset.card_filter_le _ _
            _ = N := Finset.card_range N
            _ ≤ q := hN.le
        have hc' : (((range N).filter (fun t => ∃ i,
            (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
            Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) ≤ q := by exact_mod_cast hc
        have := mul_le_mul_of_nonneg_left hc' hqpos.le
        have : (0:ℝ) ≤ N*X := mul_nonneg (Nat.cast_nonneg N) hX0
        linarith
      · obtain ⟨M, rfl⟩ : ∃ M, N = M + q := ⟨N - q, by omega⟩
        have hsplit : (range (M + q)).filter (fun t => ∃ i,
              (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2) ⊆
            (range M).filter (fun t => ∃ i,
              (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2) ∪
            ((range q).filter (fun s => ∃ i, (I i).1 ≤ Int.fract (θ + ((M + s : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((M + s : ℕ) : ℝ)*α) < (I i).2)).image (fun s => M + s) := by
          intro t ht
          rw [Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_union]
          by_cases htM : t < M
          · left
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htM, ht.2⟩
          · right
            have e : M + (t - M) = t := by omega
            refine Finset.mem_image.mpr ⟨t - M, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), ?_⟩, e⟩
            simp only [e]
            exact ht.2
        have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
        have himg := Finset.card_image_le (s := (range q).filter (fun s => ∃ i,
          (I i).1 ≤ Int.fract (θ + ((M + s : ℕ) : ℝ)*α) ∧
          Int.fract (θ + ((M + s : ℕ) : ℝ)*α) < (I i).2)) (f := fun s => M + s)
        have hb := block_union (θ := θ) hq hQ hcop happ I hI M
        have hih := ih M (by omega)
        have hsum : (((range (M + q)).filter (fun t => ∃ i,
              (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) ≤
            (((range M).filter (fun t => ∃ i,
              (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) + X := by
          have h1 : (((range (M + q)).filter (fun t => ∃ i,
              (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) ≤
            (((range M).filter (fun t => ∃ i,
              (I i).1 ≤ Int.fract (θ + ((t : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((t : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) +
            (((range q).filter (fun s => ∃ i, (I i).1 ≤ Int.fract (θ + ((M + s : ℕ) : ℝ)*α) ∧
              Int.fract (θ + ((M + s : ℕ) : ℝ)*α) < (I i).2)).card : ℝ) := by
            exact_mod_cast hcard.trans (Nat.add_le_add_left himg _)
          rw [hX]
          linarith
        have := mul_le_mul_of_nonneg_left hsum hqpos.le
        push_cast
        linarith
  have key := main N
  refine le_of_mul_le_mul_left ?_ hqpos
  have hqq : (q:ℝ) * (2*J/q) = 2*J := by field_simp
  have e : (q:ℝ)*(N*((∑ i, ((I i).2 - (I i).1)) + 2*J/Q + 2*J/q) + q) =
      q*N*((∑ i, ((I i).2 - (I i).1)) + 2*J/Q) + N*(q*(2*J/q)) + q*q := by ring
  rw [e, hqq]
  have hNJ : (0:ℝ) ≤ N*J := by positivity
  rw [hX] at key
  linarith

#print axioms block_interval
#print axioms block_union
#print axioms discrepancy
end CollatzConjecture.DirichletGridDiscrepancy
