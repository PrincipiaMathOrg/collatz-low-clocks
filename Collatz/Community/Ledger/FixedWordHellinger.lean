import Mathlib
import Collatz.Community.Ledger.MismatchCard

/-!
# Fixed-word Hellinger bound, fully explicit

Generic-slope assembly: for a fixed word `w` and `1 / 2 ≤ p ≤ 1`,
the total Hellinger weight over all same-length words `w'` is at
most `R p ^ m * (3 / 2) ^ w.length + (∑ j < m, choose w.length j) *
p ^ w.length`.  The many-mismatch part uses the landed split
(`sqrt_mu_mul`, `R_le_one`) and the explicit pair-mass total bound
`(3 / 2) ^ H` (branch factors `p + 1 / 2` and `3 / 2 - p`, both
`≤ 3 / 2`); note the pair mass over a fixed first component is not
`1`, so the mass-`≤ 1` corollary does not apply here.  The
few-mismatch part is the landed `sum_pairProb_fewMismatch_le`
(`MismatchCard.lean`).  Counting a concrete coupled family and the
valuation bound remain paper-only.
-/

namespace TiltWeight

/-- Pair mass over all same-length second components, explicit bound. -/
theorem sum_pairProb_allWords_le {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (w : List Bool) :
    (∑ w' ∈ allWords w.length, pairProb p w w') ≤
      (3 / 2 : ℝ) ^ w.length := by
  induction w with
  | nil => simp [allWords, pairProb_nil_left]
  | cons a w ih =>
      have hdisj : Disjoint ((allWords w.length).image (List.cons false))
          ((allWords w.length).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro x hx hx'
        obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨v, -, hv⟩ := Finset.mem_image.mp hx'
        simp at hv
      have hbranch : ∀ b : Bool,
          (∑ w' ∈ (allWords w.length).image (List.cons b),
              pairProb p (a :: w) w') =
            (if a = b then (if a then p else 1 - p) else 1 / 2) *
              ∑ u ∈ allWords w.length, pairProb p w u := by
        intro b
        have hinj : Set.InjOn (List.cons b)
            (↑(allWords w.length) : Set (List Bool)) := by
          intro x _ y _ hxy
          exact List.cons.inj hxy |>.2
        rw [Finset.sum_image hinj, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        rw [pairProb_cons_cons]
      have hSnn : 0 ≤ ∑ u ∈ allWords w.length, pairProb p w u :=
        Finset.sum_nonneg fun u _ =>
          pairProb_nonneg (by linarith) hp1 w u
      have hlen : (a :: w).length = w.length + 1 := rfl
      rw [hlen, allWords, Finset.sum_union hdisj, hbranch false,
        hbranch true, pow_succ']
      cases a with
      | false =>
          have hcoeff :
              (if false = false then (if false then p else 1 - p)
                else 1 / 2 : ℝ) +
              (if false = true then (if false then p else 1 - p)
                else 1 / 2 : ℝ) ≤ 3 / 2 := by
            show (1 - p) + 1 / 2 ≤ 3 / 2
            linarith
          calc (if false = false then (if false then p else 1 - p)
                  else 1 / 2 : ℝ) *
                  ∑ u ∈ allWords w.length, pairProb p w u +
                (if false = true then (if false then p else 1 - p)
                  else 1 / 2 : ℝ) *
                  ∑ u ∈ allWords w.length, pairProb p w u
              = ((if false = false then (if false then p else 1 - p)
                    else 1 / 2 : ℝ) +
                  (if false = true then (if false then p else 1 - p)
                    else 1 / 2 : ℝ)) *
                  ∑ u ∈ allWords w.length, pairProb p w u := by ring
            _ ≤ (3 / 2) * (3 / 2 : ℝ) ^ w.length :=
                mul_le_mul hcoeff ih hSnn (by norm_num)
      | true =>
          have hcoeff :
              (if true = false then (if true then p else 1 - p)
                else 1 / 2 : ℝ) +
              (if true = true then (if true then p else 1 - p)
                else 1 / 2 : ℝ) ≤ 3 / 2 := by
            show 1 / 2 + p ≤ 3 / 2
            linarith
          calc (if true = false then (if true then p else 1 - p)
                  else 1 / 2 : ℝ) *
                  ∑ u ∈ allWords w.length, pairProb p w u +
                (if true = true then (if true then p else 1 - p)
                  else 1 / 2 : ℝ) *
                  ∑ u ∈ allWords w.length, pairProb p w u
              = ((if true = false then (if true then p else 1 - p)
                    else 1 / 2 : ℝ) +
                  (if true = true then (if true then p else 1 - p)
                    else 1 / 2 : ℝ)) *
                  ∑ u ∈ allWords w.length, pairProb p w u := by ring
            _ ≤ (3 / 2) * (3 / 2 : ℝ) ^ w.length :=
                mul_le_mul hcoeff ih hSnn (by norm_num)

/-- Fixed-word total Hellinger weight, explicit bound: many-mismatch
part `R^m * (3/2)^H`, few-mismatch part binomial count times `p^H`. -/
theorem sum_sqrt_mu_fixed_le {p : ℝ} (hp : 1 / 2 ≤ p)
    (hp1 : p ≤ 1) (w : List Bool) (m : ℕ) :
    (∑ w' ∈ allWords w.length,
        Real.sqrt (mu p w * mu p w')) ≤
      R p ^ m * (3 / 2 : ℝ) ^ w.length +
        (∑ j ∈ Finset.range m, Nat.choose w.length j) *
          p ^ w.length := by
  have hp0 : 0 ≤ p := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (allWords w.length) (fun w' => m ≤ mismatch w w')
    (fun w' => Real.sqrt (mu p w * mu p w'))
  have hlen : ∀ w' ∈ allWords w.length, w.length = w'.length :=
    fun w' hw' => (mem_allWords.mp hw').symm
  have hmuch :
      (∑ w' ∈ (allWords w.length).filter
          (fun w' => m ≤ mismatch w w'),
          Real.sqrt (mu p w * mu p w')) ≤
        R p ^ m * (3 / 2 : ℝ) ^ w.length := by
    calc (∑ w' ∈ (allWords w.length).filter
            (fun w' => m ≤ mismatch w w'),
            Real.sqrt (mu p w * mu p w'))
        ≤ R p ^ m * ∑ w' ∈ allWords w.length, pairProb p w w' := by
          rw [Finset.mul_sum]
          refine le_trans (Finset.sum_le_sum fun w' hw' => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) fun w' _ _ =>
                mul_nonneg (pow_nonneg R_nonneg m)
                  (pairProb_nonneg hp0 hp1 w w'))
          obtain ⟨hwS, hwm⟩ := Finset.mem_filter.mp hw'
          rw [sqrt_mu_mul hp0 hp1 (hlen w' hwS)]
          have hpow : R p ^ mismatch w w' ≤ R p ^ m :=
            pow_le_pow_of_le_one R_nonneg (R_le_one hp0 hp1) hwm
          calc pairProb p w w' * R p ^ mismatch w w'
              ≤ pairProb p w w' * R p ^ m :=
                mul_le_mul_of_nonneg_left hpow
                  (pairProb_nonneg hp0 hp1 w w')
            _ = R p ^ m * pairProb p w w' := by ring
      _ ≤ R p ^ m * (3 / 2 : ℝ) ^ w.length :=
          mul_le_mul_of_nonneg_left
            (sum_pairProb_allWords_le hp hp1 w) (pow_nonneg R_nonneg m)
  have hfew :
      (∑ w' ∈ (allWords w.length).filter
          (fun w' => ¬ m ≤ mismatch w w'),
          Real.sqrt (mu p w * mu p w')) ≤
        (∑ j ∈ Finset.range m, Nat.choose w.length j) *
          p ^ w.length := by
    calc (∑ w' ∈ (allWords w.length).filter
            (fun w' => ¬ m ≤ mismatch w w'),
            Real.sqrt (mu p w * mu p w'))
        ≤ ∑ w' ∈ (allWords w.length).filter
            (fun w' => ¬ m ≤ mismatch w w'), pairProb p w w' := by
          apply Finset.sum_le_sum
          intro w' hw'
          obtain ⟨hwS, -⟩ := Finset.mem_filter.mp hw'
          rw [sqrt_mu_mul hp0 hp1 (hlen w' hwS)]
          have hpow : R p ^ mismatch w w' ≤ 1 :=
            pow_le_one₀ R_nonneg (R_le_one hp0 hp1)
          calc pairProb p w w' * R p ^ mismatch w w'
              ≤ pairProb p w w' * 1 :=
                mul_le_mul_of_nonneg_left hpow
                  (pairProb_nonneg hp0 hp1 w w')
            _ = pairProb p w w' := by ring
      _ ≤ (∑ j ∈ Finset.range m, Nat.choose w.length j) *
            p ^ w.length := by
          have hcongr : (allWords w.length).filter
                (fun w' => ¬ m ≤ mismatch w w') =
              (allWords w.length).filter
                (fun w' => mismatch w w' < m) := by
            apply Finset.filter_congr
            intro w' _
            omega
          rw [hcongr]
          exact sum_pairProb_fewMismatch_le hp hp1 w m
  rw [← hsplit]
  exact add_le_add hmuch hfew

end TiltWeight
