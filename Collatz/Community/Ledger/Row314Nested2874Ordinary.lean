import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Row314Nested2874Ordinary
open Function
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

private theorem affine_run (k r s t : ℕ) (precise : 2^k∣s) :
    shortcutStep^[k] (r+s*t)=shortcutStep^[k] r+shortcutSlope k r*(s/2^k)*t := by
  obtain ⟨q,hq⟩ := precise
  have div : s/2^k=q := by
    rw [hq,Nat.mul_comm,Nat.mul_div_cancel]
    exact Nat.two_pow_pos k
  rw [div,show r+s*t=r+2^k*(q*t) by rw [hq];ring,shortcutIterate_add_pow]
  ring

private theorem four_runs (t : ℕ) :
    shortcutStep^[8] (2084474866834+6262062317568*t)=659540875835+1981355655168*t ∧
    shortcutStep^[4] (1172517112594+3522410053632*t)=659540875835+1981355655168*t ∧
    shortcutStep^[21] (9*(2084474866834+6262062317568*t)-1)=176076159113+528958107648*t ∧
    shortcutStep^[17] (9*(1172517112594+3522410053632*t)-1)=176076159113+528958107648*t := by
  have uc : 9*(2084474866834+6262062317568*t)-1=18760273801505+56358560858112*t := by omega
  have uh : 9*(1172517112594+3522410053632*t)-1=10552654013345+31701690482688*t := by omega
  refine ⟨?_,?_,?_,?_⟩
  · rw [affine_run 8 _ _ t (by decide +kernel)]
    have a : shortcutStep^[8] 2084474866834=659540875835 := by decide +kernel
    have s : shortcutSlope 8 2084474866834*(6262062317568/2^8)=1981355655168 := by decide +kernel
    rw [a,s]
  · rw [affine_run 4 _ _ t (by decide +kernel)]
    have a : shortcutStep^[4] 1172517112594=659540875835 := by decide +kernel
    have s : shortcutSlope 4 1172517112594*(3522410053632/2^4)=1981355655168 := by decide +kernel
    rw [a,s]
  · rw [uc,affine_run 21 _ _ t (by decide +kernel)]
    have a : shortcutStep^[21] 18760273801505=176076159113 := by decide +kernel
    have s : shortcutSlope 21 18760273801505*(56358560858112/2^21)=528958107648 := by decide +kernel
    rw [a,s]
  · rw [uh,affine_run 17 _ _ t (by decide +kernel)]
    have a : shortcutStep^[17] 10552654013345=176076159113 := by decide +kernel
    have s : shortcutSlope 17 10552654013345*(31701690482688/2^17)=528958107648 := by decide +kernel
    rw [a,s]

private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- The fixed one-helper comparison across the2874→1773 reference, for every parameter. -/
theorem comparison_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (2084474866834+6262062317568*t) ↔ P (9*(2084474866834+6262062317568*t)-1)) ↔
    (P (1172517112594+3522410053632*t) ↔ P (9*(1172517112594+3522410053632*t)-1)) := by
  obtain ⟨c0,h0,c1,h1⟩ := four_runs t
  have lc := label inv 8 (2084474866834+6262062317568*t)
  have lh := label inv 4 (1172517112594+3522410053632*t)
  have uc := label inv 21 (9*(2084474866834+6262062317568*t)-1)
  have uh := label inv 17 (9*(1172517112594+3522410053632*t)-1)
  rw [c0] at lc
  rw [h0] at lh
  rw [c1] at uc
  rw [h1] at uh
  exact iff_congr (lc.trans lh.symm) (uc.trans uh.symm)

#print axioms comparison_iff
end CollatzConjecture.Row314Nested2874Ordinary
