import Collatz.Community.Ledger.TraceWeightABeta

open Finset

namespace CollatzConjecture.GuardedDonorPropagationCore

/- Abstract guarded-donor propagation core for
lean-f784a60ad306 (pointwise guarded donor Batch
discount propagation; note n-3ad38a07b4).
Proved: (1) uniform per-donor discount sums to
card * discount; (2) marked propagation exceeding
a density bound forces marked ratio above bound;
(3) unmarked residual dichotomy arithmetic: if
marked count is below total, an unmarked parameter
exists in a finite parameter set; (4) wallet
monotonicity under adding discounts.
NOT proved here: exact guarded donor residual
identification, original wallet / failed callback
semantics, height-one transfer, density bound for
the genuine Batch system. Collatz is not proved. -/

theorem discount_sum {ι : Type*} (s : Finset ι) (d : ℝ) :
    ∑ _x ∈ s, d = s.card * d := by
  rw [Finset.sum_const, nsmul_eq_mul]

theorem ratio_exceeds {marked total bound : ℝ}
    (htotal : 0 < total)
    (h : bound * total < marked) :
    bound < marked / total := by
  rw [lt_div_iff₀ htotal]
  linarith

theorem exists_unmarked {ι : Type*} [DecidableEq ι]
    (params marked : Finset ι) (hsub : marked ⊆ params)
    (hcard : marked.card < params.card) :
    ∃ x ∈ params, x ∉ marked := by
  by_contra hcon
  push_neg at hcon
  have : params ⊆ marked := fun x hx => hcon x hx
  have hEq : params = marked := Finset.Subset.antisymm this hsub
  rw [hEq] at hcard
  exact lt_irrefl _ hcard

theorem wallet_mono {wallet discount extra : ℝ}
    (hextra : 0 ≤ extra) :
    wallet + discount ≤ wallet + discount + extra := by
  linarith

theorem propagation_exceeds {ι : Type*} (marked : Finset ι)
    {total bound d : ℝ} (htotal : 0 < total) (hd : 0 < d)
    (h : bound * total < marked.card * d) :
    bound < (marked.card * d) / total :=
  ratio_exceeds htotal h

end CollatzConjecture.GuardedDonorPropagationCore
