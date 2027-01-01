import Collatz.Community.Ledger.SelectorThreeMergers2

/- Small-label cofactor lift, affine kernel (lean-758f07af75c4).
   Separated base/slope inequalities are necessary and sufficient
   for an affine endpoint cost to stay below an affine wallet
   lower bound on the whole dyadic cylinder q : Nat. Two-endpoint
   and dyadic-slope specializations included.
   NOT established: the finite endpoint traces, the identification
   of the affine wallet with EvenCoverActualParent W / small_label,
   or Q(C). Collatz is not proved; remainder released open. -/

namespace SmallLabelCofactorLiftCore

/-- Sufficiency: base and slope inequalities imply the cutoff
    inequality at every cylinder parameter q. -/
theorem affine_le_of_base_slope {a b c d : ℚ} (hbase : a ≤ c)
    (hslope : b ≤ d) (q : ℕ) : a + b * q ≤ c + d * q := by
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
  have h := mul_le_mul_of_nonneg_right hslope hq
  linarith

/-- Necessity of the base inequality (q = 0). -/
theorem base_of_affine_le {a b c d : ℚ}
    (h : ∀ q : ℕ, a + b * q ≤ c + d * q) : a ≤ c := by
  have h0 := h 0
  simpa using h0

/-- Necessity of the slope inequality: if b > d, a large enough
    cylinder parameter violates the cutoff. -/
theorem slope_of_affine_le {a b c d : ℚ}
    (h : ∀ q : ℕ, a + b * q ≤ c + d * q) : b ≤ d := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨q, hq⟩ := exists_nat_gt (|a - c| / (b - d))
  have hpos : (0 : ℚ) < b - d := by linarith
  have hq' : |a - c| < q * (b - d) := by
    have := (div_lt_iff₀ hpos).mp hq
    linarith [this]
  have hle := h q
  have hexp : (q : ℚ) * (b - d) = b * q - d * q := by ring
  rw [hexp] at hq'
  have hneg : -(a - c) ≤ |a - c| := neg_le_abs _
  linarith [hle, hq', hneg]

/-- Separated base/slope inequalities are exactly equivalent to
    the cutoff holding on the whole cylinder. -/
theorem affine_le_iff {a b c d : ℚ} :
    (∀ q : ℕ, a + b * q ≤ c + d * q) ↔ a ≤ c ∧ b ≤ d :=
  ⟨fun h => ⟨base_of_affine_le h, slope_of_affine_le h⟩,
   fun h q => affine_le_of_base_slope h.1 h.2 q⟩

/-- Two endpoints against one affine wallet: payable at every q
    iff both base and both slope inequalities hold. This is the
    shape of applying small_label twice at the same buyer. -/
theorem two_endpoints_iff {a₁ b₁ a₂ b₂ c d : ℚ} :
    (∀ q : ℕ, a₁ + b₁ * q ≤ c + d * q ∧ a₂ + b₂ * q ≤ c + d * q) ↔
      (a₁ ≤ c ∧ b₁ ≤ d) ∧ (a₂ ≤ c ∧ b₂ ≤ d) := by
  constructor
  · intro h
    exact ⟨⟨base_of_affine_le (fun q => (h q).1),
      slope_of_affine_le (fun q => (h q).1)⟩,
      ⟨base_of_affine_le (fun q => (h q).2),
      slope_of_affine_le (fun q => (h q).2)⟩⟩
  · intro h q
    exact ⟨affine_le_of_base_slope h.1.1 h.1.2 q,
      affine_le_of_base_slope h.2.1 h.2.2 q⟩

/-- Cost form: endpoint x(q) = x0 + xs*q with unit cost k stays
    below wallet W0 + Ws*q for all q given separated inequalities
    on k*x0 and k*xs. -/
theorem cost_le_wallet {k x0 xs W0 Ws : ℚ} (hbase : k * x0 ≤ W0)
    (hslope : k * xs ≤ Ws) (q : ℕ) :
    k * (x0 + xs * q) ≤ W0 + Ws * q := by
  have h := affine_le_of_base_slope hbase hslope q
  have he : k * (x0 + xs * q) = k * x0 + (k * xs) * q := by ring
  rw [he]; exact h

/-- Dyadic slope specialization: if the endpoint slope is at
    most the wallet slope scaled by a dyadic factor 2^m / 2^n
    with m ≤ n, the slope inequality is automatic from
    nonnegativity of the wallet slope. -/
theorem dyadic_slope_le {xs Ws : ℚ} {m n : ℕ} (hmn : m ≤ n)
    (hWs : 0 ≤ Ws) (hxs : xs ≤ Ws * (2 : ℚ) ^ m / (2 : ℚ) ^ n) :
    xs ≤ Ws := by
  have hpow : (2 : ℚ) ^ m ≤ (2 : ℚ) ^ n := by
    apply pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hmn
  have hpos : (0 : ℚ) < (2 : ℚ) ^ n := by positivity
  have hfrac : Ws * (2 : ℚ) ^ m / (2 : ℚ) ^ n ≤ Ws := by
    rw [div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hpow hWs]
  linarith

/-- Strict version: strict base inequality plus slope inequality
    gives strict cutoff at every q, in particular positivity of
    the margin W(q) - cost(q) throughout the cylinder. -/
theorem affine_lt_of_base_slope {a b c d : ℚ} (hbase : a < c)
    (hslope : b ≤ d) (q : ℕ) : a + b * q < c + d * q := by
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
  have h := mul_le_mul_of_nonneg_right hslope hq
  linarith

end SmallLabelCofactorLiftCore
