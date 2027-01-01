import Collatz.Community.Ledger.SparseLinearPurchase

/-! Exact-scope audit of the Sparse linear lift (`SparseLinearPurchase`):
Paid needs exactly Link + oorWitness + phase `2^77 ∣ tower k`; `Fits`
is a sufficient route to oor+phase, not a hypothesis of Paid; phase
alone gives Small at clock 81; the helper is automatically Small since
Link forces `77 ≤ q`.  Uniform lift at ternary valuation `H` is the
`e = H+1`, `a = u*3^H` (`u = 1,2`) case of `uniform`. -/
namespace CollatzConjecture.SparseLinearLiftAudit

open SparseReverseBlocks SparseLinearGate SparseLinearPath
open TriplingSparseObstruction (oorWitness)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open SparseBalancedGate (X)
set_option maxRecDepth 30000
set_option maxHeartbeats 1300000

/-- Phase alone gives Small, with explicit clock 81 (the witness inside
`SparseMixedPhase.deep`, restated). -/
theorem phase_small_clock81 {k : ℕ} (dt : 2 ^ 77 ∣ tower k) :
    0 < shortcutStep^[81] (buyer k) ∧
      196609 * shortcutStep^[81] (buyer k) ≤ buyer k := by
  unfold tower at dt
  have ct : 17 + 243 * k ≡ 17 + 243 * 133081340225067203388437 [MOD 2 ^ 77] :=
    (Nat.modEq_zero_iff_dvd.mpr dt).trans (by decide +kernel)
  have cop : Nat.Coprime (2 ^ 77) 243 := by decide +kernel
  have km : k % 2 ^ 77 = 133081340225067203388437 :=
    Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' 17 ct)
  let j := k / 2 ^ 77
  have ks : k = 133081340225067203388437 + 2 ^ 77 * j := by
    have h := Nat.mod_add_div k (2 ^ 77); rw [km] at h; exact h.symm
  have form : buyer k = 19163712992409677287934938 + 2 ^ 81 * (9 * j) := by
    unfold buyer; rw [ks]; ring
  rw [form, shortcutIterate_add_pow,
    show shortcutStep^[81] 19163712992409677287934938 = 96360755860673435683 by decide +kernel,
    show shortcutSlope 81 19163712992409677287934938 = 3 ^ 40 by decide +kernel]
  clear ct km dt ks; omega

/-- Paid from exactly Link + oorWitness + phase; no `Fits` hypothesis.
Includes ratio, bridge, safety/oor transfer, and both Small conclusions. -/
theorem paid_exact {k d q z w v : ℕ} (h : Link k d q z w v)
    (mem : oorWitness (buyer k)) (phase : 2 ^ 77 ∣ tower k) :
    Paid (buyer k) ∧ SparseLinearPurchase.Lane (buyer k) ∧
    Small (buyer k) ∧ Small (buyer v) ∧ 77 ≤ q ∧
    buyer k < 3 * buyer v ∧ 5 * buyer v < 3 * buyer k ∧
    shortcutStep^[length d + (q + 4)] (9 * buyer v - 1) = X k ∧
    oorWitness (buyer v) ∧ S (buyer k) ∧ S (buyer v) ∧
    V (buyer v) < V (buyer k) := by
  obtain ⟨s1, s2⟩ := SparseLinearPurchase.both h phase
  obtain ⟨g1, g2, g3⟩ := SparseLinearPurchase.guard h mem
  exact ⟨SparseLinearPurchase.paid h mem phase,
    ⟨k, d, q, z, w, v, rfl, h, mem, phase⟩, s1, s2, h.timer.high,
    h.ratio.1, h.ratio.2, h.bridge, h.preserve mem, g1, g2, g3⟩

/-- Lane at a buyer point is exactly Link + oorWitness + phase. -/
theorem lane_buyer_iff {k : ℕ} :
    SparseLinearPurchase.Lane (buyer k) ↔
      ∃ d q z w v, Link k d q z w v ∧ oorWitness (buyer k) ∧ 2 ^ 77 ∣ tower k := by
  constructor
  · rintro ⟨k', d, q, z, w, v, hb, h, mem, phase⟩
    have : k' = k := by unfold buyer at hb; omega
    subst this
    exact ⟨d, q, z, w, v, h, mem, phase⟩
  · rintro ⟨d, q, z, w, v, h, mem, phase⟩
    exact ⟨k, d, q, z, w, v, rfl, h, mem, phase⟩

/-- `Fits` is sufficient for oorWitness + phase (hence, with a Link,
for Paid by `paid_exact`), but is not itself a Paid hypothesis. -/
theorem fits_gives_oor_phase {N k : ℕ} (fit : Fits N k) :
    oorWitness (buyer k) ∧ 2 ^ 77 ∣ tower k := by
  refine ⟨(SparseReverseObstruction.blocked (H := 0) (Nat.zero_le N)
    (by rw [pow_zero]; exact one_dvd _) fit).1, ?_⟩
  exact dvd_trans (show 2 ^ 77 ∣ width N from
    pow_dvd_pow 2 (by show 77 ≤ 4 * N + 100; omega)) fit.1

/-- Ternary valuation class of `a = u * 3^H`, `u = 1, 2`. -/
theorem valuation_class {H u : ℕ} (hu : u = 1 ∨ u = 2) :
    3 ^ H ∣ u * 3 ^ H ∧ ¬ 3 ^ (H + 1) ∣ u * 3 ^ H ∧ u * 3 ^ H < 3 ^ (H + 1) := by
  have pos : 0 < 3 ^ H := by positivity
  refine ⟨⟨u, by ring⟩, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    rw [pow_succ] at hc
    have : u = 3 * c := by
      apply Nat.eq_of_mul_eq_mul_right pos
      calc u * 3 ^ H = 3 ^ H * (3 * c) := by rw [hc]; ring
        _ = (3 * c) * 3 ^ H := by ring
    omega
  · rcases hu with rfl | rfl <;> rw [pow_succ] <;> omega

/-- Uniform lift at exact ternary valuation `H ≥ 1` (in fact any `H`):
`e = H+1`, `a = u * 3^H`, `u = 1, 2`, bounds `m ≤ 7e+110`,
`n ≤ 11e+173`; under `Fits N k` the progression point is Lane/Paid/Small. -/
theorem uniform_valuation (H u : ℕ) (hu : u = 1 ∨ u = 2) :
    ∃ m n, m ≤ 7 * (H + 1) + 110 ∧ n ≤ 11 * (H + 1) + 173 ∧
      ∃ A v, A < 3 ^ m ∧ ∀ j, let k := A + 3 ^ m * j
        k % 3 ^ (H + 1) = u * 3 ^ H ∧ ∀ N, Fits N k →
          SparseLinearPurchase.Lane (buyer k) ∧ Paid (buyer k) ∧
          Small (buyer k) ∧ S (buyer k) ∧ S (buyer (v + 2 ^ n * j)) ∧
          V (buyer (v + 2 ^ n * j)) < V (buyer k) ∧
          shortcutStep^[n] (9 * buyer (v + 2 ^ n * j) - 1) = 9 * buyer k - 1 := by
  obtain ⟨m, n, hm, hn, all⟩ := SparseLinearPurchase.uniform (H + 1)
  obtain ⟨A, v, hA, hall⟩ := all (u * 3 ^ H) (valuation_class hu).2.2
  refine ⟨m, n, hm, hn, A, v, hA, fun j => ?_⟩
  obtain ⟨tag, rest⟩ := hall j
  refine ⟨tag, fun N fit => ?_⟩
  obtain ⟨lane, paid, s1, s2, lt, bridge⟩ := rest N fit
  obtain ⟨k', d, q, z, w, v', hb, h, mem, phase⟩ := lane
  have small : Small (buyer (A + 3 ^ m * j)) := by
    rw [hb]; exact SparseMixedPhase.deep phase
  exact ⟨⟨k', d, q, z, w, v', hb, h, mem, phase⟩, paid, small, s1, s2, lt, bridge⟩

/-- The residual after removing the linear Lane is exactly Collatz. -/
theorem collatz_iff_remaining :
    (∀ n, 0 < n → ReachesOne n) ↔ SparseLinearPurchase.Remaining :=
  SparseLinearPurchase.collatz_iff

#print axioms phase_small_clock81
#print axioms paid_exact
#print axioms lane_buyer_iff
#print axioms fits_gives_oor_phase
#print axioms uniform_valuation
#print axioms collatz_iff_remaining

end CollatzConjecture.SparseLinearLiftAudit
