import Collatz.Community.Ledger.SparseReverseBlocks
import Collatz.Community.Ledger.GuardOorPrefix
import Collatz.Community.Ledger.SafetyThresholdFourNinths
import Collatz.Community.Ledger.SparseGate881
import Collatz.Community.Ledger.GeneralisedMixedPaid
import Collatz.Community.Ledger.SparseGate881Paid

/-!
# Safe template Paid cut: landed compositional core (Theorem 2 shape)

Part `lean-fa977b349b09` asks for the Theorem 2 shape of
`n-22e62779d7`: a safe unswapped merger template (prefix safety
`4/9 < minPrefixRatio`, guard `2^L0 ∣ t(k)` with
`L0 = max a (s+2) - 4`, address `k ≡ k0 [MOD 3^D]`,
`oorWitness (B k)`, helper index `v = alpha*k+beta ≥ 1`) gives
`Paid (B k)` with helper `B v ∈ S`, `B v < B k`, plus guard
sharpness at `L0 - 1`.

No landed Lean definition of `sparseWord.minPrefixRatio`, of a
merger template structure, or of its arm parameters `a, s, D,
alpha, beta, V'` exists in the ledger (the enumeration lives in
note `n-22e62779d7` and an unreachable worker scratch report).
This file therefore formalizes exactly the reachable core, with
template data as explicit hypotheses only, reusing landed cuts:

* `oorWitness_buyer_of_guard`: the guard-size hypothesis
  `2^L ∣ tower k` with `2^(nOf k).size ≤ 216*3^L` gives the
  canonical `TriplingSparseObstruction.oorWitness (buyer k)`,
  bridging `GuardOorPrefix` (own `step`/`OorWitness`) to the
  canonical definitions proved above (`step_eq_shortcutStep`).
* `oorWitness_buyer_of_safety`: pointwise prefix safety in the
  landed form of `SafetyThresholdFourNinths.safe_transport`
  (`∀ i ≤ n, 4*2^i < 9*shortcutSlope i (9*buyer v - 1)`, i.e.
  every prefix ratio `> 4/9` on the helper word) plus the size
  window `(39+576*v).size ≤ n+2` gives canonical
  `oorWitness (buyer v)`; hence `S (buyer v)` by
  `SparseGate881.support`.
* `guard_half_lift`: exact guard sharpness arithmetic for
  `tower k = 17 + 243k`: of the two lifts of a
  `2^m ∣ tower k` class to `2^(m+1)`, exactly one passes.
  (Identification of this lift parity with the binding arm's
  last parity is template input, not formalized here.)
* `safe_template_paid_cut` / `..._of_guard`: `Paid (buyer k)`
  by `GeneralisedMixedPaid.paid`, with the template's lower
  arm (`Small`), upper arm (`∃ y g, ... → 9*buyer k - 1`),
  address congruence, guard divisibility at
  `L0 = max a (s+2) - 4`, and helper index equation carried as
  explicit hypotheses, and helper `buyer v ∈ S`,
  `buyer v < buyer k` concluded.

Not formalized (remain open/explicit inputs): the template
enumeration and its densities, any concrete `sparseWord`
word, derivation of the lower/upper arms from a template,
identification of binding-arm parity, and both row-314
callbacks. Collatz is not proved.
-/
namespace CollatzConjecture.SafeTemplatePaidCut

open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open TriplingMersenneSupport (S)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)

/-- `GuardOorPrefix.step` is the canonical `shortcutStep`. -/
theorem step_eq_shortcutStep : GuardOorPrefix.step = shortcutStep := by
  funext x
  by_cases hx : Even x
  · rw [GuardOorPrefix.step_of_even hx]
    show x / 2 = shortcutStep x
    unfold shortcutStep
    rw [if_pos hx]
  · have hodd : Odd x := Nat.not_even_iff_odd.mp hx
    rw [GuardOorPrefix.step_of_odd hodd]
    show (3 * x + 1) / 2 = shortcutStep x
    unfold shortcutStep
    rw [if_neg hx]

/-- Guard divisibility plus the size bound gives the canonical
`oorWitness (buyer k)` (bridge from `GuardOorPrefix`). -/
theorem oorWitness_buyer_of_guard {k L : ℕ} (hk : 1 ≤ k)
    (hL : 2 ^ L ∣ tower k)
    (hsize : 2 ^ (GuardOorPrefix.nOf k).size ≤ 216 * 3 ^ L) :
    oorWitness (buyer k) := by
  have hL' : 2 ^ L ∣ GuardOorPrefix.tOf k := hL
  have hg : ∀ a ≤ (GuardOorPrefix.nOf k).size,
      GuardOorPrefix.nOf k ≤ GuardOorPrefix.step^[a] (GuardOorPrefix.nOf k) :=
    GuardOorPrefix.oor_of_guard_size hL' hsize
  have e1 : 615 + 576 * (k - 1) = GuardOorPrefix.nOf k := by
    unfold GuardOorPrefix.nOf; omega
  refine ⟨k - 1, by unfold buyer; omega, ?_, ?_⟩
  · rw [e1, ← step_eq_shortcutStep, GuardOorPrefix.iterate_two]
    unfold buyer; omega
  · intro a ha
    rw [e1] at ha ⊢
    have h := hg a ha
    rwa [step_eq_shortcutStep] at h

/-- Pointwise `4/9` prefix safety on the helper word, inside the
size window, gives canonical `oorWitness (buyer v)`. -/
theorem oorWitness_buyer_of_safety {v n : ℕ} (hv : 1 ≤ v)
    (hsafe : ∀ i ≤ n, 4 * 2 ^ i < 9 * shortcutSlope i (9 * buyer v - 1))
    (hsize : (39 + 576 * v).size ≤ n + 2) :
    oorWitness (buyer v) := by
  have hc : 1 ≤ buyer v := by unfold buyer; omega
  have htrans := SafetyThresholdFourNinths.safe_transport hc hsafe
  have e1 : 615 + 576 * (v - 1) = 4 * buyer v - 1 := by unfold buyer; omega
  refine ⟨v - 1, by unfold buyer; omega, ?_, ?_⟩
  · rw [e1]
    exact SafetyThresholdFourNinths.two_steps hc
  · intro a ha
    rw [e1] at ha ⊢
    have esize : (4 * buyer v - 1).size ≤ n + 2 := by
      have heq : 4 * buyer v - 1 = 39 + 576 * v := by unfold buyer; omega
      rw [heq]; exact hsize
    have ha2 : a ≤ n + 2 := le_trans ha esize
    rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha20
    · simp
    · rw [Function.iterate_one]
      have hne : ¬ Even (4 * buyer v - 1) :=
        Nat.not_even_iff.mpr (by unfold buyer; omega)
      show 4 * buyer v - 1 ≤ shortcutStep (4 * buyer v - 1)
      unfold shortcutStep
      rw [if_neg hne]; omega
    · have h := htrans (a - 2) (by omega)
      have e2 : a - 2 + 2 = a := by omega
      rw [e2] at h
      exact h.le

/-- Exact half-lift sharpness of the tower guard: of the two
lifts `k`, `k + 2^m` of a class with `2^m ∣ tower k`, exactly
one satisfies `2^(m+1) ∣ tower ·`. -/
theorem guard_half_lift {m k : ℕ} (h : 2 ^ m ∣ tower k) :
    (2 ^ (m + 1) ∣ tower k ∧ ¬ 2 ^ (m + 1) ∣ tower (k + 2 ^ m)) ∨
    (¬ 2 ^ (m + 1) ∣ tower k ∧ 2 ^ (m + 1) ∣ tower (k + 2 ^ m)) := by
  obtain ⟨u, hu⟩ := h
  have hup : tower (k + 2 ^ m) = 2 ^ m * (u + 243) := by
    have e : tower (k + 2 ^ m) = tower k + 243 * 2 ^ m := by
      unfold tower; ring
    rw [e, hu]; ring
  have hpow : (2 : ℕ) ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
  rcases Nat.even_or_odd u with he | ho
  · obtain ⟨w, hw⟩ := he
    left
    constructor
    · exact ⟨w, by rw [hu, hpow, hw]; ring⟩
    · rintro ⟨w', hw'⟩
      rw [hup, hpow] at hw'
      have hcan : u + 243 = 2 * w' := by
        have h2 : (0 : ℕ) < 2 ^ m := by positivity
        apply Nat.eq_of_mul_eq_mul_left h2
        rw [hw']; ring
      omega
  · obtain ⟨w, hw⟩ := ho
    right
    constructor
    · rintro ⟨w', hw'⟩
      rw [hu, hpow] at hw'
      have hcan : u = 2 * w' := by
        have h2 : (0 : ℕ) < 2 ^ m := by positivity
        apply Nat.eq_of_mul_eq_mul_left h2
        rw [hw']; ring
      omega
    · exact ⟨w + 122, by rw [hup, hpow, hw]; ring⟩

/-- Theorem 2 shape, landed form: template arms and parameters
as explicit hypotheses; safety in pointwise landed form.
Concludes `Paid (buyer k)` with helper `buyer v ∈ S`,
`buyer v < buyer k`. -/
theorem safe_template_paid_cut {k v a s D k0 alpha beta n : ℕ}
    (hv_eq : v = alpha * k + beta) (hv1 : 1 ≤ v) (hvk : v < k)
    (hguard : 2 ^ (max a (s + 2) - 4) ∣ tower k)
    (haddr : k ≡ k0 [MOD 3 ^ D])
    (hsafe : ∀ i ≤ n, 4 * 2 ^ i < 9 * shortcutSlope i (9 * buyer v - 1))
    (hsize : (39 + 576 * v).size ≤ n + 2)
    (hB : oorWitness (buyer k))
    (hSmall : Small (buyer k))
    (hUpper : ∃ y g, 0 < y ∧ 196609 * y < buyer k ∧
      shortcutStep^[g] y = 9 * buyer k - 1) :
    Paid (buyer k) ∧ S (buyer v) ∧ buyer v < buyer k ∧
      v = alpha * k + beta ∧ 2 ^ (max a (s + 2) - 4) ∣ tower k ∧
      k ≡ k0 [MOD 3 ^ D] := by
  have hSk : S (buyer k) := SparseGate881.support hB
  have hSv : S (buyer v) :=
    SparseGate881.support (oorWitness_buyer_of_safety hv1 hsafe hsize)
  refine ⟨GeneralisedMixedPaid.paid hSk ⟨hSmall, hUpper⟩, hSv, ?_,
    hv_eq, hguard, haddr⟩
  unfold buyer; omega

/-- Guard form: `oorWitness (buyer k)` derived from the guard
`2^(max a (s+2)-4) ∣ tower k` and its size bound, then the
safe template Paid cut above. -/
theorem safe_template_paid_cut_of_guard {k v a s D k0 alpha beta n : ℕ}
    (hk : 1 ≤ k)
    (hv_eq : v = alpha * k + beta) (hv1 : 1 ≤ v) (hvk : v < k)
    (hguard : 2 ^ (max a (s + 2) - 4) ∣ tower k)
    (hsizek : 2 ^ (GuardOorPrefix.nOf k).size ≤
      216 * 3 ^ (max a (s + 2) - 4))
    (haddr : k ≡ k0 [MOD 3 ^ D])
    (hsafe : ∀ i ≤ n, 4 * 2 ^ i < 9 * shortcutSlope i (9 * buyer v - 1))
    (hsize : (39 + 576 * v).size ≤ n + 2)
    (hSmall : Small (buyer k))
    (hUpper : ∃ y g, 0 < y ∧ 196609 * y < buyer k ∧
      shortcutStep^[g] y = 9 * buyer k - 1) :
    Paid (buyer k) ∧ S (buyer v) ∧ buyer v < buyer k ∧
      oorWitness (buyer k) ∧ v = alpha * k + beta ∧
      2 ^ (max a (s + 2) - 4) ∣ tower k ∧ k ≡ k0 [MOD 3 ^ D] := by
  have hB : oorWitness (buyer k) :=
    oorWitness_buyer_of_guard hk hguard hsizek
  obtain ⟨hp, hs, hl, -, -, -⟩ :=
    safe_template_paid_cut hv_eq hv1 hvk hguard haddr hsafe hsize hB
      hSmall hUpper
  exact ⟨hp, hs, hl, hB, hv_eq, hguard, haddr⟩

#print axioms step_eq_shortcutStep
#print axioms oorWitness_buyer_of_guard
#print axioms oorWitness_buyer_of_safety
#print axioms guard_half_lift
#print axioms safe_template_paid_cut
#print axioms safe_template_paid_cut_of_guard

end CollatzConjecture.SafeTemplatePaidCut
