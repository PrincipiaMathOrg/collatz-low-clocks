import Collatz.Community.Ledger.TwoBranchLeastFailure
import Collatz.Community.Ledger.BjLowerBound

/-!
# The two-branch reduction of n-a3364890cb, with its analytic inputs as hypotheses

n-a3364890cb (anton) reduces "every positive start reaches `1`" to an upper bound on
`BjDefinitions.B j` or `BjDefinitions.M j` along an unbounded sequence of scales, using two outside
results: Lau's prescribed-target population bound and Inselmann's simultaneous approximation.
This file proves the reduction in Lean with those two inputs stated as hypotheses about the least
failure (`LauInput`, `EarlyInput`). Everything else in the argument is checked:

* `Setup m e`: `m` is the least odd failure prime to three, `e` is eligible, and both branches
  `b = predB m e`, `c = 4 b + 1` avoid the orbit of `m` (`exists_setup`, from
  `TwoBranchLeastFailure`).
* `reachPop j' m w d`: odd starts `x < 2^j'` with `5011 ≤ x`, `m < x` and `x ≠ w` that reach `w`
  at a time `s` with `100 (s + d) ≤ 484 j'`. For the branches, `s + d` is the arrival time at `m`, so this
  is Lau's population with the upper clock `4.84 j'` only. The lower clock at scale `j'` is not
  needed (n-99928fe75d, §2).
* `card_reach_le_U`, `card_reach_le_V`: `#reachPop ≤ 13122 (U_j + #earlyU)` and the same for `V_j`,
  for `j ≥ j' + 13125` (the lift of `TwoBranchSkeleton`, counted as in `TwoBranchLiftCount`).
* `lower_density_of_inputs`: under the two inputs, `M_j ≥ c 2^j` and `B_j ≥ c^2 4^j` at every large
  scale `j`, for a constant `c > 0`.
* `reachesOne_of_inputs`: if the two inputs hold for every `Setup` pair, and `B_j ≤ ε 4^j` or
  `M_j ≤ ε 2^j` holds on an unbounded set of scales for every `ε > 0`, then every positive start
  reaches `1`.

`LauInput` is Lau's theorem 1.3 for the targets `b` and `c` after the clock computation of
n-a3364890cb. `EarlyInput` is the exceptional-set consequence of Inselmann's theorem. Neither is
proved here, and both bounds on `B_j` and `M_j` remain open.
-/

namespace CollatzConjecture.TwoBranchReduction

open Function CollatzConjecture.TwoBranchSkeleton CollatzConjecture.TwoBranchLiftCount
  CollatzConjecture.TwoBranchLeastFailure
open BjDefinitions (prog predB)

/-- The least failure `m`, with an eligible exponent `e` whose two branches avoid its orbit. -/
def Setup (m e : ℕ) : Prop :=
  Bad m ∧ (∀ x, Bad x → m ≤ x) ∧ BjDefinitions.Eligible m e ∧
    (∀ k, shortcutStep^[k] m ≠ predB m e) ∧ ∀ k, shortcutStep^[k] m ≠ 4 * predB m e + 1

theorem exists_setup {n : ℕ} (hn : 0 < n) (hfail : ¬ ReachesOne n) : ∃ m e, Setup m e := by
  obtain ⟨m, hm, hleast⟩ := exists_least_bad (exists_bad hn ((sFails_iff n).2 hfail))
  obtain ⟨e, he, hoffb, hoffc⟩ := exists_off_orbit hm.1 hm.2.1
  exact ⟨m, e, hm, hleast, he, hoffb, hoffc⟩

open Classical in
/-- Odd starts `x < 2^j'` above `5011` and `m`, other than `w`, that reach `w` at a time `s` with
`100 (s + d) ≤ 484 j'`. -/
noncomputable def reachPop (j' m w d : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j')).filter fun x =>
    x % 2 = 1 ∧ 5011 ≤ x ∧ m < x ∧ x ≠ w ∧ ∃ s, 100 * (s + d) ≤ 484 * j' ∧ shortcutStep^[s] x = w

/-- The lift of one start that needs only the upper clock at scale `j'`. -/
theorem lift_data' {j' j m b n t0 : ℕ} (hj : j' + 13125 ≤ j) (hodd : n % 2 = 1)
    (hbig : 5011 ≤ n) (hlt : n < 2 ^ j') (h2 : 100 * t0 ≤ 484 * j') (hA : ArrivesVia m b n t0) :
    ∃ r q t, 1 ≤ r ∧ r ≤ 13122 ∧ z q = 2 ^ r * shortcutStep n ∧ prog q < 2 ^ j ∧
      4 * prog q + 1 < 2 ^ j ∧ 100 * (t + 2) ≤ 484 * j ∧ ArrivesVia m b (prog q) t ∧
      ArrivesVia m b (4 * prog q + 1) (t + 2) := by
  obtain ⟨r, q, hr1, hr2, hz, hAp, hAc, hpc, hsize⟩ := lift_arrival hodd hbig hA
  have hN : 2 ^ 13125 * n ≤ 2 ^ j := by
    calc 2 ^ 13125 * n ≤ 2 ^ 13125 * 2 ^ j' := Nat.mul_le_mul_left _ hlt.le
      _ = 2 ^ (13125 + j') := (pow_add _ _ _).symm
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 4 * prog q + 1 < 2 ^ j := lt_of_lt_of_le hsize hN
  exact ⟨r, q, t0 + r, hr1, hr2, hz, lt_trans hpc hc, hc, by omega, hAp, hAc⟩

open Classical in
/-- The upper-clock population of `b = predB m e` at scale `j'` against `U_j(m,e)`. -/
theorem card_reach_le_U {j' j m e : ℕ} (hj : j' + 13125 ≤ j) (hs : Setup m e) :
    (reachPop j' m (predB m e) e).card ≤
      13122 * (BjDefinitions.U j m e + (earlyU j m (predB m e)).card) := by
  have H : ∀ n ∈ reachPop j' m (predB m e) e, ∃ r q t, 1 ≤ r ∧ r ≤ 13122 ∧
      z q = 2 ^ r * shortcutStep n ∧ prog q < 2 ^ j ∧ 4 * prog q + 1 < 2 ^ j ∧
      100 * (t + 2) ≤ 484 * j ∧ ArrivesVia m (predB m e) (prog q) t ∧
      ArrivesVia m (predB m e) (4 * prog q + 1) (t + 2) := by
    intro n hn
    obtain ⟨hlt, hodd, hbig, hnm, hnb, s, hclk, hsb⟩ := Finset.mem_filter.1 hn
    have hA := arrives_of_reach hs.1 hs.2.1 (branch_facts (by have := hs.2.2.1.1; omega)
      hs.2.2.1.2.2).2.2.1 hs.2.2.2.1 hodd hnm hnb hsb
    rw [show s + (e - 1) + 1 = s + e by have := hs.2.2.1.1; omega] at hA
    exact lift_data' hj hodd hbig (Finset.mem_range.1 hlt) hclk hA
  choose! R Q Tm hR1 hR2 hz hp _ hband hA _ using H
  have hmem : ∀ n ∈ reachPop j' m (predB m e) e, Q n ∈ ((Finset.range (2 ^ j)).filter fun q =>
      prog q < 2 ^ j ∧ BjDefinitions.FirstArrival j m (predB m e) (prog q)) ∪
        earlyU j m (predB m e) := by
    intro n hn
    have hq : Q n < 2 ^ j := lt_of_le_of_lt (by rw [prog_eq]; omega) (hp n hn)
    by_cases hlow : 48 * j < 10 * Tm n
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hp n hn,
        firstArrival_of (hA n hn) hlow (by have := hband n hn; omega)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, Tm n,
        by omega, hA n hn⟩)
  have hcard := card_le_of_label Q R hmem (fun n hn => ⟨hR1 n hn, hR2 n hn⟩)
    (lift_injective (fun n hn => (Finset.mem_filter.1 hn).2.1) hz)
  exact hcard.trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))

open Classical in
/-- The upper-clock population of `c = 4 predB m e + 1` at scale `j'` against `V_j(m,e)`. -/
theorem card_reach_le_V {j' j m e : ℕ} (hj : j' + 13125 ≤ j) (hs : Setup m e) :
    (reachPop j' m (4 * predB m e + 1) (e + 2)).card ≤
      13122 * (BjDefinitions.V j m e + (earlyV j m (4 * predB m e + 1)).card) := by
  have H : ∀ n ∈ reachPop j' m (4 * predB m e + 1) (e + 2), ∃ r q t, 1 ≤ r ∧ r ≤ 13122 ∧
      z q = 2 ^ r * shortcutStep n ∧ prog q < 2 ^ j ∧ 4 * prog q + 1 < 2 ^ j ∧
      100 * (t + 2) ≤ 484 * j ∧ ArrivesVia m (4 * predB m e + 1) (prog q) t ∧
      ArrivesVia m (4 * predB m e + 1) (4 * prog q + 1) (t + 2) := by
    intro n hn
    obtain ⟨hlt, hodd, hbig, hnm, hnc, s, hclk, hsc⟩ := Finset.mem_filter.1 hn
    have hA := arrives_of_reach hs.1 hs.2.1 (branch_facts (by have := hs.2.2.1.1; omega)
      hs.2.2.1.2.2).2.2.2 hs.2.2.2.2 hodd hnm hnc hsc
    rw [show s + (e + 1) + 1 = s + (e + 2) by omega] at hA
    exact lift_data' hj hodd hbig (Finset.mem_range.1 hlt) hclk hA
  choose! R Q Tm hR1 hR2 hz _ hc hband _ hA using H
  have hmem : ∀ n ∈ reachPop j' m (4 * predB m e + 1) (e + 2), Q n ∈
      ((Finset.range (2 ^ j)).filter fun q => 4 * prog q + 1 < 2 ^ j ∧
        BjDefinitions.FirstArrival j m (4 * predB m e + 1) (4 * prog q + 1)) ∪
        earlyV j m (4 * predB m e + 1) := by
    intro n hn
    have hq : Q n < 2 ^ j := lt_of_le_of_lt (by rw [prog_eq]; omega) (hc n hn)
    by_cases hlow : 48 * j < 10 * (Tm n + 2)
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, hc n hn,
        firstArrival_of (hA n hn) hlow (hband n hn)⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hq, Tm n + 2,
        by omega, hA n hn⟩)
  have hcard := card_le_of_label Q R hmem (fun n hn => ⟨hR1 n hn, hR2 n hn⟩)
    (lift_injective (fun n hn => (Finset.mem_filter.1 hn).2.1) hz)
  exact hcard.trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))

/-- Lau's input at `(m, e)`: both upper-clock branch populations have positive lower density. -/
def LauInput (m e : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℕ, ∀ j', J ≤ j' →
    δ * 2 ^ j' ≤ ((reachPop j' m (predB m e) e).card : ℝ) ∧
      δ * 2 ^ j' ≤ ((reachPop j' m (4 * predB m e + 1) (e + 2)).card : ℝ)

/-- The early-arrival input at `(m, e)`: the lifted starts that arrive by clock `4.8 j` are
`o(2^j)`. -/
def EarlyInput (m e : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j, J ≤ j →
    ((earlyU j m (predB m e)).card : ℝ) ≤ ε * 2 ^ j ∧
      ((earlyV j m (4 * predB m e + 1)).card : ℝ) ≤ ε * 2 ^ j

theorem pow_512_le {m j : ℕ} (hj : 512 * m ≤ j) : m ^ 512 ≤ 2 ^ j :=
  calc m ^ 512 ≤ (2 ^ m) ^ 512 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ (m * 512) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Under the two inputs, one pair keeps both branch counts at least `c 2^j` at every large
scale, so `M_j ≥ c 2^j` and `B_j ≥ c^2 4^j`. -/
theorem lower_density_of_inputs {m e : ℕ} (hs : Setup m e) (hL : LauInput m e)
    (hE : EarlyInput m e) :
    ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ j, J ≤ j →
      c * 2 ^ j ≤ (BjDefinitions.M j : ℝ) ∧ c ^ 2 * 4 ^ j ≤ (BjDefinitions.B j : ℝ) := by
  obtain ⟨δ, hδ, J1, hJ1⟩ := hL
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ 13125 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; positivity
  have hpowK : ∀ i : ℕ, (2 : ℝ) ^ (i + 13125) = 2 ^ i * K := fun i => by rw [pow_add, hK]
  clear hK
  have hD : (0 : ℝ) < 2 * 13122 * K := mul_pos (by norm_num) hKpos
  have hD0 : (2 : ℝ) * 13122 * K ≠ 0 := hD.ne'
  obtain ⟨c, hδc⟩ : ∃ c : ℝ, δ = 2 * 13122 * K * c := ⟨δ / (2 * 13122 * K), by field_simp⟩
  have hcpos : 0 < c := pos_of_mul_pos_right (hδc ▸ hδ) hD.le
  obtain ⟨J2, hJ2⟩ := hE c hcpos
  refine ⟨c, hcpos, J1 + 13125 + J2 + 512 * m, fun j hj => ?_⟩
  obtain ⟨j', hjj⟩ : ∃ j', j = j' + 13125 := ⟨j - 13125, by omega⟩
  have hpow : (2 : ℝ) ^ j = 2 ^ j' * K := by rw [hjj]; exact hpowK j'
  have hjj' : j' + 13125 ≤ j := by omega
  obtain ⟨hLb, hLc⟩ := hJ1 j' (by omega)
  obtain ⟨hEb, hEc⟩ := hJ2 j (by omega)
  have hcU : ((reachPop j' m (predB m e) e).card : ℝ) ≤ 13122 *
      ((BjDefinitions.U j m e : ℝ) + ((earlyU j m (predB m e)).card : ℝ)) := by
    exact_mod_cast card_reach_le_U hjj' hs
  have hcV : ((reachPop j' m (4 * predB m e + 1) (e + 2)).card : ℝ) ≤ 13122 *
      ((BjDefinitions.V j m e : ℝ) + ((earlyV j m (4 * predB m e + 1)).card : ℝ)) := by
    exact_mod_cast card_reach_le_V hjj' hs
  rw [hpow] at hEb hEc
  rw [hδc] at hLb hLc
  have hX : (2 : ℝ) * 13122 * K * c * 2 ^ j' = 2 * 13122 * (c * (2 ^ j' * K)) := by ring
  have hU : c * 2 ^ j ≤ (BjDefinitions.U j m e : ℝ) := by
    rw [hpow]; linarith
  have hV : c * 2 ^ j ≤ (BjDefinitions.V j m e : ℝ) := by
    rw [hpow]; linarith
  have hj512 : 512 * m ≤ j := by omega
  exact BjLowerBound.lower_bound_of_pair hcpos.le
    (mem_pairs_of hs.1 hs.2.1 hs.2.2.1 (pow_512_le hj512)) hU hV

/-- The reduction of n-a3364890cb. If Lau's and the early-arrival inputs hold at every `Setup`
pair, and `B_j = o(4^j)` or `M_j = o(2^j)` along an unbounded set of scales, then every positive
start reaches `1`. -/
theorem reachesOne_of_inputs (hinputs : ∀ m e, Setup m e → LauInput m e ∧ EarlyInput m e)
    (hsmall : (∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j, J ≤ j ∧ (BjDefinitions.B j : ℝ) ≤ ε * 4 ^ j) ∨
      ∀ ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ j, J ≤ j ∧ (BjDefinitions.M j : ℝ) ≤ ε * 2 ^ j)
    {n : ℕ} (hn : 0 < n) : ReachesOne n := by
  by_contra hfail
  obtain ⟨m, e, hs⟩ := exists_setup hn hfail
  obtain ⟨hL, hE⟩ := hinputs m e hs
  obtain ⟨c, hc, J, hJ⟩ := lower_density_of_inputs hs hL hE
  rcases hsmall with hB | hM
  · obtain ⟨j, hj, hBj⟩ := hB (c ^ 2 / 2) (by positivity) J
    have h4 : (0 : ℝ) < c ^ 2 * 4 ^ j := by positivity
    have := (hJ j hj).2
    linarith
  · obtain ⟨j, hj, hMj⟩ := hM (c / 2) (by positivity) J
    have h2 : (0 : ℝ) < c * 2 ^ j := by positivity
    have := (hJ j hj).1
    linarith

#print axioms CollatzConjecture.TwoBranchReduction.exists_setup
#print axioms CollatzConjecture.TwoBranchReduction.lift_data'
#print axioms CollatzConjecture.TwoBranchReduction.card_reach_le_U
#print axioms CollatzConjecture.TwoBranchReduction.card_reach_le_V
#print axioms CollatzConjecture.TwoBranchReduction.pow_512_le
#print axioms CollatzConjecture.TwoBranchReduction.lower_density_of_inputs
#print axioms CollatzConjecture.TwoBranchReduction.reachesOne_of_inputs

end CollatzConjecture.TwoBranchReduction
