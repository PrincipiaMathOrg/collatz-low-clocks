import Collatz.Community.Ledger.TwoBranchSkeleton

/-!
# Counting the subfamily lift of n-a3364890cb

`TwoBranchSkeleton.bj_lift` lifts one start of scale `j'` to starts `p q` and `4 p q + 1` of scale
`j ≥ j' + 13125` that reach the persistent minimum `m` through the same branch, within the upper clock
of `BjDefinitions`. This file counts. For a finite population `S` of odd starts `n < 2^j'` with
`n ≥ 5011` that first arrive at `m` through the branch (`Pop`):

* `card_le_U`: `#S ≤ 13122 (U_j(m,e) + #earlyU)` for the branch `b = predB m e`,
* `card_le_V`: `#S ≤ 13122 (V_j(m,e) + #earlyV)` for the branch `c = 4 b + 1`,

where `earlyU`, `earlyV` are the starts `q < 2^j` whose lifted start reaches `m` through the branch
already by clock `4.8 j`. The factor `13122` is the number of exponents in `TwoBranchSkeleton`: the
lift is at most 13122-to-one (it is not injective, `TwoBranchSkeleton.same_start`).

So a population of size `δ 2^j'` at scale `j'` gives `U_j, V_j ≥ δ 2^(j - 13125) / 13122` minus the
early sets. Bounding the early sets by `o(2^j)` is the lower-clock (Inselmann) input of
n-a3364890cb and n-99928fe75d. It is not formalized here, and neither is Lau's population bound.
-/

namespace CollatzConjecture.TwoBranchLiftCount

open Function CollatzConjecture.TwoBranchSkeleton
open BjDefinitions (prog FirstArrival predB)

/-- A start of scale `j'` in the population of the branch `b`. -/
def Pop (j' m b n : ℕ) : Prop :=
  n % 2 = 1 ∧ 5011 ≤ n ∧ n < 2 ^ j' ∧ FirstArrival j' m b n ∧ n ≠ b

open Classical in
/-- Starts `q < 2^j` whose `p q` reaches `m` through `b` by clock `4.8 j`. -/
noncomputable def earlyU (j m b : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j)).filter fun q => ∃ t, 10 * t ≤ 48 * j ∧ ArrivesVia m b (prog q) t

open Classical in
/-- Starts `q < 2^j` whose `4 p q + 1` reaches `m` through `c` by clock `4.8 j`. -/
noncomputable def earlyV (j m c : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ j)).filter fun q =>
    ∃ t, 10 * t ≤ 48 * j ∧ ArrivesVia m c (4 * prog q + 1) t

/-- An injection into `T × [1, 13122]` bounds `#S` by `13122 #T`. -/
theorem card_le_of_label {S T : Finset ℕ} (f g : ℕ → ℕ) (hf : ∀ n ∈ S, f n ∈ T)
    (hg : ∀ n ∈ S, 1 ≤ g n ∧ g n ≤ 13122)
    (hinj : ∀ n ∈ S, ∀ n' ∈ S, f n = f n' → g n = g n' → n = n') :
    S.card ≤ 13122 * T.card := by
  have h := Finset.card_le_card_of_injOn (fun n => (f n, g n)) (t := T ×ˢ Finset.Icc 1 13122)
    (by
      intro n hn
      exact Finset.mem_product.2 ⟨hf n (Finset.mem_coe.1 hn),
        Finset.mem_Icc.2 (hg n (Finset.mem_coe.1 hn))⟩)
    (by
      intro n hn n' hn' h
      exact hinj n (Finset.mem_coe.1 hn) n' (Finset.mem_coe.1 hn') (Prod.ext_iff.1 h).1
        (Prod.ext_iff.1 h).2)
  rw [Finset.card_product, Nat.card_Icc] at h
  omega

theorem step_inj_odd {n n' : ℕ} (hn : n % 2 = 1) (hn' : n' % 2 = 1)
    (h : shortcutStep n = shortcutStep n') : n = n' := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', n' = 2 * k' + 1 := ⟨n' / 2, by omega⟩
  rw [shortcutStep_two_mul_add_one, shortcutStep_two_mul_add_one] at h
  omega

/-- The lift of one start, with its exponent `r` and the clock `t` of `p q`. -/
theorem lift_data {j' j m b n : ℕ} (hj : j' + 13125 ≤ j) (hn : Pop j' m b n) :
    ∃ r q t, 1 ≤ r ∧ r ≤ 13122 ∧ z q = 2 ^ r * shortcutStep n ∧ prog q < 2 ^ j ∧
      4 * prog q + 1 < 2 ^ j ∧ 100 * (t + 2) ≤ 484 * j ∧ ArrivesVia m b (prog q) t ∧
      ArrivesVia m b (4 * prog q + 1) (t + 2) := by
  obtain ⟨hodd, hbig, hlt, hF, hnb⟩ := hn
  obtain ⟨t0, -, h2, hA⟩ := arrivesVia_of_firstArrival hF hnb
  obtain ⟨r, q, hr1, hr2, hz, hAp, hAc, hpc, hsize⟩ := lift_arrival hodd hbig hA
  have hN : 2 ^ 13125 * n ≤ 2 ^ j := by
    calc 2 ^ 13125 * n ≤ 2 ^ 13125 * 2 ^ j' := Nat.mul_le_mul_left _ hlt.le
      _ = 2 ^ (13125 + j') := (pow_add _ _ _).symm
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 4 * prog q + 1 < 2 ^ j := lt_of_lt_of_le hsize hN
  exact ⟨r, q, t0 + r, hr1, hr2, hz, lt_trans hpc hc, hc, by omega, hAp, hAc⟩

theorem lift_injective {S : Finset ℕ} {R Q : ℕ → ℕ} (hodd : ∀ n ∈ S, n % 2 = 1)
    (hz : ∀ n ∈ S, z (Q n) = 2 ^ R n * shortcutStep n) :
    ∀ n ∈ S, ∀ n' ∈ S, Q n = Q n' → R n = R n' → n = n' := by
  intro n hn n' hn' hQ hR
  apply step_inj_odd (hodd n hn) (hodd n' hn')
  have h1 := hz n hn
  have h2 := hz n' hn'
  rw [hQ, hR] at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (h1.symm.trans h2)

open Classical in
/-- The population of the branch `b = predB m e` at scale `j'` is at most `13122` times
`U_j(m,e)` plus the early starts, for `j ≥ j' + 13125`. -/
theorem card_le_U {j' j m e : ℕ} (hj : j' + 13125 ≤ j) (S : Finset ℕ)
    (hS : ∀ n ∈ S, Pop j' m (predB m e) n) :
    S.card ≤ 13122 * (BjDefinitions.U j m e + (earlyU j m (predB m e)).card) := by
  have H : ∀ n ∈ S, ∃ r q t, 1 ≤ r ∧ r ≤ 13122 ∧ z q = 2 ^ r * shortcutStep n ∧
      prog q < 2 ^ j ∧ 4 * prog q + 1 < 2 ^ j ∧ 100 * (t + 2) ≤ 484 * j ∧
      ArrivesVia m (predB m e) (prog q) t ∧ ArrivesVia m (predB m e) (4 * prog q + 1) (t + 2) :=
    fun n hn => lift_data hj (hS n hn)
  choose! R Q Tm hR1 hR2 hz hp _ hband hA _ using H
  have hU : BjDefinitions.U j m e = ((Finset.range (2 ^ j)).filter fun q =>
      prog q < 2 ^ j ∧ FirstArrival j m (predB m e) (prog q)).card := rfl
  have hmem : ∀ n ∈ S, Q n ∈ ((Finset.range (2 ^ j)).filter fun q =>
      prog q < 2 ^ j ∧ FirstArrival j m (predB m e) (prog q)) ∪ earlyU j m (predB m e) := by
    intro n hn
    have hq : Q n < 2 ^ j := lt_of_le_of_lt (by rw [prog_eq]; omega) (hp n hn)
    by_cases hlow : 48 * j < 10 * Tm n
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.2 hq, hp n hn,
        firstArrival_of (hA n hn) hlow (by have := hband n hn; omega)⟩
    · apply Finset.mem_union_right
      unfold earlyU
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.2 hq, Tm n, by omega, hA n hn⟩
  have hcard := card_le_of_label Q R hmem (fun n hn => ⟨hR1 n hn, hR2 n hn⟩)
    (lift_injective (fun n hn => (hS n hn).1) hz)
  rw [hU]
  exact hcard.trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))

open Classical in
/-- The population of the branch `c = 4 predB m e + 1` at scale `j'` is at most `13122` times
`V_j(m,e)` plus the early starts, for `j ≥ j' + 13125`. -/
theorem card_le_V {j' j m e : ℕ} (hj : j' + 13125 ≤ j) (S : Finset ℕ)
    (hS : ∀ n ∈ S, Pop j' m (4 * predB m e + 1) n) :
    S.card ≤ 13122 * (BjDefinitions.V j m e + (earlyV j m (4 * predB m e + 1)).card) := by
  have H : ∀ n ∈ S, ∃ r q t, 1 ≤ r ∧ r ≤ 13122 ∧ z q = 2 ^ r * shortcutStep n ∧
      prog q < 2 ^ j ∧ 4 * prog q + 1 < 2 ^ j ∧ 100 * (t + 2) ≤ 484 * j ∧
      ArrivesVia m (4 * predB m e + 1) (prog q) t ∧
      ArrivesVia m (4 * predB m e + 1) (4 * prog q + 1) (t + 2) :=
    fun n hn => lift_data hj (hS n hn)
  choose! R Q Tm hR1 hR2 hz _ hc hband _ hA using H
  have hV : BjDefinitions.V j m e = ((Finset.range (2 ^ j)).filter fun q =>
      4 * prog q + 1 < 2 ^ j ∧ FirstArrival j m (4 * predB m e + 1) (4 * prog q + 1)).card := rfl
  have hmem : ∀ n ∈ S, Q n ∈ ((Finset.range (2 ^ j)).filter fun q =>
      4 * prog q + 1 < 2 ^ j ∧ FirstArrival j m (4 * predB m e + 1) (4 * prog q + 1)) ∪
        earlyV j m (4 * predB m e + 1) := by
    intro n hn
    have hq : Q n < 2 ^ j := lt_of_le_of_lt (by rw [prog_eq]; omega) (hc n hn)
    by_cases hlow : 48 * j < 10 * (Tm n + 2)
    · apply Finset.mem_union_left
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.2 hq, hc n hn, firstArrival_of (hA n hn) hlow (hband n hn)⟩
    · apply Finset.mem_union_right
      unfold earlyV
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.2 hq, Tm n + 2, by omega, hA n hn⟩
  have hcard := card_le_of_label Q R hmem (fun n hn => ⟨hR1 n hn, hR2 n hn⟩)
    (lift_injective (fun n hn => (hS n hn).1) hz)
  rw [hV]
  exact hcard.trans (Nat.mul_le_mul_left _ (Finset.card_union_le _ _))

#print axioms CollatzConjecture.TwoBranchLiftCount.card_le_of_label
#print axioms CollatzConjecture.TwoBranchLiftCount.step_inj_odd
#print axioms CollatzConjecture.TwoBranchLiftCount.lift_data
#print axioms CollatzConjecture.TwoBranchLiftCount.lift_injective
#print axioms CollatzConjecture.TwoBranchLiftCount.card_le_U
#print axioms CollatzConjecture.TwoBranchLiftCount.card_le_V

end CollatzConjecture.TwoBranchLiftCount
