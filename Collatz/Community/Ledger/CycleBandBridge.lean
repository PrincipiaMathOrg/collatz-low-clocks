import Collatz.Basic
import Collatz.Community.Ledger.CycleBandFinite

/-!
# Cycle band for `collatzStep`: bounded-ratio cycles have bounded minimum (conditional)

This links `cycle_min_bounded` (module `CycleBandFinite`, band variant of @anton's note
n-683328858e) to the project's map `collatzStep` and to the shape of the open step
`NoNontrivialCycle`.

`oddStates_of_cycle` extracts the odd states `x i` of a `collatzStep` cycle `collatzStep^[p] n = n`
whose minimum is `n`. It uses the accelerated map `acc y = (3y+1)/2^ev y` and the minimal period
`k` of `n` under `acc`, so the states in a period are distinct. Every `x i` and every
`3 x i + 1` is visited by the `collatzStep` orbit of `n`.

`collatz_cycle_min_bounded`: assume `LinearFormBound23` (Chudnovsky's Cor. 1.2 at `(2,3)`,
exponent `2.01`; an explicit hypothesis, not proved here). For `3 ≤ R` with `R^7 < 8957952`
(`R < 9.845`) there is `M₀` such that every positive periodic point `n` of `collatzStep` that is
the minimum of its cycle, with every element of the cycle at most `R n`, satisfies `n ≤ M₀`.
The largest element of a `collatzStep` cycle is `3 x + 1` for its largest odd state `x`, so the
odd states satisfy `x ≤ (R/3) n`, and `(R/3)^7 < 4096` is the hypothesis of `cycle_min_bounded`.
For the shortcut map the same condition reads `max ≤ R' min` with `R' = R/2 < 4.922`.
-/

namespace CollatzConjecture.CycleBand

/-- The exponent of `2` in `3 * y + 1`. -/
def ev (y : ℕ) : ℕ := (3 * y + 1).factorization 2

/-- The accelerated (odd-to-odd) map: `3 * y + 1` with all factors of `2` removed. -/
def acc (y : ℕ) : ℕ := (3 * y + 1) / 2 ^ ev y

theorem pow_ev_mul_acc (y : ℕ) : 2 ^ ev y * acc y = 3 * y + 1 :=
  Nat.ordProj_mul_ordCompl_eq_self (3 * y + 1) 2

theorem acc_odd (y : ℕ) : Odd (acc y) := by
  have h : ¬ 2 ∣ acc y := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h)

theorem step_of_odd {y : ℕ} (hy : Odd y) : collatzStep y = 3 * y + 1 := by
  show (if Even y then y / 2 else 3 * y + 1) = 3 * y + 1
  split_ifs with h
  · exact absurd hy (Nat.not_odd_iff_even.mpr h)
  · rfl

theorem step_two_mul (z : ℕ) : collatzStep (2 * z) = z := by
  show (if Even (2 * z) then 2 * z / 2 else 3 * (2 * z) + 1) = z
  split_ifs with h
  · omega
  · exact absurd (even_two_mul z) h

theorem iterate_pow_mul (j z : ℕ) : collatzStep^[j] (2 ^ j * z) = z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, pow_succ, mul_comm (2 ^ j) 2, mul_assoc, step_two_mul, ih]

theorem iterate_pow_add_mul (j m z : ℕ) : collatzStep^[j] (2 ^ (j + m) * z) = 2 ^ m * z := by
  rw [pow_add, mul_assoc, iterate_pow_mul]

theorem iterate_ev_succ {y : ℕ} (hy : Odd y) : collatzStep^[ev y + 1] y = acc y := by
  rw [Function.iterate_succ_apply, step_of_odd hy, ← pow_ev_mul_acc y, iterate_pow_mul]

theorem iterate_inter_even {y : ℕ} (hy : Odd y) (r : ℕ) (hr : r < ev y) :
    Even (collatzStep^[r + 1] y) := by
  rw [Function.iterate_succ_apply, step_of_odd hy, ← pow_ev_mul_acc y]
  obtain ⟨m, hm⟩ : ∃ m, ev y = r + (m + 1) := ⟨ev y - r - 1, by omega⟩
  rw [hm, iterate_pow_add_mul, pow_succ, mul_comm (2 ^ m) 2, mul_assoc]
  exact even_two_mul _

theorem odd_iterate_reach (s : ℕ) : ∀ y, Odd y → Odd (collatzStep^[s] y) →
    ∃ i, collatzStep^[s] y = acc^[i] y ∧ (0 < s → 0 < i) := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro y hy hs
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · exact ⟨0, rfl, fun h => absurd h (lt_irrefl 0)⟩
    · by_cases hlt : s < ev y + 1
      · exfalso
        obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
        exact (Nat.not_even_iff_odd.mpr hs) (iterate_inter_even hy r (by omega))
      · obtain ⟨s', rfl⟩ : ∃ s', s = s' + (ev y + 1) := ⟨s - (ev y + 1), by omega⟩
        have hstep : collatzStep^[s' + (ev y + 1)] y = collatzStep^[s'] (acc y) := by
          rw [Function.iterate_add_apply, iterate_ev_succ hy]
        rw [hstep] at hs ⊢
        obtain ⟨i, hi, -⟩ := ih s' (by omega) (acc y) (acc_odd y) hs
        refine ⟨i + 1, ?_, fun _ => Nat.succ_pos i⟩
        rw [hi, Function.iterate_succ_apply]

theorem odd_of_cycle_min {n : ℕ} (hn : 0 < n) (hmin : ∀ j, n ≤ collatzStep^[j] n) : Odd n := by
  rcases Nat.even_or_odd n with he | ho
  · exfalso
    have h1 := hmin 1
    have h2 : collatzStep n = n / 2 := by
      show (if Even n then n / 2 else 3 * n + 1) = n / 2
      simp [he]
    rw [Function.iterate_one, h2] at h1
    omega
  · exact ho

theorem acc_iterate_odd {n : ℕ} (hn : Odd n) (i : ℕ) : Odd (acc^[i] n) := by
  cases i with
  | zero => exact hn
  | succ i => rw [Function.iterate_succ_apply']; exact acc_odd _

theorem reach_acc_iterate {n : ℕ} (hn : Odd n) (i : ℕ) :
    ∃ t, collatzStep^[t] n = acc^[i] n := by
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨(ev (acc^[i] n) + 1) + t, ?_⟩
    rw [Function.iterate_add_apply, ht, iterate_ev_succ (acc_iterate_odd hn i),
      Function.iterate_succ_apply']

theorem reach_acc_iterate_succ {n : ℕ} (hn : Odd n) (i : ℕ) :
    ∃ t, collatzStep^[t] n = 3 * acc^[i] n + 1 := by
  obtain ⟨t, ht⟩ := reach_acc_iterate hn i
  refine ⟨t + 1, ?_⟩
  rw [Function.iterate_succ_apply', ht, step_of_odd (acc_iterate_odd hn i)]

theorem acc_periodic_of_cycle {n p : ℕ} (hn : Odd n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) : n ∈ Function.periodicPts acc := by
  have hodd : Odd (collatzStep^[p] n) := by rw [hcyc]; exact hn
  obtain ⟨i, hi, hipos⟩ := odd_iterate_reach p n hn hodd
  refine Function.mk_mem_periodicPts (hipos hp) ?_
  show acc^[i] n = n
  rw [← hi, hcyc]

theorem oddStates_of_cycle {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hcyc : collatzStep^[p] n = n) (hmin : ∀ j, n ≤ collatzStep^[j] n) :
    ∃ (x e : ℕ → ℕ) (k : ℕ), 0 < k ∧ (∀ i, Odd (x i)) ∧
      (∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) ∧ (∀ i, x (i + k) = x i) ∧
      (∀ i < k, ∀ j < k, x i = x j → i = j) ∧ x 0 = n ∧
      (∀ i, ∃ t, collatzStep^[t] n = x i) ∧ (∀ i, ∃ t, collatzStep^[t] n = 3 * x i + 1) := by
  have hodd : Odd n := odd_of_cycle_min hn hmin
  have hper : n ∈ Function.periodicPts acc := acc_periodic_of_cycle hodd hp hcyc
  refine ⟨fun i => acc^[i] n, fun i => ev (acc^[i] n), Function.minimalPeriod acc n,
    Function.minimalPeriod_pos_of_mem_periodicPts hper, acc_iterate_odd hodd, ?_, ?_, ?_, rfl,
    reach_acc_iterate hodd, reach_acc_iterate_succ hodd⟩
  · intro i
    simp only
    rw [Function.iterate_succ_apply', pow_ev_mul_acc]
  · intro i
    simp only
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
  · intro i hi j hj hij
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj hij

/-- **Bounded-ratio `collatzStep` cycles have bounded minimum**, assuming `LinearFormBound23`.
For `3 ≤ R` with `R^7 < 8957952` there is `M₀` such that every positive periodic point `n` that
is the minimum of its cycle, with all cycle elements at most `R n`, satisfies `n ≤ M₀`. -/
theorem collatz_cycle_min_bounded (hLF : LinearFormBound23) {R : ℝ} (hR3 : 3 ≤ R)
    (hR : R ^ 7 < 8957952) :
    ∃ M₀ : ℕ, ∀ n p : ℕ, 0 < n → 0 < p → collatzStep^[p] n = n →
      (∀ j, n ≤ collatzStep^[j] n) → (∀ j, (collatzStep^[j] n : ℝ) ≤ R * n) → n ≤ M₀ := by
  have hΛ : (R / 3) ^ 7 < 4096 := by
    rw [div_pow, div_lt_iff₀ (by norm_num)]
    norm_num
    linarith
  obtain ⟨M₀, hM⟩ := cycle_min_bounded hLF (Λ := R / 3) (by linarith) hΛ
  refine ⟨M₀, fun n p hn hp hcyc hmin hmax => ?_⟩
  obtain ⟨x, e, k, hk, hodd, hedge, hper, hinj, hx0, hvis, hvis3⟩ :=
    oddStates_of_cycle hn hp hcyc hmin
  have h := hM x e k hk hodd hedge hper hinj ?_ ?_
  · rwa [hx0] at h
  · intro i
    obtain ⟨t, ht⟩ := hvis i
    rw [hx0, ← ht]
    exact hmin t
  · intro i
    obtain ⟨t, ht⟩ := hvis3 i
    have h1 := hmax t
    rw [ht] at h1
    push_cast at h1
    rw [hx0]
    linarith

end CollatzConjecture.CycleBand

#print axioms CollatzConjecture.CycleBand.oddStates_of_cycle
#print axioms CollatzConjecture.CycleBand.collatz_cycle_min_bounded
