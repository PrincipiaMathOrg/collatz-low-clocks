import Mathlib

/-! # Even-run coset count: `c + 3 ^ b * (3 ^ d - 1) * z ≡ 0 (mod 2 ^ n)`

Part lean-f2cc34e834c9, item 5 of findings n-1b967c5a34 (@svenullrich).

For `M = 2 ^ v * m` with `m` odd and `v ≤ n`, the solutions `z` of `2 ^ n ∣ c + M * z` are either
absent or exactly one coset of `2 ^ (n - v)`: given one solution `z0`,
`2 ^ n ∣ c + M * z ↔ 2 ^ (n - v) ∣ z - z0` (`coset_iff`). Among `z < 2 ^ n` there are at most
`2 ^ v` solutions (`card_solutions_le`).

With `M = 3 ^ b * (3 ^ d - 1)` and `v` the exact power of two in `3 ^ d - 1`, these are
`even_run_coset` and `even_run_card_le`; `even_run_coset_multiplicity` and
`even_run_card_le_multiplicity` state them with `v = multiplicity 2 (3 ^ d - 1)` (the 2-adic
valuation, as Mathlib now names it) for `d ≥ 1`. The case `v = n` is included. -/

namespace CollatzConjecture.EvenRunCosetCount

/-- The solutions of `2 ^ n ∣ c + M * z` form one coset of `2 ^ (n - v)` when `M = 2 ^ v * m`,
`m` odd. -/
theorem coset_iff {M m c z0 z : ℤ} {v n : ℕ} (hM : M = 2 ^ v * m) (hm : m % 2 = 1)
    (hvn : v ≤ n) (h0 : (2 : ℤ) ^ n ∣ c + M * z0) :
    (2 : ℤ) ^ n ∣ c + M * z ↔ (2 : ℤ) ^ (n - v) ∣ z - z0 := by
  have hn : (2 : ℤ) ^ n = 2 ^ v * 2 ^ (n - v) := by rw [← pow_add, Nat.add_sub_cancel' hvn]
  have hcop2 : IsCoprime (2 : ℤ) m := ⟨-(m / 2), 1, by omega⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (n - v)) m := hcop2.pow_left
  have key : c + M * z = (c + M * z0) + 2 ^ v * (m * (z - z0)) := by rw [hM]; ring
  constructor
  · intro h
    have h1 : (2 : ℤ) ^ n ∣ 2 ^ v * (m * (z - z0)) := by
      have h2 := dvd_sub h h0
      rwa [key, add_sub_cancel_left] at h2
    rw [hn] at h1
    have h3 : (2 : ℤ) ^ (n - v) ∣ m * (z - z0) :=
      (mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ v ≠ 0)).mp h1
    exact hcop.dvd_of_dvd_mul_left h3
  · intro h
    rw [key]
    apply dvd_add h0
    rw [hn]
    exact mul_dvd_mul_left _ (Dvd.dvd.mul_left h m)

/-- Two solutions are congruent modulo `2 ^ (n - v)`. -/
theorem solutions_congr {M m c z0 z : ℤ} {v n : ℕ} (hM : M = 2 ^ v * m) (hm : m % 2 = 1)
    (hvn : v ≤ n) (h0 : (2 : ℤ) ^ n ∣ c + M * z0) (h : (2 : ℤ) ^ n ∣ c + M * z) :
    (2 : ℤ) ^ (n - v) ∣ z - z0 :=
  (coset_iff hM hm hvn h0).mp h

/-- Among `z < 2 ^ n` there are at most `2 ^ v` solutions. -/
theorem card_solutions_le {M m c : ℤ} {v n : ℕ} (hM : M = 2 ^ v * m) (hm : m % 2 = 1)
    (hvn : v ≤ n) :
    ((Finset.range (2 ^ n)).filter (fun z : ℕ => (2 : ℤ) ^ n ∣ c + M * (z : ℤ))).card
      ≤ 2 ^ v := by
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ,
      S = (Finset.range (2 ^ n)).filter (fun z : ℕ => (2 : ℤ) ^ n ∣ c + M * (z : ℤ)) := ⟨_, rfl⟩
  rw [← hS]
  have mem : ∀ z, z ∈ S → z < 2 ^ n ∧ (2 : ℤ) ^ n ∣ c + M * (z : ℤ) := by
    intro z hz
    rw [hS, Finset.mem_filter, Finset.mem_range] at hz
    exact hz
  rcases S.eq_empty_or_nonempty with he | ⟨z0, hz0⟩
  · rw [he]; simp
  · have hz0' := (mem z0 hz0).2
    have hpos : 0 < 2 ^ (n - v) := by positivity
    have hcard : S.card ≤ (Finset.range (2 ^ v)).card := by
      apply Finset.card_le_card_of_injOn (fun z => z / 2 ^ (n - v))
      · intro z hz
        have hzS : z ∈ S := hz
        show z / 2 ^ (n - v) ∈ Finset.range (2 ^ v)
        rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hpos]
        calc z < 2 ^ n := (mem z hzS).1
          _ = 2 ^ v * 2 ^ (n - v) := by rw [← pow_add, Nat.add_sub_cancel' hvn]
      · intro z hz z' hz' hq
        have hzS : z ∈ S := hz
        have hzS' : z' ∈ S := hz'
        have hq' : z / 2 ^ (n - v) = z' / 2 ^ (n - v) := hq
        have d1 := (coset_iff hM hm hvn hz0').mp (mem z hzS).2
        have d2 := (coset_iff hM hm hvn hz0').mp (mem z' hzS').2
        have d3 : (2 : ℤ) ^ (n - v) ∣ (z' : ℤ) - z := by
          have h := dvd_sub d2 d1
          rwa [sub_sub_sub_cancel_right] at h
        have hmod : z ≡ z' [MOD 2 ^ (n - v)] :=
          (Nat.modEq_iff_dvd).mpr (by exact_mod_cast d3)
        have hmod' : z % 2 ^ (n - v) = z' % 2 ^ (n - v) := hmod
        calc z = 2 ^ (n - v) * (z / 2 ^ (n - v)) + z % 2 ^ (n - v) :=
              (Nat.div_add_mod z _).symm
          _ = 2 ^ (n - v) * (z' / 2 ^ (n - v)) + z' % 2 ^ (n - v) := by rw [hq', hmod']
          _ = z' := Nat.div_add_mod z' _
    rwa [Finset.card_range] at hcard

/-- `3 ^ b * (3 ^ d - 1) = 2 ^ v * m` with `m` odd, when `2 ^ v` exactly divides `3 ^ d - 1`. -/
theorem three_pow_form {d v : ℕ} (hv : 2 ^ v ∣ 3 ^ d - 1) (hv' : ¬ 2 ^ (v + 1) ∣ 3 ^ d - 1)
    (b : ℕ) : ∃ m : ℤ, m % 2 = 1 ∧ (3 : ℤ) ^ b * (3 ^ d - 1) = 2 ^ v * m := by
  obtain ⟨q, hq⟩ := hv
  have hq2 : q % 2 = 1 := by
    by_contra hne
    apply hv'
    have h0 : q % 2 = 0 := by omega
    obtain ⟨r, hr⟩ := Nat.dvd_of_mod_eq_zero h0
    exact ⟨r, by rw [hq, hr, pow_succ]; ring⟩
  have h1 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hz : ((3 : ℤ) ^ d - 1) = ((3 ^ d - 1 : ℕ) : ℤ) := by
    have h := Nat.cast_sub (R := ℤ) h1
    push_cast at h
    linarith
  obtain ⟨r, hr⟩ := Nat.odd_iff.mpr hq2
  have hodd : Odd ((3 : ℤ) ^ b * (q : ℤ)) :=
    (Odd.pow ⟨1, by norm_num⟩).mul ⟨(r : ℤ), by exact_mod_cast hr⟩
  refine ⟨3 ^ b * (q : ℤ), Int.odd_iff.mp hodd, ?_⟩
  rw [hz, hq]
  push_cast
  ring

/-- **Even-run coset.** With `v` the exact power of two in `3 ^ d - 1` and `v ≤ n`, the solutions
of `2 ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * z` form one coset of `2 ^ (n - v)`. -/
theorem even_run_coset {b d v n : ℕ} (hv : 2 ^ v ∣ 3 ^ d - 1) (hv' : ¬ 2 ^ (v + 1) ∣ 3 ^ d - 1)
    (hvn : v ≤ n) {c z0 z : ℤ} (h0 : (2 : ℤ) ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * z0) :
    (2 : ℤ) ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * z ↔ (2 : ℤ) ^ (n - v) ∣ z - z0 := by
  obtain ⟨m, hm, hM⟩ := three_pow_form hv hv' b
  exact coset_iff hM hm hvn h0

/-- **Even-run count.** Among `z < 2 ^ n` at most `2 ^ v` satisfy
`2 ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * z`. -/
theorem even_run_card_le {b d v n : ℕ} (hv : 2 ^ v ∣ 3 ^ d - 1)
    (hv' : ¬ 2 ^ (v + 1) ∣ 3 ^ d - 1) (hvn : v ≤ n) (c : ℤ) :
    ((Finset.range (2 ^ n)).filter
      (fun z : ℕ => (2 : ℤ) ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * (z : ℤ))).card ≤ 2 ^ v := by
  obtain ⟨m, hm, hM⟩ := three_pow_form hv hv' b
  exact card_solutions_le hM hm hvn

theorem three_pow_sub_one_ne_zero {d : ℕ} (hd : 1 ≤ d) : 3 ^ d - 1 ≠ 0 := by
  have h : 3 ^ 1 ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  omega

/-- `even_run_coset` with `v = multiplicity 2 (3 ^ d - 1)`, for `d ≥ 1`. -/
theorem even_run_coset_multiplicity {b d n : ℕ} (hd : 1 ≤ d)
    (hvn : multiplicity 2 (3 ^ d - 1) ≤ n)
    {c z0 z : ℤ} (h0 : (2 : ℤ) ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * z0) :
    (2 : ℤ) ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * z ↔
      (2 : ℤ) ^ (n - multiplicity 2 (3 ^ d - 1)) ∣ z - z0 :=
  even_run_coset ((multiplicity_dvd_iff_le (three_pow_sub_one_ne_zero hd)).mpr le_rfl)
    (fun h => by
      have h' := (multiplicity_dvd_iff_le (three_pow_sub_one_ne_zero hd)).mp h
      omega) hvn h0

/-- `even_run_card_le` with `v = multiplicity 2 (3 ^ d - 1)`, for `d ≥ 1`. -/
theorem even_run_card_le_multiplicity {b d n : ℕ} (hd : 1 ≤ d)
    (hvn : multiplicity 2 (3 ^ d - 1) ≤ n) (c : ℤ) :
    ((Finset.range (2 ^ n)).filter
      (fun z : ℕ => (2 : ℤ) ^ n ∣ c + 3 ^ b * (3 ^ d - 1) * (z : ℤ))).card
        ≤ 2 ^ multiplicity 2 (3 ^ d - 1) :=
  even_run_card_le ((multiplicity_dvd_iff_le (three_pow_sub_one_ne_zero hd)).mpr le_rfl)
    (fun h => by
      have h' := (multiplicity_dvd_iff_le (three_pow_sub_one_ne_zero hd)).mp h
      omega) hvn c

#print axioms even_run_coset
#print axioms even_run_card_le
#print axioms even_run_coset_multiplicity
#print axioms even_run_card_le_multiplicity

end CollatzConjecture.EvenRunCosetCount
