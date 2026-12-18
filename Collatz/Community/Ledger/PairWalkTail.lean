import Mathlib

/-!
# Pair-walk tail pieces: reflection bound and even-gap

lean-g, 2026-12-16, lean-bcac3d03b029 stage 1 (parts (b) and (c);
part (a) steering length `L(m) <= 7 * log |m| + 10` is NOT proved
here and the part stays open for it; cf. lean-d5801b238ecc
branch-by-mod-4 steering stage).

(b) Simple-random-walk reflection identity in counting form.
`endpointCount u z` is the number of unrestricted length-`u`
`+-1` paths with displacement `z`, defined by the Pascal
recursion.  `stayCount u d` is the number of length-`u` paths
starting at height `d` that stay `> 0` at every step (the
endpoint may be anywhere `> 0`), defined by the boundary
recursion.  Then for every `u` and `d : Nat`,

`stayCount u d = sum_{z=1-d}^{d} endpointCount u z`

(the sum is over the `2 * d` integers `1 - d, ..., d`), hence
`stayCount u d <= 2 * d * M` whenever every endpoint count is at
most `M`; in particular the `d = 1` and `d = 2` bounds
`stayCount u 1 <= 2 * M` and `stayCount u 2 <= 4 * M` of the
delegate.  This is the counting form of
`P_d(T_0 > u) = sum_{z=1-d}^{d} p_u(z)`; no probability assembly
is claimed.

(c) Even-gap: every nonzero natural `n` is `2 ^ v * u` with `u`
odd (so the halving run length at even gap is exactly `v`, since
`n / 2 ^ v = u`), and `2 ^ v <= n`; integer form
`2 ^ v <= |m|` for `m != 0`.

Scope: deterministic counting/arithmetic only; no steering
length, survival tail, probability, S-cover/StepOnS, Q(B),
callback or ChartAsk claim.
-/

namespace CollatzConjecture.PairWalkTail

/-- Number of unrestricted length-`u` paths with displacement
`z`, by Pascal recursion. -/
def endpointCount : ℕ → ℤ → ℕ
  | 0, z => if z = 0 then 1 else 0
  | u + 1, z => endpointCount u (z - 1) + endpointCount u (z + 1)

/-- Number of length-`u` paths starting at height `d` staying
`> 0`, by boundary recursion. -/
def stayCount : ℕ → ℤ → ℕ
  | 0, d => if 0 < d then 1 else 0
  | u + 1, d => if 0 < d then stayCount u (d + 1) + stayCount u (d - 1)
      else 0

/-- Reflection sum over the `2 * d` endpoints `1 - d, ..., d`. -/
def reflectionSum (u d : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * d), endpointCount u ((i : ℤ) - (d : ℤ) + 1)

theorem reflectionSum_zero (u : ℕ) : reflectionSum u 0 = 0 := by
  simp [reflectionSum]

/-- (b) Reflection identity in counting form, all `d`. -/
theorem stayCount_eq_reflectionSum : ∀ (u d : ℕ),
    stayCount u (d : ℤ) = reflectionSum u d := by
  intro u
  induction u with
  | zero =>
    intro d
    rcases d with _ | m
    · simp [stayCount, reflectionSum]
    · have hstay : stayCount 0 ((m + 1 : ℕ) : ℤ) = 1 := by
        simp [stayCount]
      rw [hstay]
      unfold reflectionSum
      have hterm : ∀ i ∈ Finset.range (2 * (m + 1)),
          endpointCount 0 ((i : ℤ) - ((m + 1 : ℕ) : ℤ) + 1)
            = if i = m then 1 else 0 := by
        intro i _
        unfold endpointCount
        by_cases hi : i = m
        · subst hi
          simp
        · have hne : (i : ℤ) - ((m : ℤ) + 1) + 1 ≠ 0 := by
            intro h
            apply hi
            have h2 : (i : ℤ) = (m : ℤ) := by linarith
            exact_mod_cast h2
          simp [hne, hi]
      rw [Finset.sum_congr rfl hterm]
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb
        simp [hb]
      · intro hmem
        simp at hmem
        omega
  | succ u ih =>
    intro d
    rcases d with _ | m
    · simp [stayCount, reflectionSum]
    · have hstay : stayCount (u + 1) ((m + 1 : ℕ) : ℤ)
          = stayCount u ((m + 2 : ℕ) : ℤ) + stayCount u (m : ℤ) := by
        have hpos : (0 : ℤ) < ((m + 1 : ℕ) : ℤ) := by positivity
        simp only [stayCount, if_pos hpos]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      rw [hstay, ih (m + 2), ih m]
      -- Range-sum algebra: both sides expand to the same
      -- `2 * m + 2` interior terms plus boundary terms
      -- `endpointCount u (m + 1)` and `endpointCount u (m + 2)`.
      have hleft : reflectionSum (u + 1) (m + 1)
          = (∑ i ∈ Finset.range (2 * m + 2),
              endpointCount u ((i : ℤ) - (m : ℤ) - 1))
            + ∑ i ∈ Finset.range (2 * m + 2),
              endpointCount u ((i : ℤ) - (m : ℤ) + 1) := by
        unfold reflectionSum
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [endpointCount]
        congr 1 <;> congr 1 <;> push_cast <;> ring
      have hright1 : reflectionSum u (m + 2)
          = (∑ i ∈ Finset.range (2 * m + 2),
              endpointCount u ((i : ℤ) - (m : ℤ) - 1))
            + endpointCount u ((m : ℤ) + 1)
            + endpointCount u ((m : ℤ) + 2) := by
        unfold reflectionSum
        have h2 : 2 * (m + 2) = (2 * m + 2) + 2 := by ring
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
        have e1 : ((2 * m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) + 1
            = (m : ℤ) + 1 := by push_cast; ring
        have e2 : ((2 * m + 2 + 1 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) + 1
            = (m : ℤ) + 2 := by push_cast; ring
        rw [e1, e2]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          push_cast
          ring
      have hright2 : (∑ i ∈ Finset.range (2 * m + 2),
            endpointCount u ((i : ℤ) - (m : ℤ) + 1))
          = reflectionSum u m
            + endpointCount u ((m : ℤ) + 1)
            + endpointCount u ((m : ℤ) + 2) := by
        unfold reflectionSum
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have e1 : ((2 * m : ℕ) : ℤ) - (m : ℤ) + 1 = (m : ℤ) + 1 := by
          push_cast; ring
        have e2 : ((2 * m + 1 : ℕ) : ℤ) - (m : ℤ) + 1
            = (m : ℤ) + 2 := by push_cast; ring
        rw [e1, e2]
      rw [hleft, hright1, hright2]
      omega

/-- (b) bound: staying count at most `2 * d` times a uniform
endpoint-count bound. -/
theorem stayCount_le {u d M : ℕ}
    (hM : ∀ z : ℤ, endpointCount u z ≤ M) :
    stayCount u (d : ℤ) ≤ 2 * d * M := by
  rw [stayCount_eq_reflectionSum]
  unfold reflectionSum
  calc (∑ i ∈ Finset.range (2 * d),
        endpointCount u ((i : ℤ) - (d : ℤ) + 1))
      ≤ ∑ _i ∈ Finset.range (2 * d), M :=
        Finset.sum_le_sum fun i _ => hM _
    _ = 2 * d * M := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

theorem stayCount_one_le {u M : ℕ}
    (hM : ∀ z : ℤ, endpointCount u z ≤ M) :
    stayCount u 1 ≤ 2 * M := by
  have h := stayCount_le (d := 1) hM
  simpa using h

theorem stayCount_two_le {u M : ℕ}
    (hM : ∀ z : ℤ, endpointCount u z ≤ M) :
    stayCount u 2 ≤ 4 * M := by
  have h := stayCount_le (d := 2) hM
  simpa using h

/-- (c) Every nonzero natural is `2 ^ v * u` with `u` odd. -/
theorem exists_two_pow_mul_odd : ∀ n : ℕ, n ≠ 0 →
    ∃ v u : ℕ, Odd u ∧ n = 2 ^ v * u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, hm⟩ := heven
      have hm0 : m ≠ 0 := by
        intro h
        apply hn
        rw [hm, h]
      have hmlt : m < n := by omega
      obtain ⟨v, u, hu, hmu⟩ := ih m hmlt hm0
      refine ⟨v + 1, u, hu, ?_⟩
      have h2 : n = 2 * m := by omega
      rw [h2, hmu]
      ring
    · exact ⟨0, n, hodd, by simp⟩

/-- (c) Halving run length: `n / 2 ^ v` is the odd part, and
`2 ^ v <= n`. -/
theorem two_pow_le_and_div_odd {n : ℕ} (hn : n ≠ 0) :
    ∃ v : ℕ, Odd (n / 2 ^ v) ∧ 2 ^ v ≤ n ∧ n = 2 ^ v * (n / 2 ^ v) := by
  obtain ⟨v, u, hu, hnu⟩ := exists_two_pow_mul_odd n hn
  have hpow_pos : 0 < 2 ^ v := by positivity
  have hdiv : n / 2 ^ v = u := by
    rw [hnu]
    exact Nat.mul_div_cancel_left u hpow_pos
  refine ⟨v, hdiv.symm ▸ hu, ?_, ?_⟩
  · rw [hnu]
    have hu_pos : 0 < u := hu.pos
    calc 2 ^ v = 2 ^ v * 1 := by ring
      _ ≤ 2 ^ v * u := Nat.mul_le_mul_left _ hu_pos
  · rw [hdiv]
    exact hnu

/-- (c) Integer form: `2 ^ v <= |m|` for the exact halving
exponent of a nonzero integer. -/
theorem exists_two_pow_le_abs {m : ℤ} (hm : m ≠ 0) :
    ∃ v : ℕ, Odd (m.natAbs / 2 ^ v) ∧ (2 : ℤ) ^ v ≤ |m| := by
  have hn : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm
  obtain ⟨v, hodd, hle, -⟩ := two_pow_le_and_div_odd hn
  refine ⟨v, hodd, ?_⟩
  have hcast : ((2 ^ v : ℕ) : ℤ) ≤ (m.natAbs : ℤ) := by
    exact_mod_cast hle
  simpa using hcast

end CollatzConjecture.PairWalkTail
