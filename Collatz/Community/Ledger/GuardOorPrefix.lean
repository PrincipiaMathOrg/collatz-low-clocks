import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Size

/-!
# Guard forces the oor parity prefix

Formalization of tcejvan19's guard/oor mechanism (notes `n-9d8a5a4fa0`
and `n-ccbb17ee9c`). This is verification/formalization of someone
else's argument, not a new mechanism. Neither row-314 callback is
discharged; Collatz is not proved. The frequency/density measurements
in the source notes are not formalized here.

For `n(k) = 39 + 576k` and `t(k) = 17 + 243k` one has the exact
identity `27 * n(k) + 35 = 64 * t(k)`. Hence a guard condition
`2^L ∣ t(k)` forces the first `L + 6` parities of the shortcut orbit
of `n(k)` to be `OOOE` followed by `L + 2` odds. The endpoint after
those `L + 6` steps is `3^(L+2) * u - 1` where `t(k) = 2^L * u`;
this is the exact form of the height surplus
`log₂(3^(L+5) / 2^(L+6)) = (L+5) * log₂ 3 - (L+6) ≈ 0.585L + 1.925`.
Consequently `oorWitness` (every iterate up to `Nat.size n(k)` is at
least `n(k)`, the definition in `n-9d8a5a4fa0`) is guaranteed under
the exact integer size condition `2^(Nat.size n(k)) ≤ 216 * 3^L`,
which is slightly stronger than the source's rounded
`size < 1.585L + 7.92`.

Explicit remaining links: identification of `step`/`OorWitness` with
the canonical ledger definitions, any guard-conditioned Paid
supplier using this prefix, StepOnS `Q(B)` composition, and both
callbacks.
-/

namespace GuardOorPrefix

/-- The shortcut step on naturals. -/
def step (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- The last-family source `n(k) = 39 + 576k = 4 * B(k) - 1`. -/
def nOf (k : ℕ) : ℕ := 39 + 576 * k

/-- The guard parameter `t(k) = 17 + 243k`. -/
def tOf (k : ℕ) : ℕ := 17 + 243 * k

/-- The buyer `B(k) = 10 + 144k`, so `nOf k = 4 * buyerB k - 1`. -/
def buyerB (k : ℕ) : ℕ := 10 + 144 * k

/-- `oorWitness` as defined in `n-9d8a5a4fa0`: every shortcut iterate
up to `Nat.size n(k)` stays at least `n(k)`. -/
def OorWitness (k : ℕ) : Prop :=
  ∀ a ≤ (nOf k).size, nOf k ≤ step^[a] (nOf k)

theorem nOf_eq (k : ℕ) : nOf k = 4 * buyerB k - 1 := by
  unfold nOf buyerB; omega

/-- The exact guard identity. -/
theorem guard_identity (k : ℕ) : 27 * nOf k + 35 = 64 * tOf k := by
  unfold nOf tOf; ring

theorem step_of_even {n : ℕ} (h : Even n) : step n = n / 2 := by
  simp [step, h]

theorem step_of_odd {n : ℕ} (h : Odd n) : step n = (3 * n + 1) / 2 := by
  have hne : ¬ Even n := by
    rintro ⟨m, hm⟩; obtain ⟨r, hr⟩ := h; omega
  simp [step, hne]

theorem two_mul_step_ge (n : ℕ) : n ≤ 2 * step n := by
  rcases Nat.even_or_odd n with h | h
  · rw [step_of_even h]; obtain ⟨m, hm⟩ := h; omega
  · rw [step_of_odd h]; obtain ⟨m, hm⟩ := h; omega

/-- Worst-case halving: `2^d` times the `d`-th iterate is at least
the starting value. -/
theorem le_pow_two_mul_iterate (d x : ℕ) : x ≤ 2 ^ d * step^[d] x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
      have h1 : step x ≤ 2 ^ d * step^[d] (step x) := ih (step x)
      have h2 : step^[d] (step x) = step^[d + 1] x :=
        (Function.iterate_succ_apply step d x).symm
      rw [h2] at h1
      have h3 := two_mul_step_ge x
      calc x ≤ 2 * step x := h3
        _ ≤ 2 * (2 ^ d * step^[d + 1] x) := by
            exact Nat.mul_le_mul_left 2 h1
        _ = 2 ^ (d + 1) * step^[d + 1] x := by ring

/-- First four iterates: parities `O O O E`, landing at `4 * t(k) - 1`. -/
theorem iterate_one (k : ℕ) : step^[1] (nOf k) = 59 + 864 * k := by
  have h : Odd (nOf k) := ⟨19 + 288 * k, by unfold nOf; ring⟩
  simp only [Function.iterate_one]
  rw [step_of_odd h]; unfold nOf; omega

theorem iterate_two (k : ℕ) : step^[2] (nOf k) = 89 + 1296 * k := by
  have h : Odd (59 + 864 * k) := ⟨29 + 432 * k, by ring⟩
  have : step^[2] (nOf k) = step (59 + 864 * k) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply',
      iterate_one]
  rw [this, step_of_odd h]; omega

theorem iterate_three (k : ℕ) : step^[3] (nOf k) = 8 * tOf k - 2 := by
  have h : Odd (89 + 1296 * k) := ⟨44 + 648 * k, by ring⟩
  have : step^[3] (nOf k) = step (89 + 1296 * k) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply',
      iterate_two]
  rw [this, step_of_odd h]; unfold tOf; omega

theorem iterate_four (k : ℕ) : step^[4] (nOf k) = 4 * tOf k - 1 := by
  have h : Even (8 * tOf k - 2) := by
    unfold tOf; exact ⟨67 + 972 * k, by omega⟩
  have : step^[4] (nOf k) = step (8 * tOf k - 2) := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Function.iterate_succ_apply',
      iterate_three]
  rw [this, step_of_even h]; unfold tOf; omega

/-- The forced odd run: if `t(k) = 2^L * u` with `u > 0`, then for
`j ≤ L + 2` the `(4+j)`-th iterate is `3^j * 2^(L+2-j) * u - 1`. -/
theorem iterate_four_add {k L u : ℕ} (hu : 0 < u) (ht : tOf k = 2 ^ L * u) :
    ∀ j ≤ L + 2, step^[4 + j] (nOf k) = 3 ^ j * 2 ^ (L + 2 - j) * u - 1 := by
  intro j
  induction j with
  | zero =>
      intro _
      simp only [Nat.add_zero, pow_zero, one_mul, Nat.sub_zero]
      rw [iterate_four, ht, pow_add]; ring_nf
  | succ j ih =>
      intro hj
      have hj' : j ≤ L + 2 := by omega
      have hform := ih hj'
      have hexp : 1 ≤ L + 2 - j := by omega
      -- Write the current value as `2 * Y - 1` with `Y > 0`; it is odd.
      obtain ⟨e, he⟩ : ∃ e, L + 2 - j = e + 1 := ⟨L + 1 - j, by omega⟩
      have hY : 0 < 3 ^ j * 2 ^ (L + 1 - j) * u := by positivity
      have he2 : e = L + 1 - j := by omega
      have hcur : step^[4 + j] (nOf k)
          = 2 * (3 ^ j * 2 ^ (L + 1 - j) * u) - 1 := by
        rw [hform, he, he2]; ring_nf
      have hodd : Odd (step^[4 + j] (nOf k)) := by
        rw [hcur]; exact ⟨3 ^ j * 2 ^ (L + 1 - j) * u - 1, by omega⟩
      have hnext : step^[4 + (j + 1)] (nOf k)
          = step (step^[4 + j] (nOf k)) := by
        rw [show 4 + (j + 1) = (4 + j) + 1 from by ring,
          Function.iterate_succ_apply']
      rw [hnext, step_of_odd hodd, hcur]
      have hexp' : L + 2 - (j + 1) = L + 1 - j := by omega
      rw [hexp']
      have hpow : (3 : ℕ) ^ (j + 1) = 3 * 3 ^ j := by ring
      rw [hpow]
      -- `(3 * (2Y - 1) + 1) / 2 = 3Y - 1` for `Y > 0`.
      have hgoal : (3 * (2 * (3 ^ j * 2 ^ (L + 1 - j) * u) - 1) + 1) / 2
          = 3 * (3 ^ j * 2 ^ (L + 1 - j) * u) - 1 := by omega
      rw [hgoal]; ring

/-- **Forced parity prefix.** If `2^L ∣ t(k)`, the first `L + 6`
parities of the orbit of `n(k)` are `O O O E` followed by `L + 2`
odds: index `3` is even and every other index below `L + 6` is odd. -/
theorem parity_prefix {k L : ℕ} (hdiv : 2 ^ L ∣ tOf k) :
    ∀ i < L + 6, (i = 3 ∧ Even (step^[i] (nOf k)))
      ∨ (i ≠ 3 ∧ Odd (step^[i] (nOf k))) := by
  obtain ⟨u, ht⟩ := hdiv
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at ht; unfold tOf at ht; omega
    · exact h
  intro i hi
  rcases Nat.lt_or_ge i 4 with hi4 | hi4
  · interval_cases i
    · right; refine ⟨by norm_num, ?_⟩
      simp only [Function.iterate_zero, id_eq]
      exact ⟨19 + 288 * k, by unfold nOf; ring⟩
    · right; refine ⟨by norm_num, ?_⟩
      rw [iterate_one]; exact ⟨29 + 432 * k, by ring⟩
    · right; refine ⟨by norm_num, ?_⟩
      rw [iterate_two]; exact ⟨44 + 648 * k, by ring⟩
    · left; refine ⟨rfl, ?_⟩
      rw [iterate_three]; unfold tOf; exact ⟨67 + 972 * k, by omega⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4 + j := ⟨i - 4, by omega⟩
    right
    refine ⟨by omega, ?_⟩
    have hj : j ≤ L + 1 := by omega
    rw [iterate_four_add hu ht j (by omega)]
    obtain ⟨e, he⟩ : ∃ e, L + 2 - j = e + 1 := ⟨L + 1 - j, by omega⟩
    rw [he]
    have hY : 0 < 3 ^ j * 2 ^ e * u := by positivity
    refine ⟨3 ^ j * 2 ^ e * u - 1, ?_⟩
    have hdouble : 3 ^ j * 2 ^ (e + 1) * u = 2 * (3 ^ j * 2 ^ e * u) := by
      ring
    omega

/-- Exact height at the end of the forced prefix:
`step^[L+6] n(k) = 3^(L+2) * u - 1` where `t(k) = 2^L * u`. -/
theorem iterate_prefix_end {k L u : ℕ} (hu : 0 < u)
    (ht : tOf k = 2 ^ L * u) :
    step^[L + 6] (nOf k) = 3 ^ (L + 2) * u - 1 := by
  have h := iterate_four_add hu ht (L + 2) (le_refl _)
  rw [show L + 6 = 4 + (L + 2) from by ring]
  rw [h]
  simp

theorem three_pow_ge {j : ℕ} (hj : 1 ≤ j) : 3 * 2 ^ (j - 1) ≤ 3 ^ j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h1 : (3 : ℕ) ^ (m + 1 + 1) = 3 * 3 ^ (m + 1) := by ring
      have h2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
      rw [h1, h2]
      have := Nat.mul_le_mul_left 3 (ih (by omega))
      omega

/-- Every iterate inside the forced prefix stays at least `n(k)`. -/
theorem prefix_ge {k L : ℕ} (hdiv : 2 ^ L ∣ tOf k) :
    ∀ a ≤ L + 6, nOf k ≤ step^[a] (nOf k) := by
  obtain ⟨u, ht⟩ := hdiv
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at ht; unfold tOf at ht; omega
    · exact h
  have hid := guard_identity k
  have htpos : 0 < tOf k := by omega
  intro a ha
  rcases Nat.lt_or_ge a 4 with ha4 | ha4
  · interval_cases a
    · simp
    · rw [iterate_one]; unfold nOf; omega
    · rw [iterate_two]; unfold nOf; omega
    · rw [iterate_three]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, a = 4 + j := ⟨a - 4, by omega⟩
    have hj : j ≤ L + 2 := by omega
    rw [iterate_four_add hu ht j hj]
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp only [pow_zero, one_mul, Nat.sub_zero]
      have : 2 ^ (L + 2) * u = 4 * tOf k := by rw [ht]; ring
      rw [this]; omega
    · -- The value is at least `6 * t(k) - 1 ≥ n(k)`.
      have hge : 6 * tOf k ≤ 3 ^ j * 2 ^ (L + 2 - j) * u := by
        have h1 : 3 * 2 ^ (j - 1) ≤ 3 ^ j := three_pow_ge hj0
        have h2 : 2 ^ (j - 1) * 2 ^ (L + 2 - j) = 2 ^ (L + 1) := by
          rw [← pow_add]; congr 1; omega
        have h3 : 3 * 2 ^ (L + 1) * u
            ≤ 3 ^ j * 2 ^ (L + 2 - j) * u := by
          calc 3 * 2 ^ (L + 1) * u
              = (3 * 2 ^ (j - 1)) * 2 ^ (L + 2 - j) * u := by
                rw [← h2]; ring
            _ ≤ 3 ^ j * 2 ^ (L + 2 - j) * u := by
                exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
        have h4 : 6 * tOf k = 3 * 2 ^ (L + 1) * u := by
          rw [ht]; ring
        omega
      omega

/-- **Exact oor guarantee.** If `2^L ∣ t(k)` and
`2^(Nat.size n(k)) ≤ 216 * 3^L` (exact integer form of the source's
`size < 1.585L + 7.92`), then `OorWitness k` holds. -/
theorem oor_of_guard_size {k L : ℕ} (hdiv : 2 ^ L ∣ tOf k)
    (hsize : 2 ^ (nOf k).size ≤ 216 * 3 ^ L) : OorWitness k := by
  have hdiv' := hdiv
  obtain ⟨u, ht⟩ := hdiv
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at ht; unfold tOf at ht; omega
    · exact h
  have hid := guard_identity k
  intro a ha
  rcases Nat.lt_or_ge a (L + 7) with ha6 | ha6
  · exact prefix_ge hdiv' a (by omega)
  · -- Beyond the prefix: worst-case halving from the prefix endpoint.
    obtain ⟨d, rfl⟩ : ∃ d, a = (L + 6) + d := ⟨a - (L + 6), by omega⟩
    have hd : 0 < d := by omega
    have hsplit : step^[(L + 6) + d] (nOf k)
        = step^[d] (step^[L + 6] (nOf k)) := by
      rw [Nat.add_comm (L + 6) d, Function.iterate_add_apply]
    rw [hsplit]
    -- It suffices to show `2^d * n(k) ≤ step^[L+6] n(k)`.
    have hle : 2 ^ d * nOf k ≤ step^[L + 6] (nOf k) := by
      rw [iterate_prefix_end hu ht]
      -- Size condition gives `2^(d+L+3) ≤ 27 * 3^L`.
      have hpow : 2 ^ (d + L + 3) ≤ 27 * 3 ^ L := by
        have h1 : 2 ^ ((L + 6) + d) ≤ 216 * 3 ^ L :=
          le_trans (Nat.pow_le_pow_right (by norm_num) ha) hsize
        have h2 : (2 : ℕ) ^ ((L + 6) + d) = 8 * 2 ^ (d + L + 3) := by
          rw [show (L + 6) + d = (d + L + 3) + 3 from by ring, pow_add]
          norm_num; ring
        rw [h2] at h1
        omega
      -- Compare `27 * (2^d * n(k))` with `27 * (3^(L+2) * u - 1)`.
      have h27 : 27 * (2 ^ d * nOf k) ≤ 27 * (3 ^ (L + 2) * u - 1) := by
        have hA : 27 * (2 ^ d * nOf k) ≤ 64 * 2 ^ (d + L) * u := by
          have e1 : 27 * (2 ^ d * nOf k) = 2 ^ d * (64 * tOf k - 35) := by
            have : 27 * nOf k = 64 * tOf k - 35 := by omega
            rw [← this]; ring
          rw [e1, ht]
          have e2 : 64 * 2 ^ (d + L) * u = 2 ^ d * (64 * (2 ^ L * u)) := by
            rw [pow_add]; ring
          rw [e2]
          exact Nat.mul_le_mul_left _ (by omega)
        have hB : 64 * 2 ^ (d + L) * u ≤ 216 * 3 ^ L * u := by
          have e3 : 64 * 2 ^ (d + L) * u = 8 * u * 2 ^ (d + L + 3) := by
            rw [pow_add]; ring
          have e4 : 216 * 3 ^ L * u = 8 * u * (27 * 3 ^ L) := by ring
          rw [e3, e4]
          exact Nat.mul_le_mul_left _ hpow
        have hC : 216 * 3 ^ L * u ≤ 27 * (3 ^ (L + 2) * u - 1) := by
          have hpos : 1 ≤ 3 ^ L * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
          have e5 : 3 ^ (L + 2) * u = 9 * (3 ^ L * u) := by
            rw [pow_add]; ring
          rw [e5]
          have e6 : 216 * 3 ^ L * u = 216 * (3 ^ L * u) := by ring
          rw [e6]
          omega
        exact le_trans hA (le_trans hB hC)
      exact Nat.le_of_mul_le_mul_left h27 (by norm_num)
    have hhalf := le_pow_two_mul_iterate d (step^[L + 6] (nOf k))
    have hcomb : 2 ^ d * nOf k
        ≤ 2 ^ d * step^[d] (step^[L + 6] (nOf k)) :=
      le_trans hle hhalf
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

/-- Corollary: a guard at least the size already guarantees oor,
since the whole size window lies inside the forced prefix. -/
theorem oor_of_size_le {k L : ℕ} (hdiv : 2 ^ L ∣ tOf k)
    (hsize : (nOf k).size ≤ L + 6) : OorWitness k :=
  fun a ha => prefix_ge hdiv a (le_trans ha hsize)

#print axioms guard_identity
#print axioms parity_prefix
#print axioms iterate_prefix_end
#print axioms prefix_ge
#print axioms oor_of_guard_size
#print axioms oor_of_size_le

end GuardOorPrefix
