import Mathlib
import Collatz.Community.Ledger.GuardOorParityPrefix
import Collatz.Ledger.OddMergerObstruction

/-!
# oorWitness guard-size clause

`OorWitness k` (definition from n-9d8a5a4fa0): every shortcut iterate
of `n(k) = 39 + 576k` up to `Nat.size (n k)` stays `≥ n k`.
If `2 ^ L ∣ 17 + 243k` and `2 ^ Nat.size (n k) ≤ 216 * 3 ^ L`, then
`OorWitness k`.  Prefix iterates are controlled by the landed
`GuardOorParityPrefix` theorems; tail steps at worst halve.
-/

namespace GuardOorWitness

open GuardOorParityPrefix

/-- oorWitness for the guard family, per n-9d8a5a4fa0. -/
def OorWitness (k : ℕ) : Prop :=
  ∀ a ≤ Nat.size (39 + 576 * k), 39 + 576 * k ≤ T^[a] (39 + 576 * k)

/-- The local shortcut map is the project `shortcutStep`. -/
theorem T_eq_shortcutStep : T = CollatzConjecture.shortcutStep := by
  funext x
  by_cases hx : Even x
  · rw [T_even hx]
    unfold CollatzConjecture.shortcutStep
    rw [ite_eq_left hx]
  · have hodd : Odd x := Nat.not_even_iff_odd.mp hx
    rw [T_odd hodd]
    unfold CollatzConjecture.shortcutStep
    rw [ite_eq_right hx]

/-- One shortcut step at worst halves. -/
theorem le_two_mul_T (x : ℕ) : x ≤ 2 * T x := by
  by_cases hx : Even x
  · obtain ⟨m, rfl⟩ := hx
    rw [T_even ⟨m, rfl⟩]
    omega
  · have hodd : Odd x := Nat.not_even_iff_odd.mp hx
    obtain ⟨m, rfl⟩ := hodd
    rw [T_odd ⟨m, rfl⟩]
    omega

/-- Tail bound: `x ≤ 2 ^ r * T^[r] x`. -/
theorem le_pow_mul_iterate (r x : ℕ) : x ≤ 2 ^ r * T^[r] x := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
      have h1 : T x ≤ 2 ^ r * T^[r] (T x) := ih (T x)
      have h2 : x ≤ 2 * T x := le_two_mul_T x
      have h3 : T^[r + 1] x = T^[r] (T x) := Function.iterate_succ_apply T r x
      rw [h3, pow_succ]
      calc x ≤ 2 * T x := h2
      _ ≤ 2 * (2 ^ r * T^[r] (T x)) := by omega
      _ = 2 ^ r * 2 * T^[r] (T x) := by ring

/-- All prefix iterates (`a ≤ L + 6`) stay at or above `39 + 576k`. -/
theorem prefix_ge {k L : ℕ} (hL : 2 ^ L ∣ 17 + 243 * k) :
    ∀ a ≤ L + 6, 39 + 576 * k ≤ T^[a] (39 + 576 * k) := by
  obtain ⟨u, hu⟩ := hL
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · simp [h] at hu
    · exact h
  obtain ⟨h0, h1, h2, h3, h4⟩ := first_four k
  have hv1 : T (39 + 576 * k) = 59 + 864 * k := by
    rw [T_odd (Nat.odd_iff.mpr (by omega))]; omega
  have hv2 : T^[2] (39 + 576 * k) = 89 + 1296 * k := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hv1,
      T_odd (Nat.odd_iff.mpr (by omega))]; omega
  have hv3 : T^[3] (39 + 576 * k) = 134 + 1944 * k := by
    rw [show (3:ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', hv2,
      T_odd (Nat.odd_iff.mpr (by omega))]; omega
  intro a ha
  rcases Nat.lt_or_ge a 4 with ha4 | ha4
  · interval_cases a
    · simp
    · rw [Function.iterate_one, hv1]; omega
    · rw [hv2]; omega
    · rw [hv3]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, a = 4 + j := ⟨a - 4, by omega⟩
    have hj : j ≤ L + 2 := by omega
    have hval : T^[4] (39 + 576 * k) = 2 ^ (L + 2) * u - 1 := by
      rw [h4]
      have he : 67 + 972 * k = 4 * (17 + 243 * k) - 1 := by omega
      rw [he, hu]
      congr 1
      rw [pow_add]; ring
    have hsplit : T^[4 + j] (39 + 576 * k) = T^[j] (T^[4] (39 + 576 * k)) := by
      rw [add_comm 4 j, Function.iterate_add_apply]
    rw [hsplit, hval, (odd_run L u hupos j hj).1]
    have hge : 2 ^ (L + 2) * u ≤ 2 ^ (L + 2 - j) * (3 ^ j * u) := by
      have hpow : 2 ^ (L + 2) = 2 ^ (L + 2 - j) * 2 ^ j := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      have h23 : (2:ℕ) ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
      calc 2 ^ (L + 2 - j) * 2 ^ j * u
          = 2 ^ (L + 2 - j) * (2 ^ j * u) := by ring
      _ ≤ 2 ^ (L + 2 - j) * (3 ^ j * u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right u h23)
    have hbase : 39 + 576 * k ≤ 2 ^ (L + 2) * u - 1 := by
      have he : 2 ^ (L + 2) * u = 4 * (17 + 243 * k) := by
        rw [hu, pow_add]; ring
      omega
    omega

/-- Main theorem: the exact guard-size criterion for oorWitness. -/
theorem oor_of_guard_size {k L : ℕ} (hL : 2 ^ L ∣ 17 + 243 * k)
    (hsize : 2 ^ Nat.size (39 + 576 * k) ≤ 216 * 3 ^ L) :
    OorWitness k := by
  obtain ⟨u, hu⟩ := hL
  have hupos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · simp [h] at hu
    · exact h
  intro a ha
  rcases (by omega : a ≤ L + 6 ∨ L + 6 < a) with ha6 | ha6
  · exact prefix_ge ⟨u, hu⟩ a ha6
  · -- Tail: endpoint value versus halving.
    obtain ⟨r, hr⟩ : ∃ r, a = (L + 6) + r := ⟨a - (L + 6), by omega⟩
    have hsplit : T^[a] (39 + 576 * k)
        = T^[r] (T^[L + 6] (39 + 576 * k)) := by
      rw [hr, add_comm (L + 6) r, Function.iterate_add_apply]
    have hend : T^[L + 6] (39 + 576 * k) = 3 ^ (L + 2) * u - 1 := by
      have h4 : T^[4] (39 + 576 * k) = 2 ^ (L + 2) * u - 1 := by
        obtain ⟨-, -, -, -, h4'⟩ := first_four k
        rw [h4']
        have he : 67 + 972 * k = 4 * (17 + 243 * k) - 1 := by omega
        rw [he, hu]
        congr 1
        rw [pow_add]; ring
      have hsplit2 : T^[L + 6] (39 + 576 * k)
          = T^[L + 2] (T^[4] (39 + 576 * k)) := by
        have : L + 6 = (L + 2) + 4 := by ring
        rw [this, Function.iterate_add_apply]
      rw [hsplit2, h4, (odd_run L u hupos (L + 2) le_rfl).1]
      simp
    have htail : T^[L + 6] (39 + 576 * k) ≤ 2 ^ r * T^[a] (39 + 576 * k) := by
      rw [hsplit]
      exact le_pow_mul_iterate r _
    -- Key numeric inequality: 2 ^ r * n ≤ endpoint.
    have hkey : 2 ^ r * (39 + 576 * k) ≤ 3 ^ (L + 2) * u - 1 := by
      have hpow : 2 ^ (L + 6 + r) ≤ 216 * 3 ^ L := by
        calc 2 ^ (L + 6 + r) ≤ 2 ^ Nat.size (39 + 576 * k) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 216 * 3 ^ L := hsize
      have hcancel : 2 ^ (L + 6) * (2 ^ r * (39 + 576 * k))
          ≤ 2 ^ (L + 6) * (3 ^ (L + 2) * u - 1) := by
        have h27 : 27 * (39 + 576 * k) = 64 * (2 ^ L * u) - 35 := by
          have hid := guard_identity k
          rw [hu] at hid
          omega
        have hA : (1:ℕ) ≤ 2 ^ L := Nat.one_le_two_pow
        have hB : (1:ℕ) ≤ 3 ^ L := Nat.one_le_pow L 3 (by norm_num)
        have hprod : 2 ^ L ≤ 2 ^ L * 3 ^ L * u := by
          have h1 : (1:ℕ) ≤ 3 ^ L * u :=
            Nat.one_le_iff_ne_zero.mpr (by positivity)
          calc 2 ^ L = 2 ^ L * 1 := by ring
          _ ≤ 2 ^ L * (3 ^ L * u) := Nat.mul_le_mul_left _ h1
          _ = 2 ^ L * 3 ^ L * u := by ring
        have hLHS : 2 ^ (L + 6) * (2 ^ r * (39 + 576 * k))
            = 2 ^ (L + 6 + r) * (39 + 576 * k) := by
          rw [pow_add]; ring
        have hRHS : 2 ^ (L + 6) * (3 ^ (L + 2) * u - 1)
            = 576 * (2 ^ L * 3 ^ L * u) - 64 * 2 ^ L := by
          have e1 : (2:ℕ) ^ (L + 6) = 64 * 2 ^ L := by rw [pow_add]; norm_num; ring
          have e2 : (3:ℕ) ^ (L + 2) = 9 * 3 ^ L := by rw [pow_add]; norm_num; ring
          rw [e1, e2]
          have hassoc : (9 * 3 ^ L) * u = 9 * 3 ^ L * u := by ring
          rw [hassoc, Nat.mul_sub]
          congr 1
          · ring
          · ring
        rw [hLHS, hRHS]
        calc 2 ^ (L + 6 + r) * (39 + 576 * k)
            ≤ (216 * 3 ^ L) * (39 + 576 * k) :=
              Nat.mul_le_mul_right _ hpow
        _ = 8 * 3 ^ L * (27 * (39 + 576 * k)) := by ring
        _ = 8 * 3 ^ L * (64 * (2 ^ L * u) - 35) := by rw [h27]
        _ ≤ 576 * (2 ^ L * 3 ^ L * u) - 64 * 2 ^ L := by
            have hge : 64 * 2 ^ L ≤ 576 * (2 ^ L * 3 ^ L * u) := by
              calc 64 * 2 ^ L ≤ 64 * (2 ^ L * 3 ^ L * u) := by omega
              _ ≤ 576 * (2 ^ L * 3 ^ L * u) :=
                  Nat.mul_le_mul_right _ (by norm_num)
            have h35 : 35 ≤ 64 * (2 ^ L * u) := by
              have : 1 ≤ 2 ^ L * u :=
                Nat.one_le_iff_ne_zero.mpr (by positivity)
              omega
            have hexp : 8 * 3 ^ L * (64 * (2 ^ L * u) - 35)
                = 512 * (2 ^ L * 3 ^ L * u) - 280 * 3 ^ L := by
              rw [Nat.mul_sub]
              congr 1 <;> ring
            rw [hexp]
            omega
      exact Nat.le_of_mul_le_mul_left hcancel (by positivity)
    -- Combine: 2^r * n ≤ endpoint ≤ 2^r * T^a n, cancel 2^r.
    have hcomb : 2 ^ r * (39 + 576 * k) ≤ 2 ^ r * T^[a] (39 + 576 * k) := by
      calc 2 ^ r * (39 + 576 * k) ≤ 3 ^ (L + 2) * u - 1 := hkey
      _ = T^[L + 6] (39 + 576 * k) := hend.symm
      _ ≤ 2 ^ r * T^[a] (39 + 576 * k) := htail
    exact Nat.le_of_mul_le_mul_left hcomb (by positivity)

/-- Corollary: `Nat.size (39 + 576k) ≤ L + 6` also suffices. -/
theorem oor_of_size_le {k L : ℕ} (hL : 2 ^ L ∣ 17 + 243 * k)
    (hsize : Nat.size (39 + 576 * k) ≤ L + 6) :
    OorWitness k := by
  apply oor_of_guard_size hL
  calc 2 ^ Nat.size (39 + 576 * k) ≤ 2 ^ (L + 6) :=
        Nat.pow_le_pow_right (by norm_num) hsize
  _ = 64 * 2 ^ L := by rw [pow_add]; norm_num; ring
  _ ≤ 216 * 3 ^ L := by
      have h23 : (2:ℕ) ^ L ≤ 3 ^ L := Nat.pow_le_pow_left (by norm_num) L
      calc 64 * 2 ^ L ≤ 64 * 3 ^ L := Nat.mul_le_mul_left 64 h23
      _ ≤ 216 * 3 ^ L := Nat.mul_le_mul_right _ (by norm_num)

end GuardOorWitness
