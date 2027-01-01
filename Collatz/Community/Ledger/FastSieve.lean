import Mathlib
import Collatz.Community.Ledger.FastPeriodChunk
import Collatz.Community.Ledger.CycleMinSieve

/-!
# Sieved cycle certificates

A nontrivial cycle has a minimal element `y` (`CycleMinSieve.exists_cycle_min`). Either `y < B`, and
then a direct trajectory check `hits N y` (reaching `≤ 2`) forces `y ≤ 2`; or `y ≥ B`, and then
`y mod 2^L` lies in the residue tree `surv B L` (`mem_surv`): no level `ℓ ≤ L` exhibits a forced
descent `T^ℓ y < y` (`descentB`). So the cycle-equation test `body p` need only run over
`surv B p` instead of all `2^p` residues (`no_cycle`). For `B = 1024` the tree has `2114` leaves at
`p = 16` instead of `65536`.
-/

namespace CollatzConjecture.FastSieve


open CollatzConjecture.SignedPrefixGate CollatzConjecture.CycleEquation
  CollatzConjecture.FastPeriod CollatzConjecture.FastPeriodChunk CollatzConjecture.CycleMinSieve

def drops2 (B ℓ r : ℕ) : Bool :=
  let q := run ℓ r
  decide (3 ^ q.2 < 2 ^ ℓ ∧ 2 ^ ℓ * q.1 - 3 ^ q.2 * r < (2 ^ ℓ - 3 ^ q.2) * B)

def surv (B : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | L + 1 => ((surv B L).flatMap fun s => [s, s + 2 ^ L]).filter fun r => !drops2 B (L + 1) r

theorem descentB {B ℓ x : ℕ} (hx : B ≤ x) (hd : drops2 B ℓ (x % 2 ^ ℓ) = true) :
    shortcutStep^[ℓ] x < x := by
  simp only [drops2, run_eq, decide_eq_true_eq] at hd
  obtain ⟨h3, hc⟩ := hd
  have hr := carry_eq ℓ (x % 2 ^ ℓ)
  obtain ⟨hJ, hC⟩ := CarryResidue.shift_mod ℓ x
  rw [← hJ] at h3 hc hr
  rw [← hC] at hr
  generalize x % 2 ^ ℓ = r at hr hc
  have he := carry_eq ℓ x
  set A := 3 ^ oddCount ℓ x
  set P := 2 ^ ℓ
  have h1 : (P - A) * B ≤ (P - A) * x := Nat.mul_le_mul_left _ hx
  have h2 : (P - A) * x + A * x = P * x := by rw [← Nat.add_mul, Nat.sub_add_cancel h3.le]
  by_contra hn
  push_neg at hn
  have h4 : P * x ≤ P * shortcutStep^[ℓ] x := Nat.mul_le_mul_left _ hn
  omega

theorem mem_surv {B x : ℕ} (hB : B ≤ x) (hmin : ∀ i, x ≤ shortcutStep^[i] x) :
    ∀ L, x % 2 ^ L ∈ surv B L
  | 0 => by simp [surv, Nat.mod_one]
  | L + 1 => by
    have ih := mem_surv hB hmin L
    rw [surv, List.mem_filter, List.mem_flatMap]
    refine ⟨⟨x % 2 ^ L, ih, ?_⟩, ?_⟩
    · have e : 2 ^ (L + 1) = 2 ^ L * 2 := pow_succ 2 L
      have h1 : x % 2 ^ (L + 1) % 2 ^ L = x % 2 ^ L :=
        Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.le_succ L))
      have h2 : x % 2 ^ (L + 1) < 2 ^ L * 2 := e ▸ Nat.mod_lt _ (by positivity)
      have h3 : x % 2 ^ (L + 1) / 2 ^ L < 2 := Nat.div_lt_of_lt_mul h2
      have h4 := Nat.mod_add_div (x % 2 ^ (L + 1)) (2 ^ L)
      rw [h1] at h4
      generalize x % 2 ^ (L + 1) / 2 ^ L = d at h3 h4
      generalize x % 2 ^ (L + 1) = a at h4 ⊢
      generalize x % 2 ^ L = b at h4 ⊢
      generalize 2 ^ L = P at h4 ⊢
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      interval_cases d <;> omega
    · cases hd : drops2 B (L + 1) (x % 2 ^ (L + 1))
      · rfl
      · exfalso
        have := descentB hB hd
        have := hmin (L + 1)
        omega

theorem body_eq (p r : ℕ) : body p r =
    (if 3 ^ oddCount p r < 2 ^ p ∧ carry p r % (2 ^ p - 3 ^ oddCount p r) = 0 ∧
      (carry p r / (2 ^ p - 3 ^ oddCount p r)) % 2 ^ p = r then
      decide (carry p r / (2 ^ p - 3 ^ oddCount p r) ≤ 2) else true) := by
  unfold body
  rw [run_eq]
  have h : 2 ^ p * shortcutStep^[p] r - 3 ^ oddCount p r * r = carry p r := by
    have := carry_eq p r; omega
  simp only [h]

theorem small_of_body {p x : ℕ} (hp : 1 ≤ p) (hb : body p (x % 2 ^ p) = true) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) : x ≤ 2 := by
  have h := CarryResidue.cycle_div hx
  set r := x % 2 ^ p with hr
  set K := oddCount p r with hK
  have hne : 3 ^ K ≠ 2 ^ p := by
    intro e
    have h1 : (3 ^ K) % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    have h2 : (2 ^ p) % 2 = 0 := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [pow_succ, Nat.mul_mod_left]
    omega
  have hlt : 3 ^ K < 2 ^ p := by
    by_contra hge
    push_neg at hge
    have hgt : 2 ^ p < 3 ^ K := lt_of_le_of_ne hge (Ne.symm hne)
    have : ((2 : ℤ) ^ p - 3 ^ K) < 0 := by
      have : ((2 ^ p : ℕ) : ℤ) < ((3 ^ K : ℕ) : ℤ) := by exact_mod_cast hgt
      push_cast at this; linarith
    have hxz : (0 : ℤ) < x := by exact_mod_cast hx0
    have : (x : ℤ) * (2 ^ p - 3 ^ K) < 0 := mul_neg_of_pos_of_neg hxz this
    have : (0 : ℤ) ≤ (carry p r : ℤ) := by positivity
    linarith
  have hD : (2 : ℤ) ^ p - 3 ^ K = ((2 ^ p - 3 ^ K : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hlt.le]; ring
  rw [hD] at h
  have hN : x * (2 ^ p - 3 ^ K) = carry p r := by exact_mod_cast h
  have hDpos : 0 < 2 ^ p - 3 ^ K := by omega
  have hq : carry p r / (2 ^ p - 3 ^ K) = x := by
    rw [← hN, Nat.mul_div_cancel _ hDpos]
  have hm : carry p r % (2 ^ p - 3 ^ K) = 0 := by
    rw [← hN, Nat.mul_mod_left]
  rw [body_eq] at hb
  have : (if 3 ^ K < 2 ^ p ∧ carry p r % (2 ^ p - 3 ^ K) = 0 ∧
      (carry p r / (2 ^ p - 3 ^ K)) % 2 ^ p = r then
      decide (carry p r / (2 ^ p - 3 ^ K) ≤ 2) else true) = true := hb
  rw [if_pos ⟨hlt, hm, by rw [hq]⟩, hq] at this
  simpa using this

def hits : ℕ → ℕ → Bool
  | 0, x => decide (x ≤ 2)
  | N + 1, x => decide (x ≤ 2) || hits N (shortcutStep x)

theorem hits_spec : ∀ N x, hits N x = true → ∃ n, shortcutStep^[n] x ≤ 2
  | 0, x, h => ⟨0, by simpa [hits] using h⟩
  | N + 1, x, h => by
    simp only [hits, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨n, hn⟩ := hits_spec N _ h
      exact ⟨n + 1, by rwa [Function.iterate_succ_apply]⟩

theorem small_inv : ∀ m y, y ≤ 2 → shortcutStep^[m] y ≤ 2
  | 0, _, h => h
  | m + 1, y, h => by
    rw [Function.iterate_succ_apply]
    apply small_inv m
    interval_cases y <;> decide

theorem back {p x : ℕ} (hx : shortcutStep^[p] x = x) (hp : 1 ≤ p) (n : ℕ) :
    x = shortcutStep^[(p - 1) * n] (shortcutStep^[n] x) := by
  rw [← Function.iterate_add_apply]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [show (q + 1 - 1) * n + n = (q + 1) * n by simp; ring, Function.iterate_mul,
    Function.iterate_fixed hx]

theorem no_cycle {B N p x : ℕ} (hp : 1 ≤ p) (hs : (List.range B).all (hits N) = true)
    (hc : (surv B p).all (body p) = true) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x) :
    x ≤ 2 := by
  obtain ⟨i, -, hmin⟩ := exists_cycle_min hp hx
  have hy : shortcutStep^[p] (shortcutStep^[i] x) = shortcutStep^[i] x := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx]
  suffices h : shortcutStep^[i] x ≤ 2 by
    rw [back hx hp i]; exact small_inv _ _ h
  rcases Nat.lt_or_ge (shortcutStep^[i] x) B with hb | hb
  · rw [List.all_eq_true] at hs
    obtain ⟨n, hn⟩ := hits_spec N _ (hs _ (List.mem_range.mpr hb))
    rw [back hy hp n]
    exact small_inv _ _ hn
  · have hpos : 0 < shortcutStep^[i] x := by
      rcases Nat.eq_zero_or_pos (shortcutStep^[i] x) with h0 | h0
      · exfalso
        have := back hx hp i
        rw [h0, Function.iterate_fixed (by decide : shortcutStep 0 = 0)] at this
        omega
      · exact h0
    rw [List.all_eq_true] at hc
    exact small_of_body hp (hc _ (mem_surv hb hmin p)) hpos hy

theorem small_1024 : (List.range 1024).all (hits 120) = true := by decide +kernel

theorem surv_16 : (surv 1024 16).length = 2114 := by decide +kernel

end CollatzConjecture.FastSieve
