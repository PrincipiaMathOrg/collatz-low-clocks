import Collatz.Community.Ledger.CatalanRTest

/-!
# The survival criterion of n-872042f921

@anton's note n-872042f921 tests an odd start `u` with `R(y) = (3 y + 2^ν₂(y)) / 4`;
`F(u) = 1` (here `Survives u`, from `CatalanRTest`) when a power of two is reached before any
half-integer. The note splits `u` at some step `k`, puts `v = S^k u`, reads the last `k` gaps
backwards as `d_i`, and sets `b_i = 2 i - d_i`, `J_i = min_(r ≤ i) b_r`,
`M(v) = max_(j ≥ 0) (2 j - s_j(v))`. It claims: `u` survives exactly when `v` reaches `1` and
`b_k = J_k`, `b_k ≤ -M(v)`.

* `survives_iff`: for odd `x`, `F(x) = 1` iff `x` reaches `1` under `S` and `2 i ≤ s_i` for
  all `i`.
* `survives_iff_finite`: once `S^n x = 1`, the records need only be checked for `i ≤ n`.
* `survives_iff_cone`: the criterion of the note, for **every** split point `k` (the note uses the
  last maximum of `4 s_i - 7 i`, which is not needed for the equivalence). `b_k = J_k` is
  written `∀ i ≤ k, b_k ≤ b_i`, and `b_k ≤ -M(v)` as `∀ j, b_k + (2 j - s_j(v)) ≤ 0`.
-/

namespace CatalanSurvival

open ItineraryBijection CatalanParityWords CatalanFirstPassage CatalanRTest

theorem records_of_integral {x : ℕ} (hx : x % 2 = 1) :
    ∀ n, (∀ i < n, Integral (Rm^[i] x)) → ∀ j ≤ n, 2 * j ≤ stime x j
  | 0, _, j, hj => by rw [show j = 0 by omega, stime_zero]
  | n + 1, h, j, hj => by
      have ih := records_of_integral hx n (fun i hi => h i (by omega))
      rcases Nat.lt_or_ge j (n + 1) with hj' | hj'
      · exact ih j (by omega)
      · rw [show j = n + 1 by omega]
        exact (integral_iterate_iff hx n ih).mp (h n (by omega))

theorem ev_one : ev 1 = 2 := by
  show (3 * 1 + 1).factorization 2 = 2
  rw [show 3 * 1 + 1 = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]
  simp

theorem Sacc_one : Sacc 1 = 1 := by
  show (3 * 1 + 1) / 2 ^ (ev 1) = 1
  rw [ev_one]
  norm_num

theorem Sacc_iter_one (n : ℕ) : Sacc^[n] 1 = 1 := Function.iterate_fixed Sacc_one n

theorem stime_one : ∀ j, stime 1 j = 2 * j
  | 0 => stime_zero 1
  | j + 1 => by
      rw [stime_succ, stime_one j, Sacc_iter_one, ev_one]
      ring

/-- The shortcut times add along the orbit. -/
theorem stime_add (x k : ℕ) : ∀ j, stime x (k + j) = stime x k + stime (Sacc^[k] x) j
  | 0 => by rw [Nat.add_zero, stime_zero, Nat.add_zero]
  | j + 1 => by
      have hit : Sacc^[k + j] x = Sacc^[j] (Sacc^[k] x) := by
        rw [add_comm, Function.iterate_add_apply]
      rw [← add_assoc, stime_succ, stime_add x k j, stime_succ, hit]
      ring

theorem stime_after_one {x n : ℕ} (h1 : Sacc^[n] x = 1) (j : ℕ) :
    stime x (n + j) = stime x n + 2 * j := by
  rw [stime_add, h1, stime_one]

/-- **Survival.** For odd `x`, `F(x) = 1` iff `x` reaches `1` under the odd map and every
record `2 i ≤ s_i` holds. -/
theorem survives_iff {x : ℕ} (hx : x % 2 = 1) :
    Survives x ↔ (∃ n, Sacc^[n] x = 1) ∧ ∀ i, 2 * i ≤ stime x i := by
  constructor
  · rintro ⟨k, hk, a, ha⟩
    have hrec := records_of_integral hx k hk
    rw [Rm_iterate hx k hrec] at ha
    have hodd := Sacc_iter_odd hx k
    have h1 : Sacc^[k] x = 1 := by
      have hdvd : Sacc^[k] x ∣ 2 ^ a := ⟨2 ^ (stime x k - 2 * k), by rw [← ha]; ring⟩
      have hcop : Nat.Coprime (Sacc^[k] x) (2 ^ a) :=
        (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (by omega))).symm
      exact Nat.Coprime.eq_one_of_dvd hcop hdvd
    refine ⟨⟨k, h1⟩, fun i => ?_⟩
    rcases Nat.lt_or_ge i (k + 1) with hi | hi
    · exact hrec i (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
      rw [stime_after_one h1 j]
      have := hrec k le_rfl
      omega
  · rintro ⟨⟨n, hn⟩, hrec⟩
    refine ⟨n, fun i _ => ?_, stime x n - 2 * n, ?_⟩
    · exact (integral_iterate_iff hx i (fun j _ => hrec j)).mpr (hrec (i + 1))
    · rw [Rm_iterate hx n (fun j _ => hrec j), hn, mul_one]

/-- After `S^n x = 1` the records are a finite check. -/
theorem survives_iff_finite {x n : ℕ} (hx : x % 2 = 1) (hn : Sacc^[n] x = 1) :
    Survives x ↔ ∀ i ≤ n, 2 * i ≤ stime x i := by
  rw [survives_iff hx]
  constructor
  · rintro ⟨_, h⟩ i _
    exact h i
  · intro h
    refine ⟨⟨n, hn⟩, fun i => ?_⟩
    rcases Nat.lt_or_ge i (n + 1) with hi | hi
    · exact h i (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = n + j := ⟨i - n, by omega⟩
      rw [stime_after_one hn j]
      have := h n le_rfl
      omega

theorem reaches_iff_shift (x k : ℕ) :
    (∃ n, Sacc^[n] x = 1) ↔ ∃ n, Sacc^[n] (Sacc^[k] x) = 1 := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hn, Sacc_iter_one]
  · rintro ⟨n, hn⟩
    exact ⟨n + k, by rw [Function.iterate_add_apply, hn]⟩

/-- The reversed-cone coordinate `b_i = 2 i - d_i`, where `d_i = s_k - s_(k-i)` is the sum of
the last `i` gaps before step `k`. -/
def b (x k i : ℕ) : ℤ := 2 * (i : ℤ) - ((stime x k : ℤ) - stime x (k - i))

/-- **The survival criterion of n-872042f921**, at any split point `k`, with `v = S^k x`:
`F(x) = 1` iff `v` reaches `1`, `b_k = J_k` and `b_k ≤ -M(v)`. -/
theorem survives_iff_cone {x : ℕ} (hx : x % 2 = 1) (k : ℕ) :
    Survives x ↔ (∃ n, Sacc^[n] (Sacc^[k] x) = 1) ∧ (∀ i ≤ k, b x k k ≤ b x k i) ∧
      ∀ j : ℕ, b x k k + (2 * (j : ℤ) - stime (Sacc^[k] x) j) ≤ 0 := by
  rw [survives_iff hx, reaches_iff_shift x k]
  apply and_congr Iff.rfl
  have hbk : b x k k = 2 * (k : ℤ) - stime x k := by
    simp only [b, Nat.sub_self, stime_zero, Nat.cast_zero, sub_zero]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j => ?_⟩
    · have := h (k - i)
      rw [hbk]
      simp only [b]
      omega
    · have := h (k + j)
      rw [stime_add] at this
      rw [hbk]
      omega
  · rintro ⟨h1, h2⟩ i
    rcases Nat.lt_or_ge i (k + 1) with hi | hi
    · have := h1 (k - i) (by omega)
      rw [hbk] at this
      simp only [b, Nat.sub_sub_self (show i ≤ k by omega)] at this
      omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
      have := h2 j
      rw [hbk] at this
      rw [stime_add]
      omega

end CatalanSurvival

#print axioms CatalanSurvival.survives_iff
#print axioms CatalanSurvival.survives_iff_finite
#print axioms CatalanSurvival.survives_iff_cone
