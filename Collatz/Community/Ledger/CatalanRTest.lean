import Collatz.Community.Ledger.CatalanFirstPassage

/-!
# The `R` test of n-07f06e2caa and n-872042f921 on the Catalan list

@anton's notes n-07f06e2caa ("Below the Catalan cutoff") and n-872042f921 ("Two Catalan survivors
versus a pair within a factor of 4/3") test a start with
`R(y) = (3 y + 2^ν₂(y)) / 4`, stopping at the first half-integer. Here `Rm y` is that value on
naturals and `Integral y` says it is an integer (`4 ∣ 3 y + 2^ν₂(y)`).

* `Rm_iterate`: for odd `x`, while the records `2 i ≤ s_i` hold, `R^i x = 2^(s_i - 2 i) S^i x`
  (n-07f06e2caa: "the iterates are `2^(a - D_i) S^i u`", here with `a = 0`).
* `exitAfter_iff_records`: the `R` test of an odd `x` stays integral for `n` steps and then gives a
  half-integer exactly when criterion (1) holds at depth `n + 1`.
* `exitAfter_iff_firstPassage`, `mem_list_iff_exitAfter`: so "the list condition is `τ(x) = n`".
* `reachesOne_of_survives`: a start whose `R` test reaches a power of two before any half-integer
  (`F(u) = 1` in n-872042f921) reaches `1` under the shortcut map.
-/

namespace CatalanRTest

open ItineraryBijection CatalanParityWords CatalanFirstPassage

/-- The exponent of `2` in `y`. -/
def nu (y : ℕ) : ℕ := y.factorization 2

/-- `R(y) = (3 y + 2^ν₂(y)) / 4` (rounded down when it is a half-integer). -/
def Rm (y : ℕ) : ℕ := (3 * y + 2 ^ nu y) / 4

/-- `R(y)` is an integer. -/
def Integral (y : ℕ) : Prop := 4 ∣ 3 * y + 2 ^ nu y

/-- The `R` test stays integral for `n` steps and then gives a half-integer (`τ = n + 1`). -/
def ExitAfter (n x : ℕ) : Prop := (∀ i < n, Integral (Rm^[i] x)) ∧ ¬ Integral (Rm^[n] x)

/-- The `R` test reaches a power of two before any half-integer (`F = 1`). -/
def Survives (x : ℕ) : Prop := ∃ k, (∀ i < k, Integral (Rm^[i] x)) ∧ ∃ a, Rm^[k] x = 2 ^ a

/-- `y` reaches `1` under the shortcut map `T`. -/
def ReachesOneT (y : ℕ) : Prop := ∃ t, T^[t] y = 1

theorem nu_two_pow_mul_odd (c v : ℕ) (hv : v % 2 = 1) : nu (2 ^ c * v) = c := by
  have h2 : v.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  unfold nu
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) (by omega), Finsupp.add_apply, h2,
    Nat.Prime.factorization_pow Nat.prime_two]
  simp

theorem three_mul_add (c v : ℕ) (hv : v % 2 = 1) :
    3 * (2 ^ c * v) + 2 ^ nu (2 ^ c * v) = 2 ^ (c + ev v) * Sacc v := by
  rw [nu_two_pow_mul_odd c v hv]
  have hS : 3 * v + 1 = 2 ^ ev v * Sacc v := (Nat.mul_div_cancel' (pow_ev_dvd v)).symm
  calc 3 * (2 ^ c * v) + 2 ^ c = 2 ^ c * (3 * v + 1) := by ring
    _ = 2 ^ (c + ev v) * Sacc v := by rw [hS, pow_add]; ring

theorem integral_iff (c v : ℕ) (hv : v % 2 = 1) :
    Integral (2 ^ c * v) ↔ 2 ≤ c + ev v := by
  unfold Integral
  rw [three_mul_add c v hv]
  have hSo := Sacc_odd v
  constructor
  · intro h
    by_contra hlt
    have hk : c + ev v = 0 ∨ c + ev v = 1 := by omega
    rcases hk with hk | hk <;> rw [hk] at h <;> simp at h <;> omega
  · intro h
    obtain ⟨k, hk⟩ : ∃ k, c + ev v = k + 2 := ⟨c + ev v - 2, by omega⟩
    rw [hk, pow_add]
    exact ⟨2 ^ k * Sacc v, by ring⟩

theorem Rm_eq (c v : ℕ) (hv : v % 2 = 1) (h : 2 ≤ c + ev v) :
    Rm (2 ^ c * v) = 2 ^ (c + ev v - 2) * Sacc v := by
  unfold Rm
  rw [three_mul_add c v hv]
  obtain ⟨k, hk⟩ : ∃ k, c + ev v = k + 2 := ⟨c + ev v - 2, by omega⟩
  rw [hk, show k + 2 - 2 = k by omega, pow_add,
    show 2 ^ k * 2 ^ 2 * Sacc v = 4 * (2 ^ k * Sacc v) by ring]
  exact Nat.mul_div_cancel_left _ (by norm_num)

theorem stime_zero (x : ℕ) : stime x 0 = 0 := rfl

theorem stime_succ (x i : ℕ) : stime x (i + 1) = stime x i + ev (Sacc^[i] x) := rfl

/-- **Iterates of the `R` test** (n-07f06e2caa). While the records hold,
`R^i x = 2^(s_i - 2 i) S^i x`. -/
theorem Rm_iterate {x : ℕ} (hx : x % 2 = 1) :
    ∀ i, (∀ j ≤ i, 2 * j ≤ stime x j) → Rm^[i] x = 2 ^ (stime x i - 2 * i) * Sacc^[i] x
  | 0, _ => by simp [stime_zero]
  | i + 1, h => by
      have ih := Rm_iterate hx i (fun j hj => h j (by omega))
      have hi1 := h (i + 1) le_rfl
      have hi := h i (by omega)
      rw [stime_succ] at hi1
      rw [Function.iterate_succ_apply', ih, Rm_eq _ _ (Sacc_iter_odd hx i) (by omega),
        Function.iterate_succ_apply', stime_succ]
      congr 2
      omega

/-- Integrality of the `i`-th step while the records hold. -/
theorem integral_iterate_iff {x : ℕ} (hx : x % 2 = 1) (i : ℕ)
    (h : ∀ j ≤ i, 2 * j ≤ stime x j) :
    Integral (Rm^[i] x) ↔ 2 * (i + 1) ≤ stime x (i + 1) := by
  rw [Rm_iterate hx i h, integral_iff _ _ (Sacc_iter_odd hx i), stime_succ]
  have := h i le_rfl
  omega

/-- **The `R` test is criterion (1).** For odd `x`, the `R` test is integral for `n` steps and
then gives a half-integer exactly when `2 i ≤ s_i` for `i ≤ n` and `s_(n+1) + 1 = 2 (n + 1)`. -/
theorem exitAfter_iff_records {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    ExitAfter n x ↔
      (∀ i < n + 1, 2 * i ≤ stime x i) ∧ stime x (n + 1) + 1 = 2 * (n + 1) := by
  constructor
  · rintro ⟨hint, hnot⟩
    have hrec : ∀ i ≤ n, ∀ j ≤ i, 2 * j ≤ stime x j := by
      intro i
      induction i with
      | zero =>
          intro _ j hj
          rw [show j = 0 by omega, stime_zero]
      | succ i ih =>
          intro hi j hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj) with hj' | hj'
          · exact ih (by omega) j (by omega)
          · rw [hj']
            exact (integral_iterate_iff hx i (ih (by omega))).mp (hint i (by omega))
    have hn := hrec n le_rfl
    have hlt : ¬ 2 * (n + 1) ≤ stime x (n + 1) := fun h =>
      hnot ((integral_iterate_iff hx n hn).mpr h)
    have hgt := stime_succ_gt hx n
    have hsn := hn n le_rfl
    exact ⟨fun i hi => hn i (by omega), by omega⟩
  · rintro ⟨hrec, hs⟩
    have hrec' : ∀ i ≤ n, ∀ j ≤ i, 2 * j ≤ stime x j := fun i hi j hj => hrec j (by omega)
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · exact (integral_iterate_iff hx i (hrec' i hi.le)).mpr (hrec (i + 1) (by omega))
    · have := (integral_iterate_iff hx n (hrec' n le_rfl)).mp h
      omega

/-- The `R` test exits at step `n + 1` exactly when the excess first reaches `2` at step
`2 (n + 1)`. -/
theorem exitAfter_iff_firstPassage {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    ExitAfter n x ↔ FirstPassage (2 * (n + 1)) x := by
  rw [exitAfter_iff_records hx, firstPassage_iff_records hx]

/-- **"The list condition is `τ(x) = n`"** (n-07f06e2caa). For odd `x < 4^(n+1)`, `x = x_w` for a
Dyck word `w` of semilength `n` exactly when the `R` test exits at step `n + 1`. -/
theorem mem_list_iff_exitAfter (n x : ℕ) (hx : x < 4 ^ (n + 1)) (hodd : x % 2 = 1) :
    (∃ w : DyckWord, w.semilength = n ∧ xw n w = x) ↔ ExitAfter n x := by
  rw [mem_list_iff_records n x hx hodd, exitAfter_iff_records hodd]

/-! ## Survivors reach `1` -/

theorem T_iter_one : ∀ m, T^[m] 1 = 1 ∨ T^[m] 1 = 2
  | 0 => Or.inl rfl
  | m + 1 => by
      rw [Function.iterate_succ_apply']
      rcases T_iter_one m with h | h <;> rw [h]
      · right
        exact T_odd (a := 0)
      · left
        exact T_even (a := 1)

theorem reachesOneT_iterate_iff (k y : ℕ) : ReachesOneT (T^[k] y) ↔ ReachesOneT y := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t + k, by rw [Function.iterate_add_apply, ht]⟩
  · rintro ⟨t, ht⟩
    by_cases hkt : k ≤ t
    · refine ⟨t - k, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkt, ht]
    · obtain ⟨d, hd⟩ : ∃ d, k = d + t := ⟨k - t, by omega⟩
      rw [hd, Function.iterate_add_apply, ht]
      rcases T_iter_one d with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, by rw [h]; exact T_even (a := 1)⟩

theorem T_iter_two_pow_mul (v : ℕ) : ∀ c, T^[c] (2 ^ c * v) = v
  | 0 => by simp
  | c + 1 => by
      rw [Function.iterate_succ_apply, show 2 ^ (c + 1) * v = 2 * (2 ^ c * v) by ring, T_even,
        T_iter_two_pow_mul v c]

theorem reachesOneT_two_pow_mul (c v : ℕ) : ReachesOneT (2 ^ c * v) ↔ ReachesOneT v := by
  rw [← reachesOneT_iterate_iff c, T_iter_two_pow_mul]

theorem reachesOneT_Sacc {v : ℕ} (hv : v % 2 = 1) : ReachesOneT (Sacc v) ↔ ReachesOneT v := by
  rw [← T_iter_ev hv, reachesOneT_iterate_iff]

/-- One integral `R` step does not change whether `1` is reached; it also keeps `y > 0`. -/
theorem reachesOneT_Rm {y : ℕ} (hy : 0 < y) (h : Integral y) :
    0 < Rm y ∧ (ReachesOneT (Rm y) ↔ ReachesOneT y) := by
  obtain ⟨c, v, hvo, hyv⟩ : ∃ c v, v % 2 = 1 ∧ y = 2 ^ c * v :=
    ⟨y.factorization 2, y / 2 ^ y.factorization 2, by
      have := Nat.not_dvd_ordCompl Nat.prime_two hy.ne'
      omega, (Nat.ordProj_mul_ordCompl_eq_self y 2).symm⟩
  subst hyv
  have h2 := (integral_iff c v hvo).mp h
  rw [Rm_eq c v hvo h2, reachesOneT_two_pow_mul, reachesOneT_Sacc hvo, reachesOneT_two_pow_mul]
  have := Sacc_odd v
  exact ⟨Nat.mul_pos (by positivity) (by omega), Iff.rfl⟩

/-- **Survivors reach `1`** (n-872042f921: "a surviving `u` must reach `1`"). -/
theorem reachesOneT_of_survives {x : ℕ} (hx : 0 < x) (h : Survives x) : ReachesOneT x := by
  obtain ⟨k, hk, a, ha⟩ := h
  induction k generalizing x with
  | zero =>
      rw [Function.iterate_zero_apply] at ha
      rw [ha, show 2 ^ a = 2 ^ a * 1 by ring, reachesOneT_two_pow_mul]
      exact ⟨0, rfl⟩
  | succ k ih =>
      have h0 := reachesOneT_Rm hx (hk 0 (by omega))
      rw [← h0.2]
      refine ih h0.1 (fun i hi => ?_) ?_
      · have := hk (i + 1) (by omega)
        rwa [Function.iterate_succ_apply] at this
      · rwa [Function.iterate_succ_apply] at ha

end CatalanRTest

#print axioms CatalanRTest.Rm_iterate
#print axioms CatalanRTest.exitAfter_iff_records
#print axioms CatalanRTest.exitAfter_iff_firstPassage
#print axioms CatalanRTest.mem_list_iff_exitAfter
#print axioms CatalanRTest.reachesOneT_of_survives
