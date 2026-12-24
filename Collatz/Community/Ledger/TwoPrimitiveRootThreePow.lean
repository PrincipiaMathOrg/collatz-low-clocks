import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

/-! # Two is a primitive root modulo every power of three

The classical fact behind the `3`-adic side of the inverse tree: the powers of `2` run through
all residues prime to `3` modulo `3^(j+1)`.

* `four_pow_three_pow`: `4 ^ 3 ^ j = 1 + 3 ^ (j + 1) * u` with `u ≡ 1 (mod 3)`;
* `three_pow_dvd_of_four_pow`: `4 ^ m ≡ 1 (mod 3 ^ (j + 1))` forces `3 ^ j ∣ m`;
* `two_pow_mod_eq_one_iff`: `2 ^ m ≡ 1 (mod 3 ^ (j + 1))` exactly when `2 * 3 ^ j ∣ m`, so the
  order of `2` is `2 * 3 ^ j`;
* `eq_of_two_pow_mod_eq`: the powers `2 ^ m`, `m < 2 * 3 ^ j`, are distinct modulo `3 ^ (j + 1)`;
* `exists_two_pow_mod`: every `u` prime to `3` is a power of `2` modulo `3 ^ (j + 1)`;
* `exists_pred_mod`: for `a` prime to `3`, the doubling predecessors `2 ^ m * a` of `a` under
  `shortcutStep` meet every class prime to `3` modulo every power of `3`.

All proofs are elementary: a first-order binomial expansion, induction on `j`, and a count
against Euler's totient. -/

namespace CollatzConjecture.TwoPrimitiveRootThreePow

open CollatzConjecture Finset

/-- First-order binomial expansion. -/
theorem one_add_mul_pow (c x : ℕ) (t : ℕ) :
    ∃ w, (1 + c * x) ^ t = 1 + t * (c * x) + c ^ 2 * w := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w + t * x ^ 2 + w * (c * x), ?_⟩
    rw [pow_succ, hw]
    ring

theorem one_lt_three_pow (j : ℕ) : 1 < 3 ^ (j + 1) := by
  have hp : 0 < 3 ^ j := pow_pos (by norm_num) j
  rw [pow_succ]
  omega

/-- `4 ^ 3 ^ j = 1 + 3 ^ (j + 1) * u` with `u ≡ 1 (mod 3)`. -/
theorem four_pow_three_pow (j : ℕ) : ∃ u, 4 ^ 3 ^ j = 1 + 3 ^ (j + 1) * u ∧ u % 3 = 1 := by
  induction j with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ j ih =>
    obtain ⟨u, hu, hu3⟩ := ih
    refine ⟨u + 3 ^ (j + 1) * u ^ 2 + 3 ^ (2 * j + 1) * u ^ 3, ?_, ?_⟩
    · have e : 4 ^ 3 ^ (j + 1) = (4 ^ 3 ^ j) ^ 3 := by rw [pow_succ 3 j, pow_mul]
      rw [e, hu]
      ring
    · have e1 : 3 ^ (j + 1) * u ^ 2 = 3 * (3 ^ j * u ^ 2) := by ring
      have e2 : 3 ^ (2 * j + 1) * u ^ 3 = 3 * (3 ^ (2 * j) * u ^ 3) := by ring
      rw [e1, e2]
      omega

/-- `4 ^ m ≡ 1 (mod 3 ^ (j + 1))` forces `3 ^ j ∣ m`. -/
theorem three_pow_dvd_of_four_pow (j : ℕ) :
    ∀ m : ℕ, 4 ^ m % 3 ^ (j + 1) = 1 → 3 ^ j ∣ m := by
  induction j with
  | zero =>
    intro m _
    simp
  | succ j ih =>
    intro m h
    have hlow : 4 ^ m % 3 ^ (j + 1) = 1 := by
      have hd : 3 ^ (j + 1) ∣ 3 ^ (j + 1 + 1) := pow_dvd_pow 3 (Nat.le_succ _)
      have h1 := Nat.mod_mod_of_dvd (4 ^ m) hd
      rw [h, Nat.mod_eq_of_lt (one_lt_three_pow j)] at h1
      exact h1.symm
    obtain ⟨t, rfl⟩ := ih m hlow
    obtain ⟨u, hu, hu3⟩ := four_pow_three_pow j
    obtain ⟨u', rfl⟩ : ∃ u', u = 3 * u' + 1 := ⟨u / 3, by omega⟩
    obtain ⟨w, hw⟩ := one_add_mul_pow (3 ^ (j + 1)) (3 * u' + 1) t
    have h4 : 4 ^ (3 ^ j * t) =
        1 + t * (3 ^ (j + 1) * (3 * u' + 1)) + (3 ^ (j + 1)) ^ 2 * w := by
      rw [pow_mul, hu, hw]
    have hq := Nat.div_add_mod (4 ^ (3 ^ j * t)) (3 ^ (j + 1 + 1))
    rw [h] at hq
    generalize 4 ^ (3 ^ j * t) / 3 ^ (j + 1 + 1) = q at hq
    have hX : 0 < 3 ^ (j + 1) := pow_pos (by norm_num) _
    have e1 : 3 ^ (j + 1 + 1) * q = 3 ^ (j + 1) * (3 * q) := by
      rw [pow_succ 3 (j + 1)]
      ring
    have e2 : t * (3 ^ (j + 1) * (3 * u' + 1)) + (3 ^ (j + 1)) ^ 2 * w =
        3 ^ (j + 1) * (t * (3 * u' + 1) + 3 ^ (j + 1) * w) := by ring
    have key : 3 ^ (j + 1) * (3 * q) =
        3 ^ (j + 1) * (t * (3 * u' + 1) + 3 ^ (j + 1) * w) := by
      first
        | omega
        | linarith [hq, h4, e1, e2]
    have key' := Nat.eq_of_mul_eq_mul_left hX key
    have e5 : t * (3 * u' + 1) + 3 ^ (j + 1) * w = 3 * (t * u' + 3 ^ j * w) + t := by ring
    have ht : t % 3 = 0 := by omega
    obtain ⟨t', rfl⟩ : ∃ t', t = 3 * t' := ⟨t / 3, by omega⟩
    exact ⟨t', by ring⟩

/-- `2 ^ m mod 3` alternates. -/
theorem two_pow_mod_three (m : ℕ) : 2 ^ m % 3 = if m % 2 = 0 then 1 else 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs <;> omega

/-- **The order of `2` modulo `3 ^ (j + 1)` is `2 * 3 ^ j`.** -/
theorem two_pow_mod_eq_one_iff (j m : ℕ) : 2 ^ m % 3 ^ (j + 1) = 1 ↔ 2 * 3 ^ j ∣ m := by
  constructor
  · intro h
    have h3 : 2 ^ m % 3 = 1 := by
      have hd : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (Nat.succ_ne_zero j)
      have h1 := Nat.mod_mod_of_dvd (2 ^ m) hd
      rw [h] at h1
      omega
    have hm : m % 2 = 0 := by
      have h2 := two_pow_mod_three m
      by_contra hc
      rw [if_neg hc] at h2
      omega
    obtain ⟨m', rfl⟩ : ∃ m', m = 2 * m' := ⟨m / 2, by omega⟩
    have e : (2 : ℕ) ^ (2 * m') = 4 ^ m' := by
      rw [pow_mul]
      norm_num
    rw [e] at h
    exact Nat.mul_dvd_mul_left 2 (three_pow_dvd_of_four_pow j m' h)
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu, _⟩ := four_pow_three_pow j
    obtain ⟨w, hw⟩ := one_add_mul_pow (3 ^ (j + 1)) u t
    have e0 : (2 : ℕ) ^ (2 * 3 ^ j * t) = (4 ^ 3 ^ j) ^ t := by
      rw [mul_assoc, pow_mul, pow_mul]
      norm_num
    have e : (2 : ℕ) ^ (2 * 3 ^ j * t) = 1 + 3 ^ (j + 1) * (t * u + 3 ^ (j + 1) * w) := by
      rw [e0, hu, hw]
      ring
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (one_lt_three_pow j)]

/-- The powers `2 ^ m`, `m < 2 * 3 ^ j`, are distinct modulo `3 ^ (j + 1)`. -/
theorem eq_of_two_pow_mod_eq {j m m' : ℕ} (hm : m ≤ m') (hm' : m' < 2 * 3 ^ j)
    (h : 2 ^ m % 3 ^ (j + 1) = 2 ^ m' % 3 ^ (j + 1)) : m = m' := by
  have hco : Nat.Coprime (3 ^ (j + 1)) (2 ^ m) := Nat.Coprime.pow _ _ (by decide)
  have h1 : Nat.ModEq (3 ^ (j + 1)) (2 ^ m * 2 ^ (m' - m)) (2 ^ m * 1) := by
    rw [← pow_add, Nat.add_sub_of_le hm, mul_one]
    exact h.symm
  have h2 : 2 ^ (m' - m) % 3 ^ (j + 1) = 1 % 3 ^ (j + 1) :=
    Nat.ModEq.cancel_left_of_coprime hco h1
  rw [Nat.mod_eq_of_lt (one_lt_three_pow j)] at h2
  have h5 := (two_pow_mod_eq_one_iff j (m' - m)).1 h2
  have h6 := Nat.eq_zero_of_dvd_of_lt h5 (by omega)
  omega

/-- **Primitive root.** Every `u` prime to `3` is a power of `2` modulo `3 ^ (j + 1)`. -/
theorem exists_two_pow_mod (j : ℕ) {u : ℕ} (hu : ¬3 ∣ u) :
    ∃ m < 2 * 3 ^ j, 2 ^ m % 3 ^ (j + 1) = u % 3 ^ (j + 1) := by
  have hN : 0 < 3 ^ (j + 1) := pow_pos (by norm_num) _
  have hd : 3 ∣ 3 ^ (j + 1) := dvd_pow_self 3 (Nat.succ_ne_zero j)
  have hunit : ∀ x : ℕ, ¬3 ∣ x →
      x % 3 ^ (j + 1) ∈ (range (3 ^ (j + 1))).filter (Nat.Coprime (3 ^ (j + 1))) := by
    intro x hx
    refine mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ hN), Nat.Coprime.pow_left _ ?_⟩
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro h3
    apply hx
    have h1 := Nat.mod_mod_of_dvd x hd
    omega
  have hsub : (range (2 * 3 ^ j)).image (fun m => 2 ^ m % 3 ^ (j + 1)) ⊆
      (range (3 ^ (j + 1))).filter (Nat.Coprime (3 ^ (j + 1))) := by
    intro x hx
    obtain ⟨m, _, rfl⟩ := mem_image.1 hx
    refine hunit (2 ^ m) ?_
    intro h3
    have h2 := two_pow_mod_three m
    have h0 : 2 ^ m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
    split_ifs at h2 <;> omega
  have htot : ((range (3 ^ (j + 1))).filter (Nat.Coprime (3 ^ (j + 1)))).card =
      3 ^ j * (3 - 1) := by
    first
      | exact (Nat.totient_eq_card_coprime _).symm.trans
          (Nat.totient_prime_pow_succ Nat.prime_three j)
      | exact Nat.totient_prime_pow_succ Nat.prime_three j
  have hinj : Set.InjOn (fun m : ℕ => 2 ^ m % 3 ^ (j + 1)) (range (2 * 3 ^ j) : Set ℕ) := by
    intro m hm m' hm' h
    have hm1 := mem_range.1 (mem_coe.1 hm)
    have hm2 := mem_range.1 (mem_coe.1 hm')
    rcases le_total m m' with hle | hle
    · exact eq_of_two_pow_mod_eq hle hm2 h
    · exact (eq_of_two_pow_mod_eq hle hm1 h.symm).symm
  have hcard : ((range (3 ^ (j + 1))).filter (Nat.Coprime (3 ^ (j + 1)))).card ≤
      ((range (2 * 3 ^ j)).image (fun m => 2 ^ m % 3 ^ (j + 1))).card := by
    rw [card_image_of_injOn hinj, card_range, htot]
    omega
  have heq := eq_of_subset_of_card_le hsub hcard
  have hmem := hunit u hu
  rw [← heq] at hmem
  obtain ⟨m, hm, hmu⟩ := mem_image.1 hmem
  exact ⟨m, mem_range.1 hm, hmu⟩

/-- For `a` prime to `3`, the doubling predecessors of `a` meet every class prime to `3` modulo
every power of `3`. -/
theorem exists_pred_mod (j : ℕ) {a u : ℕ} (ha : ¬3 ∣ a) (hu : ¬3 ∣ u) :
    ∃ m, shortcutStep^[m] (2 ^ m * a) = a ∧ 2 ^ m * a % 3 ^ (j + 1) = u % 3 ^ (j + 1) := by
  obtain ⟨s, hs, hsa⟩ := exists_two_pow_mod j ha
  obtain ⟨r, hr, hru⟩ := exists_two_pow_mod j hu
  have hP : 2 ^ (2 * 3 ^ j) % 3 ^ (j + 1) = 1 :=
    (two_pow_mod_eq_one_iff j _).2 (dvd_refl _)
  refine ⟨r + (2 * 3 ^ j - s), shortcutIterate_two_pow_mul _ _, ?_⟩
  have h1 : Nat.ModEq (3 ^ (j + 1)) (2 ^ (r + (2 * 3 ^ j - s)) * a)
      (2 ^ (r + (2 * 3 ^ j - s)) * 2 ^ s) := Nat.ModEq.mul_left _ hsa.symm
  have h2 : 2 ^ (r + (2 * 3 ^ j - s)) * 2 ^ s = 2 ^ r * 2 ^ (2 * 3 ^ j) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h3 : Nat.ModEq (3 ^ (j + 1)) (2 ^ r * 2 ^ (2 * 3 ^ j)) (2 ^ r * 1) :=
    Nat.ModEq.mul_left _
      (show 2 ^ (2 * 3 ^ j) % 3 ^ (j + 1) = 1 % 3 ^ (j + 1) by
        rw [hP, Nat.mod_eq_of_lt (one_lt_three_pow j)])
  rw [h2] at h1
  have h4 := h1.trans h3
  rw [mul_one] at h4
  exact h4.trans hru

end CollatzConjecture.TwoPrimitiveRootThreePow
