import Mathlib

/-! # Periodicity of the Terras-offset energy (p0-proof §2/§6, critic-43 confirmed)

Words `v ∈ W k j` (length `k`, `j` ones) have Terras offset `C(v) = −Σ_i 3^{j−i} 2^{b_i}`;
`κ_r(x) = 9·[3^r ∣ x] − 3·[3^{r−1} ∣ x]`; `E^{(s)}_{k,j} = Σ_{u,v} κ_{j+1+s}(C u − C v)`;
`X^{(s)}(K,j) = E^{(s)}_{K,j} − E^{(s)}_{K−1,j} − E^{(s+1)}_{K−1,j−1}` (definitions verbatim from §6).

* Lift lemma: `four_pow_three_pow` (`4^(3^n) = 1 + 3^(n+1) c`, `3 ∤ c`), `orderOf_two`
  (`ord_{3^(n+1)} 2 = 2·3^n`), `two_pow_lift`, `lift_three_lifts` (shifting the exponent by
  `0, 2·3^n, 4·3^n` runs through the three lifts mod `3^(n+2)` of one class mod `3^(n+1)`),
  `kappa_good`, `Good.sum_unit`, `kappa_lift_sum` (`Σ_t κ_{e+n+2}(Z ± 3^e 2^{y+t·2·3^n}) = 0`).
* Chain lemma: `C_append_true` (`C(v·1) = 3C(v) − 2^{|v|}`), `A_succ_eq`, `block_sum_zero`,
  and `A_periodic`: for `h` depending on `z mod 3^(j+s+1)` with zero lift means,
  `Σ_{v ∈ W K j} h(C v)` is periodic in `K` with period `2·3^(j+s)`.
* `E_periodic : E s (K + 2·3^(j+s)) j = E s K j` and
  `X_periodic : 1 ≤ j → 1 ≤ K → X s (K + 2·3^(j+s)) j = X s K j`. -/

namespace CollatzConjecture.OffsetEnergyPeriodic

open Finset

/-! ## Part 1: the lift lemma -/

/-- LTE at `p = 3`, elementary form: `4^(3^n) = 1 + 3^(n+1) c` with `3 ∤ c`. -/
theorem four_pow_three_pow (n : ℕ) :
    ∃ c : ℤ, (4:ℤ) ^ (3 ^ n) = 1 + 3 ^ (n+1) * c ∧ ¬ (3:ℤ) ∣ c := by
  induction n with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ n ih =>
    obtain ⟨c, hc, h3⟩ := ih
    refine ⟨c + (3 ^ (n+1) * c ^ 2 + 3 ^ (2*n+1) * c ^ 3), ?_, ?_⟩
    · rw [pow_succ 3 n, pow_mul, hc]; ring
    · intro hd
      apply h3
      have h1 : (3:ℤ) ∣ 3 ^ (n+1) * c ^ 2 + 3 ^ (2*n+1) * c ^ 3 :=
        dvd_add (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
          (Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _)
      simpa using dvd_sub hd h1


/-- `2` has order exactly `2·3^n` modulo `3^(n+1)`. -/
theorem orderOf_two (n : ℕ) : orderOf (2 : ZMod (3 ^ (n+1))) = 2 * 3 ^ n := by
  have key : ∀ k : ℕ, (2 : ZMod (3 ^ (n+1))) ^ k = 1 ↔ (2:ℤ) ^ k ≡ 1 [ZMOD (3 ^ (n+1) : ℕ)] := by
    intro k
    rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rfl
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [key, pow_mul]
    obtain ⟨c, hc, -⟩ := four_pow_three_pow n
    norm_num [hc, Int.modEq_iff_dvd]
  · intro p hp hpd
    have hp23 : p = 2 ∨ p = 3 := by
      rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h))
    rw [Ne, key]
    rcases hp23 with rfl | rfl
    · rw [Nat.mul_div_cancel_left _ (by norm_num)]
      intro h
      have h3 : (2:ℤ) ^ 3 ^ n ≡ 1 [ZMOD 3] :=
        Int.ModEq.of_mul_left (3 ^ n) (by rw [← pow_succ]; exact_mod_cast h)
      obtain ⟨k, hk⟩ : Odd (3 ^ n) := Odd.pow (by decide)
      rw [hk, pow_succ, pow_mul] at h3
      have h4 : (2:ℤ) ^ 2 ≡ 1 [ZMOD 3] := by decide
      have := (h4.pow k).mul_right 2
      have := this.symm.trans h3
      norm_num [Int.ModEq] at this
    · rcases n with _ | n
      · norm_num at hpd
      · rw [show 2 * 3 ^ (n+1) / 3 = 2 * 3 ^ n by rw [pow_succ]; omega, pow_mul]
        obtain ⟨c, hc, h3⟩ := four_pow_three_pow n
        norm_num only [hc]
        intro h
        apply h3
        rw [Int.modEq_iff_dvd] at h
        push_cast at h
        have : (3:ℤ) ^ (n+1) * 3 ∣ 3 ^ (n+1) * c := by
          rw [← pow_succ]; simpa using h
        exact (mul_dvd_mul_iff_left (by positivity)).mp this


/-- The lift congruence: shifting the exponent by `t · 2·3^n` (`t < 3`) adds `t·3^(n+1)·(2^y c)`
modulo `3^(n+2)`, where `4^(3^n) = 1 + 3^(n+1) c`. -/
theorem two_pow_lift (n y t : ℕ) (ht : t < 3) {c : ℤ} (hc : (4:ℤ) ^ (3 ^ n) = 1 + 3 ^ (n+1) * c) :
    (2:ℤ) ^ (y + t * (2 * 3 ^ n)) ≡ 2 ^ y + t * 3 ^ (n+1) * (2 ^ y * c) [ZMOD 3 ^ (n+2)] := by
  have e : (2:ℤ) ^ (y + t * (2 * 3 ^ n)) = 2 ^ y * (1 + 3 ^ (n+1) * c) ^ t := by
    rw [← hc, pow_add, mul_comm t, pow_mul, pow_mul]; norm_num
  rw [e, Int.modEq_iff_dvd]
  interval_cases t
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨-(2 ^ y * 3 ^ n * c ^ 2), by ring⟩

/-- **Lift lemma (top digit cycles).** The three exponents `y, y + 2·3^n, y + 4·3^n` give powers of
`2` that agree modulo `3^(n+1)` and are pairwise distinct modulo `3^(n+2)`: they are the three lifts
of one class. -/
theorem lift_three_lifts (n y : ℕ) :
    (∀ t < 3, (2:ℤ) ^ (y + t * (2 * 3 ^ n)) ≡ 2 ^ y [ZMOD 3 ^ (n+1)]) ∧
    ∀ t₁ < 3, ∀ t₂ < 3,
      (2:ℤ) ^ (y + t₁ * (2 * 3 ^ n)) ≡ 2 ^ (y + t₂ * (2 * 3 ^ n)) [ZMOD 3 ^ (n+2)] → t₁ = t₂ := by
  obtain ⟨c, hc, h3⟩ := four_pow_three_pow n
  constructor
  · intro t ht
    have h0 := two_pow_lift n y t ht hc
    rw [show (3:ℤ) ^ (n+2) = 3 ^ (n+1) * 3 by ring] at h0
    have h := h0.of_mul_right 3
    refine h.trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-(t * (2 ^ y * c)), by ring⟩
  · intro t₁ h₁ t₂ h₂ h
    have e := ((two_pow_lift n y t₁ h₁ hc).symm.trans h).trans (two_pow_lift n y t₂ h₂ hc)
    rw [Int.modEq_iff_dvd] at e
    have e' : (3:ℤ) ^ (n+1) * 3 ∣ 3 ^ (n+1) * (((t₂:ℤ) - t₁) * (2 ^ y * c)) := by
      rw [← pow_succ]; convert e using 1; ring
    have e'' := (mul_dvd_mul_iff_left (by positivity)).mp e'
    have hp := Int.prime_three
    rcases hp.dvd_or_dvd e'' with h | h
    · omega
    · rcases hp.dvd_or_dvd h with h | h
      · exact absurd (Int.Prime.dvd_pow' (p := 3) (by norm_num) h) (by norm_num)
      · exact absurd h h3

/-- The kernel `κ_r(x) = 9·[3^r ∣ x] − 3·[3^(r−1) ∣ x]`. -/
def κ (r : ℕ) (x : ℤ) : ℤ :=
  9 * (if (3:ℤ) ^ r ∣ x then 1 else 0) - 3 * (if (3:ℤ) ^ (r-1) ∣ x then 1 else 0)

/-- `h` depends only on `z mod 3^(n+1)` and sums to zero over the three lifts `z + t·3^n`. -/
def Good (n : ℕ) (h : ℤ → ℤ) : Prop :=
  (∀ a b, a ≡ b [ZMOD 3 ^ (n+1)] → h a = h b) ∧ ∀ z, ∑ t ∈ range 3, h (z + t * 3 ^ n) = 0

theorem kappa_good (n : ℕ) : Good n (κ (n+1)) := by
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · have d1 : (3:ℤ) ^ (n+1) ∣ b - a := hab.dvd
    have d0 : (3:ℤ) ^ n ∣ b - a := (pow_dvd_pow 3 (Nat.le_succ n)).trans d1
    have e1 : (3:ℤ) ^ (n+1) ∣ a ↔ (3:ℤ) ^ (n+1) ∣ b :=
      ⟨fun h => by simpa using dvd_add h d1, fun h => by simpa using dvd_sub h d1⟩
    have e0 : (3:ℤ) ^ n ∣ a ↔ (3:ℤ) ^ n ∣ b :=
      ⟨fun h => by simpa using dvd_add h d0, fun h => by simpa using dvd_sub h d0⟩
    simp only [κ, Nat.add_sub_cancel, e1, e0]
  · simp only [κ, Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_zero]
    by_cases hz : (3:ℤ) ^ n ∣ z
    · obtain ⟨w, rfl⟩ := hz
      have key : ∀ t : ℤ, ((3:ℤ) ^ (n+1) ∣ 3 ^ n * w + t * 3 ^ n ↔ (3:ℤ) ∣ w + t) := by
        intro t
        rw [show (3:ℤ) ^ n * w + t * 3 ^ n = 3 ^ n * (w + t) by ring, pow_succ,
          mul_dvd_mul_iff_left (by positivity)]
      have key0 : ∀ t : ℤ, (3:ℤ) ^ n ∣ 3 ^ n * w + t * 3 ^ n :=
        fun t => dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)
      simp only [key, key0, ite_true]
      push_cast
      split_ifs <;> omega
    · have k0 : ∀ t : ℤ, ¬ (3:ℤ) ^ n ∣ z + t * 3 ^ n := fun t h =>
        hz (by simpa using dvd_sub h (dvd_mul_left ((3:ℤ) ^ n) t))
      have k1 : ∀ t : ℤ, ¬ (3:ℤ) ^ (n+1) ∣ z + t * 3 ^ n := fun t h =>
        k0 t ((pow_dvd_pow 3 (Nat.le_succ n)).trans h)
      have a1 : ¬ (3:ℤ) ^ (n+1) ∣ z := by simpa using k1 0
      have a2 : ¬ (3:ℤ) ^ n ∣ z + 3 ^ n := by simpa using k0 1
      have a3 : ¬ (3:ℤ) ^ (n+1) ∣ z + 3 ^ n := by simpa using k1 1
      have a4 : ¬ (3:ℤ) ^ n ∣ z + 2 * 3 ^ n := by simpa using k0 2
      have a5 : ¬ (3:ℤ) ^ (n+1) ∣ z + 2 * 3 ^ n := by simpa using k1 2
      simp [hz, a1, a2, a3, a4, a5]


/-- A good function also sums to zero over `z + t·3^n·c` for any unit `c` mod 3. -/
theorem Good.sum_unit {n : ℕ} {h : ℤ → ℤ} (hh : Good n h) {c : ℤ} (hc : ¬ (3:ℤ) ∣ c) (z : ℤ) :
    ∑ t ∈ range 3, h (z + t * 3 ^ n * c) = 0 := by
  have h0 := hh.2 z
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h0 ⊢
  push_cast at h0 ⊢
  have hcase : c % 3 = 1 ∨ c % 3 = 2 := by omega
  obtain ⟨q, hq⟩ : ∃ q, c = 3 * q + c % 3 := ⟨c / 3, by omega⟩
  have eq : ∀ a b : ℤ, (3:ℤ) ^ (n+1) ∣ b - a → h a = h b := fun a b hab =>
    hh.1 a b (Int.modEq_iff_dvd.mpr hab)
  rcases hcase with h1 | h1 <;> rw [h1] at hq <;> subst hq
  · rw [eq (z + 1 * 3 ^ n * (3 * q + 1)) (z + 1 * 3 ^ n) ⟨-q, by ring⟩,
      eq (z + 2 * 3 ^ n * (3 * q + 1)) (z + 2 * 3 ^ n) ⟨-(2 * q), by ring⟩]
    simpa using h0
  · rw [eq (z + 1 * 3 ^ n * (3 * q + 2)) (z + 2 * 3 ^ n) ⟨-q, by ring⟩,
      eq (z + 2 * 3 ^ n * (3 * q + 2)) (z + 1 * 3 ^ n) ⟨-(2 * q + 1), by ring⟩]
    simp only [zero_mul, add_zero, one_mul] at h0 ⊢
    linarith

/-- **Lift lemma, κ form** (p0-proof §2): if the variable `y` enters as `σ·3^e·2^y` with `σ = ±1`,
then shifting `y` by `t·2·3^n` (`t = 0,1,2`) makes `κ_{e+n+2}` average to zero. -/
theorem kappa_lift_sum (e n y : ℕ) (Z σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∑ t ∈ range 3, κ (e+n+2) (Z + σ * 3 ^ e * 2 ^ (y + t * (2 * 3 ^ n))) = 0 := by
  obtain ⟨c, hc, h3⟩ := four_pow_three_pow n
  have hg := kappa_good (e+n+1)
  have hcongr : ∀ t ∈ range 3, κ (e+n+2) (Z + σ * 3 ^ e * 2 ^ (y + t * (2 * 3 ^ n))) =
      κ (e+n+1+1) ((Z + σ * 3 ^ e * 2 ^ y) + t * 3 ^ (e+n+1) * (σ * 2 ^ y * c)) := by
    intro t ht
    apply hg.1
    have := ((two_pow_lift n y t (mem_range.mp ht) hc).mul_left' (c := 3 ^ e))
    rw [Int.modEq_iff_dvd] at this ⊢
    convert Dvd.dvd.mul_left this σ using 1
    · ring
    · ring
  rw [Finset.sum_congr rfl hcongr]
  apply hg.sum_unit
  intro hd
  have hp := Int.prime_three
  rcases hp.dvd_or_dvd hd with h | h
  · rcases hp.dvd_or_dvd h with h | h
    · rcases hσ with rfl | rfl <;> norm_num at h
    · exact absurd (Int.Prime.dvd_pow' (p := 3) (by norm_num) h) (by norm_num)
  · exact h3 h


/-! ## Part 3: Terras offsets of words, and the chain lemma -/

/-- The Terras offset (p0-proof §6): `C(v) = −Σ_i 3^{j−i} 2^{b_i}` over the ones `b_1 < … < b_j`. -/
def C : List Bool → ℤ
  | [] => 0
  | false :: w => 2 * C w
  | true :: w => -(3:ℤ) ^ (w.count true) + 2 * C w

/-- Words of length `k` with `j` ones. -/
def W (k j : ℕ) : Finset (List Bool) :=
  ((Finset.univ : Finset (Fin k → Bool)).image List.ofFn).filter (·.count true = j)

theorem mem_W {k j : ℕ} {w : List Bool} : w ∈ W k j ↔ w.length = k ∧ w.count true = j := by
  simp only [W, mem_filter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨List.length_ofFn, h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨⟨fun i => w[i.val], List.ofFn_getElem⟩, h⟩

theorem C_append_false (w : List Bool) : C (w ++ [false]) = C w := by
  induction w with
  | nil => simp [C]
  | cons a w ih => cases a <;> simp [C, ih]

theorem C_append_true (w : List Bool) : C (w ++ [true]) = 3 * C w - 2 ^ w.length := by
  induction w with
  | nil => simp [C]
  | cons a w ih =>
    cases a
    · simp only [C, List.cons_append, ih, List.length_cons]; ring
    · simp only [C, List.cons_append, ih, List.length_cons, List.count_append]; simp; ring

theorem sum_W_succ (K j : ℕ) (f : List Bool → ℤ) :
    ∑ w ∈ W (K+1) (j+1), f w =
      ∑ w ∈ W K (j+1), f (w ++ [false]) + ∑ w ∈ W K j, f (w ++ [true]) := by
  have hU : W (K+1) (j+1) = (W K (j+1)).image (· ++ [false]) ∪ (W K j).image (· ++ [true]) := by
    ext w
    simp only [mem_union, mem_image, mem_W]
    constructor
    · rintro ⟨hl, hc⟩
      rcases w.eq_nil_or_concat with rfl | ⟨L, b, rfl⟩
      · simp at hl
      · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
          List.count_append] at hl hc
        cases b
        · left; exact ⟨L, ⟨by omega, by simpa using hc⟩, (List.concat_eq_append ..).symm⟩
        · right; exact ⟨L, ⟨by omega, by simpa using hc⟩, (List.concat_eq_append ..).symm⟩
    · rintro (⟨L, ⟨hl, hc⟩, rfl⟩ | ⟨L, ⟨hl, hc⟩, rfl⟩) <;>
        simp [List.count_append, hl, hc]
  have hdisj : Disjoint ((W K (j+1)).image (· ++ [false])) ((W K j).image (· ++ [true])) := by
    rw [Finset.disjoint_left]
    rintro _ h1 h2
    simp only [mem_image] at h1 h2
    obtain ⟨a, -, rfl⟩ := h1
    obtain ⟨b, -, hb⟩ := h2
    have := congrArg List.getLast? hb
    simp at this
  rw [hU, sum_union hdisj, sum_image (fun x _ y _ h => List.append_cancel_right h),
    sum_image (fun x _ y _ h => List.append_cancel_right h)]

theorem W_zero_right (K : ℕ) : W K 0 = {List.replicate K false} := by
  ext w
  simp only [mem_W, mem_singleton, List.count_eq_zero, List.eq_replicate_iff]
  constructor
  · rintro ⟨hl, hc⟩
    exact ⟨hl, fun b hb => by cases b <;> simp_all⟩
  · rintro ⟨hl, hb⟩
    exact ⟨hl, fun h => by simpa using hb true h⟩

theorem W_zero_left (j : ℕ) : W 0 (j+1) = ∅ := by
  ext w
  simp only [mem_W, List.length_eq_zero_iff, Finset.notMem_empty, iff_false, not_and]
  rintro rfl; simp

theorem C_replicate (K : ℕ) : C (List.replicate K false) = 0 := by
  induction K with
  | zero => rfl
  | succ K ih => simp [List.replicate_succ, C, ih]

/-- Sum of `h ∘ C` over `W K j`. -/
def A (j K : ℕ) (h : ℤ → ℤ) : ℤ := ∑ w ∈ W K j, h (C w)

theorem A_zero (K : ℕ) (h : ℤ → ℤ) : A 0 K h = h 0 := by
  simp [A, W_zero_right, C_replicate]

/-- Appending the last letter: `A_{j+1}(K) = Σ_{y<K} A_j(y)(z ↦ h(3z − 2^y))`. -/
theorem A_succ_eq (j K : ℕ) (h : ℤ → ℤ) :
    A (j+1) K h = ∑ y ∈ range K, A j y (fun z => h (3 * z - 2 ^ y)) := by
  induction K with
  | zero => simp [A, W_zero_left]
  | succ K ih =>
    rw [sum_range_succ, ← ih, A, sum_W_succ]
    congr 1
    · exact sum_congr rfl fun w _ => by rw [C_append_false]
    · exact sum_congr rfl fun w hw => by rw [C_append_true, (mem_W.mp hw).1]


theorem Good.shift {m : ℕ} {h : ℤ → ℤ} (hh : Good (m+1) h) (a : ℤ) :
    Good m (fun z => h (3 * z - a)) := by
  refine ⟨fun x y hxy => hh.1 _ _ ?_, fun z => ?_⟩
  · have := hxy.mul_left' (c := 3)
    rw [show (3:ℤ) * 3 ^ (m+1) = 3 ^ (m+1+1) by ring] at this
    exact this.sub_right a
  · rw [← hh.2 (3 * z - a)]
    exact sum_congr rfl fun t _ => congrArg h (by ring)

theorem Good.neg_add {n : ℕ} {h : ℤ → ℤ} (hh : Good n h) (z : ℤ) : Good n (fun w => h (z - w)) := by
  refine ⟨fun a b hab => hh.1 _ _ (hab.sub_left z), fun w => ?_⟩
  rw [← hh.sum_unit (c := -1) (by norm_num) (z - w)]
  exact sum_congr rfl fun t _ => congrArg h (by ring)

theorem Good.wordSum {n : ℕ} (j K : ℕ) (g : ℤ → ℤ → ℤ) (hg : ∀ w, Good n (fun z => g z w)) :
    Good n (fun z => A j K (g z)) := by
  refine ⟨fun a b hab => sum_congr rfl fun w _ => (hg (C w)).1 a b hab, fun z => ?_⟩
  unfold OffsetEnergyPeriodic.A
  rw [sum_comm]
  exact sum_eq_zero fun w _ => (hg (C w)).2 z

/-- Block cancellation: if `F` sums to zero over every lift coset `{y, y+L, y+2L}`, it sums to zero
over every interval of length `3L`. -/
theorem block_sum_zero (F : ℕ → ℤ) (L : ℕ) (hF : ∀ y, ∑ t ∈ range 3, F (y + t * L) = 0) (a : ℕ) :
    ∑ i ∈ range (L + L + L), F (a + i) = 0 := by
  rw [sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  have := hF (a + i)
  simp only [sum_range_succ, sum_range_zero] at this
  rw [← this]; ring_nf

/-- **Chain lemma / periodicity of word sums.** For `h` good at level `j+s`
(i.e. depending on `z mod 3^(j+s+1)` and lift-mean-zero), `A_j(K)(h)` is periodic in `K`
with period `2·3^(j+s)`. -/
theorem A_periodic (s j : ℕ) : ∀ h : ℤ → ℤ, Good (j+s) h → ∀ K, A j (K + 2 * 3 ^ (j+s)) h = A j K h := by
  induction j with
  | zero => intro h _ K; simp [A_zero]
  | succ j ih =>
    intro h hh K
    rw [show j + 1 + s = (j + s) + 1 by omega] at hh ⊢
    set L := 2 * 3 ^ (j+s) with hL
    have hLL : 2 * 3 ^ (j + s + 1) = L + L + L := by rw [hL, pow_succ]; ring
    have iter : ∀ g, Good (j+s) g → ∀ y t, A j (y + t * L) g = A j y g := by
      intro g hg y t
      induction t with
      | zero => simp
      | succ t iht => rw [show y + (t+1) * L = (y + t * L) + L by ring, ih g hg, iht]
    set F : ℕ → ℤ := fun y => A j y (fun z => h (3 * z - 2 ^ y)) with hF
    have hF0 : ∀ y, ∑ t ∈ range 3, F (y + t * L) = 0 := by
      intro y
      obtain ⟨c, hc, h3⟩ := four_pow_three_pow (j+s)
      have e1 : ∀ t ∈ range 3, F (y + t * L) = A j y (fun z => h (3 * z - 2 ^ (y + t * L))) :=
        fun t _ => iter _ (hh.shift _) y t
      rw [sum_congr rfl e1]
      simp only [A]
      rw [sum_comm]
      refine sum_eq_zero fun w _ => ?_
      have e2 : ∀ t ∈ range 3, h (3 * C w - 2 ^ (y + t * L)) =
          h ((3 * C w - 2 ^ y) + t * 3 ^ (j+s+1) * (-(2 ^ y * c))) := by
        intro t ht
        apply hh.1
        have := (two_pow_lift (j+s) y t (mem_range.mp ht) hc).sub_left (3 * C w)
        rw [Int.modEq_iff_dvd] at this ⊢
        convert this using 1; ring
      rw [sum_congr rfl e2]
      apply hh.sum_unit
      intro hd
      have hp := Int.prime_three
      rcases hp.dvd_or_dvd (dvd_neg.mp hd) with h' | h'
      · exact absurd (Int.Prime.dvd_pow' (p := 3) (by norm_num) h') (by norm_num)
      · exact h3 h'
    rw [hLL, A_succ_eq, A_succ_eq, sum_range_add]
    have := block_sum_zero F L hF0 K
    simp only [hF] at this
    rw [this, add_zero]

/-! ## Part 4: the energy and the prepend cross term (p0-proof §6) -/

def E (s k j : ℕ) : ℤ := ∑ u ∈ W k j, ∑ v ∈ W k j, κ (j+1+s) (C u - C v)

def X (s K j : ℕ) : ℤ := E s K j - E s (K-1) j - E (s+1) (K-1) (j-1)

/-- **Periodicity theorem** (p0-proof §2, Theorem 2): `E^{(s)}_{K,j}` is periodic in `K`
with period `2·3^(j+s)`. -/
theorem E_periodic (s j K : ℕ) : E s (K + 2 * 3 ^ (j+s)) j = E s K j := by
  have hk : ∀ z, Good (j+s) (fun w => κ (j+1+s) (z - w)) := fun z => by
    rw [show j + 1 + s = (j + s) + 1 by omega]; exact (kappa_good (j+s)).neg_add z
  have eE : ∀ K, E s K j = A j K (fun z => A j K (fun w => κ (j+1+s) (z - w))) := fun K => rfl
  rw [eE, eE]
  have inner : (fun z => A j (K + 2 * 3 ^ (j+s)) (fun w => κ (j+1+s) (z - w))) =
      fun z => A j K (fun w => κ (j+1+s) (z - w)) := funext fun z => A_periodic s j _ (hk z) K
  rw [inner]
  exact A_periodic s j _ (Good.wordSum j K (fun z w => κ (j+1+s) (z - w)) fun w => by
    have := kappa_good (j+s)
    rw [show j + 1 + s = (j + s) + 1 by omega]
    refine ⟨fun a b hab => this.1 _ _ (hab.sub_right w), fun z => ?_⟩
    rw [← this.2 (z - w)]
    exact sum_congr rfl fun t _ => congrArg (κ (j+s+1)) (by ring)) K

/-- **Periodicity of the prepend cross term**: `X^{(s)}(K + 2·3^(j+s), j) = X^{(s)}(K, j)`. -/
theorem X_periodic (s j K : ℕ) (hj : 1 ≤ j) (hK : 1 ≤ K) :
    X s (K + 2 * 3 ^ (j+s)) j = X s K j := by
  have h1 := E_periodic (s+1) (j-1) (K-1)
  rw [show j - 1 + (s + 1) = j + s by omega] at h1
  simp only [X]
  rw [show K + 2 * 3 ^ (j+s) - 1 = (K - 1) + 2 * 3 ^ (j+s) by omega, E_periodic, E_periodic, h1]

end CollatzConjecture.OffsetEnergyPeriodic
