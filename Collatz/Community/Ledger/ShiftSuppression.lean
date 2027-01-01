import Mathlib

open Finset

namespace CollatzConjecture.ShiftSuppression

/-- The word numerator `K_w = Σ_j 3^(o-1-j) • 2^(i_j)` for a tuple `i`. -/
def Kword {o : ℕ} (i : Fin o → ℕ) : ℤ :=
  ∑ j, (3 : ℤ) ^ (o - 1 - j.val) * (2 : ℤ) ^ (i j)

/-- Strictly increasing tuples with all entries below `t`. -/
def tuples (t o : ℕ) : Finset (Fin o → ℕ) :=
  (Fintype.piFinset fun _ : Fin o => Finset.range t).filter StrictMono

/-- `Ncount t o a` counts increasing tuples below `t` whose word numerator
is congruent to `a` modulo `3^o`. -/
def Ncount (t o : ℕ) (a : ℤ) : ℕ :=
  ((tuples t o).filter fun i => Kword i ≡ a [ZMOD (3 : ℤ) ^ o]).card

theorem two_pow_mod_three (m : ℕ) : (2 : ℤ) ^ m % 3 = if Even m then 1 else 2 := by
  induction m using Nat.twoStepInduction with
  | zero => norm_num [Nat.even_iff]
  | one => norm_num [Nat.even_iff]
  | more m ih1 _ =>
    have h1 : (2 : ℤ) ^ (m + 2) = 4 * (2 : ℤ) ^ m := by ring
    rw [h1, Int.mul_emod, ih1]
    by_cases hm : Even m
    · obtain ⟨r, hr⟩ := hm
      have hev : Even (m + 2) := ⟨r + 1, by omega⟩
      have hmev : Even m := ⟨r, hr⟩
      simp [hmev, hev]
    · have hev : ¬ Even (m + 2) := by
        rintro ⟨r, hr⟩
        exact hm ⟨r - 1, by omega⟩
      simp [hm, hev]

theorem two_pow_not_modEq_zero (m : ℕ) : ¬ (2 : ℤ) ^ m ≡ 0 [ZMOD 3] := by
  intro h
  have hmod : (2 : ℤ) ^ m % 3 = 0 := h
  rw [two_pow_mod_three] at hmod
  split at hmod <;> norm_num at hmod

theorem two_pow_modEq_iff_even (m n : ℕ) :
    (2 : ℤ) ^ m ≡ (2 : ℤ) ^ n [ZMOD 3] ↔ (Even m ↔ Even n) := by
  rw [Int.ModEq, two_pow_mod_three, two_pow_mod_three]
  by_cases hm : Even m <;> by_cases hn : Even n <;> simp [hm, hn]

theorem Kword_split {n : ℕ} (i : Fin (n + 1) → ℕ) :
    Kword i = (2 : ℤ) ^ (i (Fin.last n)) +
      3 * Kword (fun j => i (Fin.castSucc j)) := by
  unfold Kword
  rw [Fin.sum_univ_castSucc]
  rw [Finset.mul_sum]
  conv_lhs => rw [add_comm]
  congr 1
  · have e0 : (Fin.last n).val = n := Fin.val_last n
    simp only [e0]
    have hz : n + 1 - 1 - n = 0 := by omega
    rw [hz, pow_zero, one_mul]
  · apply Finset.sum_congr rfl
    intro j _
    show (3 : ℤ) ^ (n - j.val) * (2 : ℤ) ^ (i (Fin.castSucc j)) =
      3 * ((3 : ℤ) ^ (n - 1 - j.val) * (2 : ℤ) ^ (i (Fin.castSucc j)))
    have hj : j.val < n := j.isLt
    have hexp : n - j.val = (n - 1 - j.val) + 1 := by omega
    rw [hexp, pow_succ]
    ring

theorem Kword_mod_three {n : ℕ} (i : Fin (n + 1) → ℕ) :
    Kword i ≡ (2 : ℤ) ^ (i (Fin.last n)) [ZMOD 3] := by
  rw [Kword_split, Int.modEq_iff_dvd]
  exact ⟨-Kword (fun j => i (Fin.castSucc j)), by ring⟩

theorem mem_tuples {t o : ℕ} {i : Fin o → ℕ} :
    i ∈ tuples t o ↔ StrictMono i ∧ ∀ j, i j < t := by
  simp only [tuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact and_comm

theorem Ncount_eq_zero_of_modEq_zero {o t : ℕ} (ho : 1 ≤ o) {a : ℤ}
    (ha : a ≡ 0 [ZMOD 3]) : Ncount t o a = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ho
  unfold Ncount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hcon
  have hdvd : (3 : ℤ) ∣ a - Kword i := by
    have h1 : (3 : ℤ) ^ (n + 1) ∣ a - Kword i := Int.modEq_iff_dvd.mp hcon
    exact dvd_trans (dvd_pow_self 3 (by omega : n + 1 ≠ 0)) h1
  have hcon3 : Kword i ≡ a [ZMOD 3] := Int.modEq_iff_dvd.mpr hdvd
  have h2 : (2 : ℤ) ^ (i (Fin.last n)) ≡ 0 [ZMOD 3] :=
    (Kword_mod_three i).symm.trans (hcon3.trans ha)
  exact two_pow_not_modEq_zero _ h2

theorem Kword_one (i : Fin 1 → ℕ) : Kword i = (2 : ℤ) ^ (i 0) := by
  simp [Kword]

theorem card_range_filter_mod_two_le (t p : ℕ) (hp : p ≤ 1) :
    ((Finset.range t).filter fun m => m % 2 = p).card ≤ (t + 1) / 2 := by
  have h := Finset.card_le_card_of_injOn (f := fun m : ℕ => m / 2)
    (s := (Finset.range t).filter fun m => m % 2 = p)
    (t := Finset.range ((t + 1) / 2)) (by
      intro m hm
      obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
      have hm2' : m % 2 = p := hm2
      have hm1' : m < t := Finset.mem_range.mp hm1
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      show m / 2 < (t + 1) / 2
      omega) (by
      intro x hx y hy hxy
      obtain ⟨-, hx2⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, hy2⟩ := Finset.mem_filter.mp hy
      have hx2' : x % 2 = p := hx2
      have hy2' : y % 2 = p := hy2
      have hxy' : x / 2 = y / 2 := hxy
      omega)
  simpa using h

theorem Ncount_one_le (t : ℕ) (a : ℤ) : (Ncount t 1 a : ℝ) ≤ (t + 1) / 2 := by
  by_cases ha : a ≡ 0 [ZMOD 3]
  · rw [Ncount_eq_zero_of_modEq_zero (by norm_num) ha]
    simp only [Nat.cast_zero]
    positivity
  · have ha3 : a % 3 = 1 ∨ a % 3 = 2 := by
      have h0 : 0 ≤ a % 3 := Int.emod_nonneg a (by norm_num)
      have h2 : a % 3 < 3 := Int.emod_lt a (by norm_num)
      have hne : a % 3 ≠ 0 := by
        intro h0'
        apply ha
        rw [Int.ModEq, h0']
        simp
      omega
    obtain ⟨p, hp1, hpa⟩ :
        ∃ p : ℕ, p ≤ 1 ∧ ∀ m : ℕ, (2 : ℤ) ^ m ≡ a [ZMOD 3] ↔ m % 2 = p := by
      rcases ha3 with h1 | h2
      · refine ⟨0, by norm_num, fun m => ?_⟩
        have hd : (2 : ℤ) ^ (0 : ℕ) ≡ a [ZMOD 3] := by
          have hce : ((2 : ℤ) ^ (0 : ℕ)) % 3 = a % 3 := by norm_num [h1]
          exact hce
        have key : ∀ m : ℕ, (2 : ℤ) ^ m ≡ a [ZMOD 3] ↔ (2 : ℤ) ^ m ≡ (2 : ℤ) ^ (0 : ℕ) [ZMOD 3] :=
          fun m => ⟨fun h => h.trans hd.symm, fun h => h.trans hd⟩
        rw [key, two_pow_modEq_iff_even, Nat.even_iff, Nat.even_iff]
        simp
      · refine ⟨1, by norm_num, fun m => ?_⟩
        have hd : (2 : ℤ) ^ (1 : ℕ) ≡ a [ZMOD 3] := by
          have hce : ((2 : ℤ) ^ (1 : ℕ)) % 3 = a % 3 := by norm_num [h2]
          exact hce
        have key : ∀ m : ℕ, (2 : ℤ) ^ m ≡ a [ZMOD 3] ↔ (2 : ℤ) ^ m ≡ (2 : ℤ) ^ (1 : ℕ) [ZMOD 3] :=
          fun m => ⟨fun h => h.trans hd.symm, fun h => h.trans hd⟩
        rw [key, two_pow_modEq_iff_even, Nat.even_iff, Nat.even_iff]
        simp only [show ¬ ((1 : ℕ) % 2 = 0) from by norm_num, iff_false]
        omega
    have hcard : Ncount t 1 a ≤ (t + 1) / 2 := by
      have hle := Finset.card_le_card_of_injOn (f := fun i : Fin 1 → ℕ => i 0)
        (s := (tuples t 1).filter fun i => Kword i ≡ a [ZMOD (3 : ℤ) ^ 1])
        (t := (Finset.range t).filter fun m => m % 2 = p) (by
          intro i hi
          obtain ⟨hit, hcon⟩ := Finset.mem_filter.mp hi
          rw [mem_tuples] at hit
          rw [Kword_one] at hcon
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hit.2 0), ?_⟩
          exact (hpa (i 0)).mp (by simpa using hcon)) (by
          intro i _ j _ hij
          funext k
          have hk : k = 0 := Subsingleton.elim k 0
          rw [hk]
          exact hij)
      have h2 := card_range_filter_mod_two_le t p hp1
      unfold Ncount
      omega
    have hle2 : 2 * ((t + 1) / 2) ≤ t + 1 := by omega
    have hcast : ((t + 1) / 2 : ℕ) ≤ ((t : ℝ) + 1) / 2 := by
      have := Nat.cast_le (α := ℝ).mpr hle2
      push_cast at this
      linarith
    refine le_trans (Nat.cast_le.mpr hcard) ?_
    exact hcast

/-- Extend a tuple on `Fin n` by a new last entry. -/
def snoc {n : ℕ} (j : Fin n → ℕ) (m : ℕ) : Fin (n + 1) → ℕ :=
  fun k => if h : k.val < n then j ⟨k.val, h⟩ else m

theorem snoc_castSucc {n : ℕ} (j : Fin n → ℕ) (m : ℕ) (k : Fin n) :
    snoc j m (Fin.castSucc k) = j k := by
  have h : snoc j m (Fin.castSucc k) = j ⟨k.val, k.isLt⟩ := dif_pos k.isLt
  rw [h]

theorem snoc_last {n : ℕ} (j : Fin n → ℕ) (m : ℕ) :
    snoc j m (Fin.last n) = m :=
  dif_neg (by simp)

theorem snoc_strictMono {n : ℕ} {j : Fin n → ℕ} {m : ℕ}
    (hj : StrictMono j) (hm : ∀ k, j k < m) : StrictMono (snoc j m) := by
  intro x y hxy
  have hxyv : x.val < y.val := hxy
  by_cases hy : y.val < n
  · have hx : x.val < n := by omega
    simp only [snoc, dif_pos hx, dif_pos hy]
    exact hj hxy
  · have hx : x.val < n := by
      by_contra hc
      have hyv : y.val = n := by
        have := y.isLt
        omega
      have hxlt := x.isLt
      have hxy' : x = y := Fin.ext (by omega)
      rw [hxy'] at hxy
      exact lt_irrefl _ hxy
    simp only [snoc, dif_pos hx, dif_neg hy]
    exact hm _

theorem snoc_lt {n t m : ℕ} {j : Fin n → ℕ}
    (hj : ∀ k, j k < m) (hm : m < t) : ∀ k, snoc j m k < t := by
  intro k
  by_cases hk : k.val < n
  · simp only [snoc, dif_pos hk]
    exact lt_trans (hj _) hm
  · simp only [snoc, dif_neg hk]
    exact hm

theorem Kword_snoc {n : ℕ} (j : Fin n → ℕ) (m : ℕ) :
    Kword (snoc j m) = (2 : ℤ) ^ m + 3 * Kword j := by
  have hfun : (fun k => snoc j m (Fin.castSucc k)) = j :=
    funext fun k => snoc_castSucc j m k
  rw [Kword_split, snoc_last, hfun]

theorem congr_iff {n : ℕ} (i : Fin (n + 1) → ℕ) (a : ℤ) (m : ℕ)
    (hm : i (Fin.last n) = m) :
    (Kword i ≡ a [ZMOD (3 : ℤ) ^ (n + 1)]) ↔
      ((3 : ℤ) ∣ a - (2 : ℤ) ^ m ∧
        Kword (fun j => i (Fin.castSucc j)) ≡ (a - (2 : ℤ) ^ m) / 3
          [ZMOD (3 : ℤ) ^ n]) := by
  have hsplit : Kword i = (2 : ℤ) ^ m + 3 * Kword (fun j => i (Fin.castSucc j)) := by
    rw [Kword_split, hm]
  constructor
  · intro h
    have hdvd : (3 : ℤ) ^ (n + 1) ∣ a - Kword i := Int.modEq_iff_dvd.mp h
    have hdvd3 : (3 : ℤ) ∣ a - (2 : ℤ) ^ m := by
      have h1 : (3 : ℤ) ∣ a - Kword i :=
        dvd_trans (dvd_pow_self 3 (by omega)) hdvd
      rw [hsplit] at h1
      have e : a - (2 : ℤ) ^ m =
          (a - ((2 : ℤ) ^ m + 3 * Kword (fun j => i (Fin.castSucc j)))) +
            3 * Kword (fun j => i (Fin.castSucc j)) := by ring
      rw [e]
      exact dvd_add h1 (dvd_mul_right 3 _)
    refine ⟨hdvd3, ?_⟩
    obtain ⟨b, hb⟩ := hdvd3
    have hb0 : (a - (2 : ℤ) ^ m) / 3 = b := by omega
    rw [hb0, Int.modEq_iff_dvd]
    have hdvd2 : (3 : ℤ) ^ (n + 1) ∣
        3 * (b - Kword (fun j => i (Fin.castSucc j))) := by
      have e : a - Kword i = 3 * (b - Kword (fun j => i (Fin.castSucc j))) := by
        rw [hsplit]; linarith [hb]
      rwa [e] at hdvd
    have e2 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
    rw [e2] at hdvd2
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ≠ 0)).mp hdvd2
  · rintro ⟨hdvd, hcon⟩
    obtain ⟨b, hb⟩ := hdvd
    have hb0 : (a - (2 : ℤ) ^ m) / 3 = b := by omega
    rw [hb0, Int.modEq_iff_dvd] at hcon
    rw [Int.modEq_iff_dvd, hsplit]
    have e2 : (3 : ℤ) ^ (n + 1) = 3 * (3 : ℤ) ^ n := by ring
    rw [e2]
    have hfin : (3 : ℤ) * (3 : ℤ) ^ n ∣
        3 * (b - Kword (fun j => i (Fin.castSucc j))) :=
      mul_dvd_mul_left 3 hcon
    have e : a - ((2 : ℤ) ^ m + 3 * Kword (fun j => i (Fin.castSucc j))) =
        3 * (b - Kword (fun j => i (Fin.castSucc j))) := by
      linarith [hb]
    rw [e]
    exact hfin

theorem fiber_card {n : ℕ} (t m : ℕ) (hm : m < t) (a : ℤ) :
    (((tuples t (n + 1)).filter fun i => Kword i ≡ a [ZMOD (3 : ℤ) ^ (n + 1)]).filter
      fun i => i (Fin.last n) = m).card
    = if (3 : ℤ) ∣ a - (2 : ℤ) ^ m then Ncount m n ((a - (2 : ℤ) ^ m) / 3) else 0 := by
  by_cases hdvd : (3 : ℤ) ∣ a - (2 : ℤ) ^ m
  · rw [if_pos hdvd]
    unfold Ncount
    apply Finset.card_bij (fun i _ => fun j => i (Fin.castSucc j))
    · intro i hi
      simp only [Finset.mem_filter] at hi
      obtain ⟨⟨hit, hcon⟩, hlast⟩ := hi
      rw [mem_tuples] at hit
      simp only [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_tuples]
        refine ⟨fun x y hxy => hit.1 hxy, fun k => ?_⟩
        have hlt := hit.1 (Fin.castSucc_lt_last k)
        rw [hlast] at hlt
        exact hlt
      · exact ((congr_iff i a m hlast).mp hcon).2
    · intro i hi j hj hij
      simp only [Finset.mem_filter] at hi hj
      obtain ⟨⟨hit, hcon⟩, hilast⟩ := hi
      obtain ⟨⟨hjt, hcon2⟩, hjlast⟩ := hj
      funext k
      by_cases hk : k.val < n
      · have h1 : (fun x => i (Fin.castSucc x)) = (fun x => j (Fin.castSucc x)) := hij
        have h2 := congrFun h1 ⟨k.val, hk⟩
        have hkk : Fin.castSucc ⟨k.val, hk⟩ = k := Fin.ext rfl
        rw [hkk] at h2
        exact h2
      · have hklt := k.isLt
        have hklast : k = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hklast, hilast, hjlast]
    · intro j hj
      simp only [Finset.mem_filter] at hj
      obtain ⟨hjt, hcon⟩ := hj
      rw [mem_tuples] at hjt
      refine ⟨snoc j m, ?_, ?_⟩
      · simp only [Finset.mem_filter]
        refine ⟨⟨?_, ?_⟩, snoc_last j m⟩
        · rw [mem_tuples]
          exact ⟨snoc_strictMono hjt.1 hjt.2, snoc_lt hjt.2 hm⟩
        · have hfun : (fun k => snoc j m (Fin.castSucc k)) = j :=
            funext fun k => snoc_castSucc j m k
          exact (congr_iff (snoc j m) a m (snoc_last j m)).mpr ⟨hdvd, by rwa [hfun]⟩
      · funext k
        exact snoc_castSucc j m k
  · rw [if_neg hdvd]
    have hempty : (((tuples t (n + 1)).filter fun i =>
        Kword i ≡ a [ZMOD (3 : ℤ) ^ (n + 1)]).filter
        fun i => i (Fin.last n) = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hlast
      simp only [Finset.mem_filter] at hi
      obtain ⟨_, hcon⟩ := hi
      exact hdvd ((congr_iff i a m hlast).mp hcon).1
    rw [hempty]
    simp

theorem Ncount_succ {n : ℕ} (t : ℕ) (a : ℤ) :
    Ncount t (n + 1) a = ∑ m ∈ Finset.range t,
      if (3 : ℤ) ∣ a - (2 : ℤ) ^ m then Ncount m n ((a - (2 : ℤ) ^ m) / 3) else 0 := by
  unfold Ncount
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun i : Fin (n + 1) → ℕ => i (Fin.last n)) (t := Finset.range t) ?h]
  · apply Finset.sum_congr rfl
    intro m hm
    rw [fiber_card t m (Finset.mem_range.mp hm) a]
    by_cases hd : (3 : ℤ) ∣ a - (2 : ℤ) ^ m <;> simp [hd, Ncount]
  · intro i hi
    obtain ⟨hit, -⟩ := Finset.mem_filter.mp hi
    rw [mem_tuples] at hit
    exact Finset.mem_range.mpr (hit.2 (Fin.last n))

theorem pair_mono {k : ℕ} {c a₁ a₂ : ℝ} (ha : 0 ≤ a₁) (h12 : a₁ ≤ a₂) (hc : a₂ ≤ c) :
    (c - a₁) ^ k + (c + a₁) ^ k ≤ (c - a₂) ^ k + (c + a₂) ^ k := by
  have hfactor : ∀ x y : ℝ,
      x ^ k - y ^ k = (x - y) * ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i) := by
    intro x y
    exact (geom_sum₂_mul x y k).symm.trans (mul_comm _ _)
  have hA : (c + a₂) ^ k - (c + a₁) ^ k =
      (a₂ - a₁) * ∑ i ∈ Finset.range k, (c + a₂) ^ i * (c + a₁) ^ (k - 1 - i) := by
    rw [hfactor (c + a₂) (c + a₁)]
    congr 1
    ring
  have hB : (c - a₁) ^ k - (c - a₂) ^ k =
      (a₂ - a₁) * ∑ i ∈ Finset.range k, (c - a₁) ^ i * (c - a₂) ^ (k - 1 - i) := by
    rw [hfactor (c - a₁) (c - a₂)]
    congr 1
    ring
  have hsum : ∑ i ∈ Finset.range k, (c - a₁) ^ i * (c - a₂) ^ (k - 1 - i) ≤
      ∑ i ∈ Finset.range k, (c + a₂) ^ i * (c + a₁) ^ (k - 1 - i) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul _ _ (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    · gcongr <;> linarith
    · gcongr <;> linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ a₂ - a₁)
  linarith

theorem midpoint_pow_le {k : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((x + y) / 2) ^ k ≤ (x ^ k + y ^ k) / 2 := by
  have core : ∀ x y : ℝ, 0 ≤ x → x ≤ y → ((x + y) / 2) ^ k ≤ (x ^ k + y ^ k) / 2 := by
    intro x y hx hxy
    have h := pair_mono (k := k) (c := (x + y) / 2) (a₁ := 0) (a₂ := (y - x) / 2)
      (by norm_num) (by linarith) (by linarith)
    have e1 : (x + y) / 2 - (y - x) / 2 = x := by ring
    have e2 : (x + y) / 2 + (y - x) / 2 = y := by ring
    rw [e1, e2] at h
    simp only [sub_zero, add_zero] at h
    linarith
  by_cases hxy : x ≤ y
  · exact core x y hx hxy
  · have h := core y x hy (le_of_not_ge hxy)
    rw [add_comm y x, add_comm (y ^ k) (x ^ k)] at h
    exact h

theorem integral_ge_three_mul_mid {k : ℕ} {mid : ℝ} (hmid : 3 / 2 ≤ mid) :
    3 * mid ^ k ≤ ∫ x in (mid - 3 / 2)..(mid + 3 / 2), x ^ k := by
  have hsub : ∫ x in (mid - 3 / 2)..(mid + 3 / 2), x ^ k =
      ∫ u in (-(3 / 2) : ℝ)..(3 / 2), (mid + u) ^ k := by
    have h := intervalIntegral.integral_comp_add_right (fun x : ℝ => x ^ k) mid
      (a := (-(3 / 2) : ℝ)) (b := (3 / 2 : ℝ))
    have e1 : (-(3 / 2) : ℝ) + mid = mid - 3 / 2 := by ring
    have e2 : (3 / 2 : ℝ) + mid = mid + 3 / 2 := by ring
    rw [e1, e2] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro u _
    show (u + mid) ^ k = (mid + u) ^ k
    rw [add_comm]
  rw [hsub]
  have hpair : ∫ u in (-(3 / 2) : ℝ)..(3 / 2), (mid + u) ^ k =
      ∫ u in (0 : ℝ)..(3 / 2), ((mid + u) ^ k + (mid - u) ^ k) := by
    have h1 : IntervalIntegrable (fun u : ℝ => (mid + u) ^ k) MeasureTheory.volume
        (-(3 / 2)) 0 :=
      (by fun_prop : Continuous fun u : ℝ => (mid + u) ^ k).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun u : ℝ => (mid + u) ^ k) MeasureTheory.volume
        0 (3 / 2) :=
      (by fun_prop : Continuous fun u : ℝ => (mid + u) ^ k).intervalIntegrable _ _
    have hneg : ∫ u in (0 : ℝ)..(3 / 2), (mid + (-u)) ^ k =
        ∫ u in (-(3 / 2) : ℝ)..0, (mid + u) ^ k := by
      have h := intervalIntegral.integral_comp_neg (fun u : ℝ => (mid + u) ^ k)
        (a := (0 : ℝ)) (b := (3 / 2 : ℝ))
      simpa using h
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, ← hneg,
      ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_congr
      intro u _
      show (mid + -u) ^ k + (mid + u) ^ k = (mid + u) ^ k + (mid - u) ^ k
      rw [show mid + -u = mid - u from by ring]
      exact add_comm _ _
    · exact (by fun_prop : Continuous fun u : ℝ => (mid + -u) ^ k).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun u : ℝ => (mid + u) ^ k).intervalIntegrable _ _
  rw [hpair]
  have hmono : ∫ u in (0 : ℝ)..(3 / 2), (2 * mid ^ k) ≤
      ∫ u in (0 : ℝ)..(3 / 2), ((mid + u) ^ k + (mid - u) ^ k) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact intervalIntegrable_const
    · exact (by fun_prop : Continuous fun u : ℝ =>
        (mid + u) ^ k + (mid - u) ^ k).intervalIntegrable _ _
    · intro u hu
      simp only [Set.mem_Icc] at hu
      have h1 : (0 : ℝ) ≤ mid - u := by linarith
      have h2 : (0 : ℝ) ≤ mid + u := by linarith
      have hmid := midpoint_pow_le (k := k) h1 h2
      have e : ((mid - u) + (mid + u)) / 2 = mid := by ring
      rw [e] at hmid
      linarith
  have hconst : ∫ u in (0 : ℝ)..(3 / 2), (2 * mid ^ k) = 3 * mid ^ k := by
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  linarith

theorem pair_bound {o : ℕ} (ho : 2 ≤ o) {y : ℝ} (hy : (o : ℝ) - 1 ≤ y) :
    y ^ (o - 1) + (y + 2) ^ (o - 1) ≤
      (1 / 3) * ∫ x in (y - 2)..(y + 4), x ^ (o - 1) := by
  by_cases ho2 : o = 2
  · subst ho2
    simp only [show (2 : ℕ) - 1 = 1 from rfl]
    rw [integral_pow]
    simp only [pow_one, show ((1 : ℕ) + 1) = 2 from rfl, Nat.cast_ofNat]
    have e : (1 / 3 : ℝ) * (((y + 4) ^ 2 - (y - 2) ^ 2) / 2) = y + (y + 2) := by ring
    rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, e]
  · have ho3 : 3 ≤ o := by omega
    set c := y + 1 with hc
    have hc3 : (3 : ℝ) ≤ c := by
      have ho3r : (3 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho3
      rw [hc]
      linarith
    have hφ := pair_mono (k := o - 1) (c := c) (a₁ := 1) (a₂ := 3 / 2)
      (by norm_num) (by norm_num) (by linarith)
    have e1 : c - 1 = y := by rw [hc]; ring
    have e2 : c + 1 = y + 2 := by rw [hc]; ring
    rw [e1, e2] at hφ
    have hH1 := integral_ge_three_mul_mid (k := o - 1) (mid := c - 3 / 2) (by linarith)
    have hH2 := integral_ge_three_mul_mid (k := o - 1) (mid := c + 3 / 2) (by linarith)
    have ea : c - 3 / 2 - 3 / 2 = y - 2 := by rw [hc]; ring
    have eb : c - 3 / 2 + 3 / 2 = c := by ring
    have ed : c + 3 / 2 - 3 / 2 = c := by ring
    have ec : c + 3 / 2 + 3 / 2 = y + 4 := by rw [hc]; ring
    rw [ea, eb] at hH1
    rw [ed, ec] at hH2
    have hcont : Continuous fun x : ℝ => x ^ (o - 1) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable (y - 2) c) (hcont.intervalIntegrable c (y + 4))
    linarith

theorem three_mul_pow_le {o : ℕ} (ho : 1 ≤ o) {y : ℝ} (hy : 0 ≤ y) :
    3 * (o : ℝ) * y ^ (o - 1) ≤ (y + 2) ^ o - (y - 2) ^ o := by
  have h1 : (y + 2) ^ o =
      ∑ k ∈ Finset.range (o + 1), y ^ k * (2 : ℝ) ^ (o - k) * (o.choose k : ℝ) :=
    add_pow y 2 o
  have h2 : (y - 2) ^ o =
      ∑ k ∈ Finset.range (o + 1), y ^ k * (-2 : ℝ) ^ (o - k) * (o.choose k : ℝ) := by
    have h := add_pow y (-2) o
    rwa [show y + (-2 : ℝ) = y - 2 from by ring] at h
  have hexp : (y + 2) ^ o - (y - 2) ^ o =
      ∑ k ∈ Finset.range (o + 1),
        (o.choose k : ℝ) * y ^ k * (2 : ℝ) ^ (o - k) * (1 - (-1 : ℝ) ^ (o - k)) := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have hneg : (-2 : ℝ) ^ (o - k) = (-1 : ℝ) ^ (o - k) * (2 : ℝ) ^ (o - k) := by
      rw [show (-2 : ℝ) = (-1) * 2 by norm_num, mul_pow]
    rw [hneg]
    ring
  rw [hexp]
  have hterm : (o.choose (o - 1) : ℝ) * y ^ (o - 1) * (2 : ℝ) ^ (o - (o - 1)) *
        (1 - (-1 : ℝ) ^ (o - (o - 1))) = 4 * (o : ℝ) * y ^ (o - 1) := by
    have hc1 : o - (o - 1) = 1 := by omega
    rw [hc1]
    have hchoose : o.choose (o - 1) = o := by
      have h := Nat.choose_symm (n := o) (k := 1) (by omega)
      rw [h, Nat.choose_one_right]
    rw [hchoose]
    simp only [pow_one]
    ring
  have hnn : ∀ k ∈ Finset.range (o + 1), 0 ≤
      (o.choose k : ℝ) * y ^ k * (2 : ℝ) ^ (o - k) * (1 - (-1 : ℝ) ^ (o - k)) := by
    intro k _
    refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg hy _)) (pow_nonneg (by norm_num) _)) ?_
    rcases Nat.even_or_odd (o - k) with ⟨t, ht⟩ | ⟨t, ht⟩
    · have he : (-1 : ℝ) ^ (o - k) = 1 := by
        rw [ht, pow_add, ← mul_pow]
        norm_num
      rw [he]
      norm_num
    · have he2 : (-1 : ℝ) ^ (2 * t) = 1 := by
        rw [pow_mul]
        norm_num
      have he : (-1 : ℝ) ^ (o - k) = -1 := by
        rw [ht, pow_succ, he2, one_mul]
      rw [he]
      norm_num
  have hle := Finset.single_le_sum hnn
    (Finset.mem_range.mpr (show o - 1 < o + 1 by omega))
  rw [hterm] at hle
  have hnonneg : (0 : ℝ) ≤ (o : ℝ) * y ^ (o - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy _)
  linarith

theorem cast_add_sub_one {o : ℕ} (ho : 2 ≤ o) (m : ℕ) :
    (((m + o - 1 : ℕ)) : ℝ) = (m : ℝ) + (o : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ m + o), Nat.cast_add, Nat.cast_one]

theorem full_blocks_le {o r : ℕ} (ho : 2 ≤ o) (K : ℕ) :
    (∑ k ∈ Finset.range K,
      ((((r + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1) +
        (((r + 2 + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1)))
      ≤ (1 / 3) * ∫ x in ((r : ℝ) + (o : ℝ) - 3)..
          ((r : ℝ) + (o : ℝ) - 3 + 6 * ((K : ℕ) : ℝ)), x ^ (o - 1) := by
  induction K with
  | zero =>
    have hsum : (∑ k ∈ Finset.range 0,
        ((((r + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1) +
          (((r + 2 + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1))) = 0 := by
      simp
    have hint : (∫ x in ((r : ℝ) + (o : ℝ) - 3)..
        ((r : ℝ) + (o : ℝ) - 3 + 6 * ((0 : ℕ) : ℝ)), x ^ (o - 1)) = 0 := by
      simp only [Nat.cast_zero, mul_zero, add_zero, intervalIntegral.integral_same]
    rw [hsum, hint]
    norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hcont : Continuous fun x : ℝ => x ^ (o - 1) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hcont.intervalIntegrable ((r : ℝ) + (o : ℝ) - 3)
        ((r : ℝ) + (o : ℝ) - 3 + 6 * ((K : ℕ) : ℝ)))
      (hcont.intervalIntegrable ((r : ℝ) + (o : ℝ) - 3 + 6 * ((K : ℕ) : ℝ))
        ((r : ℝ) + (o : ℝ) - 3 + 6 * (((K + 1 : ℕ)) : ℝ)))
    have hcast1 : (((r + 6 * K + o - 1 : ℕ)) : ℝ) =
        (r : ℝ) + 6 * (K : ℝ) + (o : ℝ) - 1 := by
      have h := cast_add_sub_one ho (r + 6 * K)
      rw [h]
      push_cast <;> ring
    have hcast2 : (((r + 2 + 6 * K + o - 1 : ℕ)) : ℝ) =
        (r : ℝ) + 6 * (K : ℝ) + (o : ℝ) - 1 + 2 := by
      have h := cast_add_sub_one ho (r + 2 + 6 * K)
      rw [h]
      push_cast <;> ring
    have hy : (o : ℝ) - 1 ≤ (r : ℝ) + 6 * (K : ℝ) + (o : ℝ) - 1 := by
      have hnn : (0 : ℝ) ≤ (r : ℝ) + 6 * (K : ℝ) := by positivity
      linarith
    have hpair := pair_bound ho (y := (r : ℝ) + 6 * (K : ℝ) + (o : ℝ) - 1) hy
    rw [hcast1, hcast2]
    have ea : (r : ℝ) + 6 * (K : ℝ) + (o : ℝ) - 1 - 2 =
        (r : ℝ) + (o : ℝ) - 3 + 6 * ((K : ℕ) : ℝ) := by
      push_cast
      ring
    have eb : (r : ℝ) + 6 * (K : ℝ) + (o : ℝ) - 1 + 4 =
        (r : ℝ) + (o : ℝ) - 3 + 6 * (((K + 1 : ℕ)) : ℝ) := by
      push_cast
      ring
    rw [ea, eb] at hpair
    linarith

theorem sum_residue {t s : ℕ} (hs : s < 6) (h : ℕ → ℝ) :
    (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = s), h m) =
      ∑ k ∈ (Finset.range t).filter (fun k => s + 6 * k < t), h (s + 6 * k) := by
  apply Finset.sum_bij (fun m _ => m / 6)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
    refine ⟨by have hd := Nat.div_le_self m 6; omega, ?_⟩
    have hmd := Nat.mod_add_div m 6
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_range] at ha hb
    have h1 := Nat.mod_add_div a 6
    have h2 := Nat.mod_add_div b 6
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    refine ⟨s + 6 * k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hk.2, ?_⟩
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    · show (s + 6 * k) / 6 = k
      rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 6), Nat.div_eq_of_lt hs,
        Nat.zero_add]
  · intro m hm
    have hm2 : m % 6 = s := (Finset.mem_filter.mp hm).2
    have hmd := Nat.mod_add_div m 6
    congr 1
    omega

theorem eq_range_card_of_downward_closed {s : Finset ℕ}
    (hds : ∀ k ∈ s, ∀ j < k, j ∈ s) : s = Finset.range s.card := by
  ext k
  simp only [Finset.mem_range]
  constructor
  · intro hk
    have hsub : Finset.range (k + 1) ⊆ s := by
      intro j hj
      rw [Finset.mem_range] at hj
      by_cases hjk : j = k
      · subst hjk
        exact hk
      · exact hds k hk j (by omega)
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_range] at hcard
    omega
  · intro hk
    by_contra hks
    have hsub : s ⊆ Finset.range k := by
      intro j hj
      rw [Finset.mem_range]
      by_contra hjk
      push_neg at hjk
      rcases eq_or_lt_of_le hjk with h | h
      · subst h
        exact hks hj
      · exact hks (hds j hj k h)
    have hcard := Finset.card_le_card hsub
    simp only [Finset.card_range] at hcard
    omega

theorem sum_bound {o r t : ℕ} (ho : 2 ≤ o) (hr : r < 6) :
    (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r ∨ m % 6 = (r + 2) % 6),
      (((m + o - 1 : ℕ)) : ℝ) ^ (o - 1))
      ≤ ((t : ℝ) + (o : ℝ)) ^ o / (3 * (o : ℝ)) := by
  set h : ℕ → ℝ := fun m => (((m + o - 1 : ℕ)) : ℝ) ^ (o - 1) with hh
  set r₂ := (r + 2) % 6 with hr₂
  have hr₂6 : r₂ < 6 := Nat.mod_lt _ (by norm_num)
  have hne : r ≠ r₂ := by
    rw [hr₂]
    interval_cases r <;> decide
  have hr₂eq_or : r₂ = r + 2 ∨ r₂ + 6 = r + 2 := by
    rw [hr₂]
    interval_cases r <;> decide
  by_cases hempty : (Finset.range t).filter (fun m => m % 6 = r ∨ m % 6 = r₂) = ∅
  · rw [hempty, Finset.sum_empty]
    positivity
  obtain ⟨m0, hm0⟩ :
      ∃ m, m ∈ (Finset.range t).filter (fun m => m % 6 = r ∨ m % 6 = r₂) := by
    by_contra hc
    apply hempty
    rw [Finset.filter_eq_empty_iff]
    intro x hx hxpred
    exact hc ⟨x, Finset.mem_filter.mpr ⟨hx, hxpred⟩⟩
  have hr₂ge : r - 4 ≤ r₂ := by
    rw [hr₂]
    interval_cases r <;> decide
  have hrt3 : r ≤ t + 3 := by
    simp only [Finset.mem_filter, Finset.mem_range] at hm0
    have hm0mod := Nat.mod_add_div m0 6
    rcases hm0.2 with hcase | hcase <;> omega
  have hdecomp0 : (∑ m ∈ (Finset.range t).filter
        (fun m => m % 6 = r ∨ m % 6 = r₂), h m)
      = (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r), h m)
        + (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r₂), h m) := by
    rw [← Finset.sum_union]
    · congr 1
      rw [Finset.filter_or]
    · rw [Finset.disjoint_left]
      intro a ha hab
      simp only [Finset.mem_filter, Finset.mem_range] at ha hab
      exact hne (ha.2.symm.trans hab.2)
  have hsum1 := @sum_residue t r hr h
  have hsum2 := @sum_residue t r₂ hr₂6 h
  have hfilter1 : (Finset.range t).filter (fun k => r + 6 * k < t) =
      Finset.range (((Finset.range t).filter (fun k => r + 6 * k < t)).card) := by
    apply eq_range_card_of_downward_closed
    intro k hk j hjk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, by omega⟩
  have hfilter2 : (Finset.range t).filter (fun k => r₂ + 6 * k < t) =
      Finset.range (((Finset.range t).filter (fun k => r₂ + 6 * k < t)).card) := by
    apply eq_range_card_of_downward_closed
    intro k hk j hjk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, by omega⟩
  set K₁ := ((Finset.range t).filter (fun k => r + 6 * k < t)).card with hK₁
  set K₂ := ((Finset.range t).filter (fun k => r₂ + 6 * k < t)).card with hK₂
  have hbin_bound : ∀ (m : ℕ) (U : ℝ), (((m + o - 1 : ℕ)) : ℝ) + 2 ≤ U →
      (((m + o - 1 : ℕ)) : ℝ) ^ (o - 1) ≤
        (1 / 3) * ∫ x in ((((m + o - 1 : ℕ)) : ℝ) - 2)..U, x ^ (o - 1) := by
    intro m U hU
    set y := (((m + o - 1 : ℕ)) : ℝ) with hy
    have hple := three_mul_pow_le (by omega : 1 ≤ o) (y := y) (by positivity)
    have hpow : (y + 2) ^ o ≤ U ^ o :=
      pow_le_pow_left₀ (by positivity) hU o
    have hint : ∫ x in (y - 2)..U, x ^ (o - 1) = (U ^ o - (y - 2) ^ o) / (o : ℝ) := by
      rw [integral_pow]
      have e : (o - 1) + 1 = o := by omega
      have e2 : ((o - 1 : ℕ) : ℝ) + 1 = (o : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ o), Nat.cast_one]
        ring
      rw [e, e2]
    rw [hint]
    have ho0 : (0 : ℝ) < (o : ℝ) := by exact_mod_cast (by omega : 1 ≤ o)
    rw [show (1 / 3 : ℝ) * ((U ^ o - (y - 2) ^ o) / (o : ℝ)) =
        ((U ^ o - (y - 2) ^ o) / (o : ℝ)) / 3 by ring]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3), le_div_iff₀ ho0]
    linarith
  have ht1 : 1 ≤ t := by
    have h1 := (Finset.mem_filter.mp hm0).1
    have h2 := Finset.mem_range.mp h1
    omega
  by_cases hwrap : r₂ < r
  · -- Wrap case: r₂ + 6 = r + 2, so r ∈ {4, 5} and there is an initial term.
    have hr₂eq : r₂ + 6 = r + 2 := by
      rcases hr₂eq_or with h1 | h1
      · omega
      · exact h1
    have hr4 : 4 ≤ r := by omega
    set J := K₂ - 1 with hJ
    have hPfilter : (Finset.range t).filter (fun k => r + 2 + 6 * k < t) =
        Finset.range J := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      have hkeq : r + 2 + 6 * k = r₂ + 6 * (k + 1) := by omega
      constructor
      · rintro ⟨hkt, hkpred⟩
        have hkB : k + 1 ∈ (Finset.range t).filter (fun k => r₂ + 6 * k < t) := by
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, by omega⟩
        rw [hfilter2] at hkB
        simp only [Finset.mem_range] at hkB
        omega
      · intro hklt
        have hkB : k + 1 ∈ (Finset.range t).filter (fun k => r₂ + 6 * k < t) := by
          rw [hfilter2]
          simp only [Finset.mem_range]
          omega
        simp only [Finset.mem_filter, Finset.mem_range] at hkB
        exact ⟨by omega, by omega⟩
    have hS2split : (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r₂), h m) =
        (if r₂ < t then h r₂ else 0) +
          ∑ k ∈ Finset.range J, h (r + 2 + 6 * k) := by
      rw [hsum2, hfilter2]
      by_cases hinit : r₂ < t
      · rw [if_pos hinit]
        have hK₂pos : 1 ≤ K₂ := by
          have h0mem : (0 : ℕ) ∈ (Finset.range t).filter
              (fun k => r₂ + 6 * k < t) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega⟩
          rw [hfilter2] at h0mem
          simp only [Finset.mem_range] at h0mem
          omega
        have hJK : K₂ = J + 1 := by rw [hJ]; omega
        rw [hJK, Finset.sum_range_succ']
        conv_lhs => rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        have e : r₂ + 6 * (k + 1) = r + 2 + 6 * k := by omega
        rw [e]
      · rw [if_neg hinit]
        have hK₂0 : K₂ = 0 := by
          by_contra hne0
          have h0mem : (0 : ℕ) ∈ (Finset.range t).filter
              (fun k => r₂ + 6 * k < t) := by
            rw [hfilter2]
            simp only [Finset.mem_range]
            omega
          simp only [Finset.mem_filter, Finset.mem_range] at h0mem
          omega
        have hJ0 : J = 0 := by rw [hJ, hK₂0]
        rw [hK₂0, hJ0]
        simp
    have hJKrel : J ≤ K₁ ∧ K₁ ≤ J + 1 := by
      constructor
      · have hsub : (Finset.range t).filter (fun k => r + 2 + 6 * k < t) ⊆
            (Finset.range t).filter (fun k => r + 6 * k < t) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          exact ⟨hk.1, by omega⟩
        rw [hPfilter, hfilter1] at hsub
        have h2 := Finset.range_subset.mp hsub
        by_contra hc
        have h3 := Finset.mem_range.mp (h2 K₁ (by omega : K₁ < J))
        omega
      · have hsub : (Finset.range t).filter (fun k => r + 6 * k < t) ⊆
            Finset.range (J + 1) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]
          by_contra hkle
          push_neg at hkle
          have hkm1 : k - 1 ∈ (Finset.range t).filter
              (fun k => r + 2 + 6 * k < t) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega⟩
          rw [hPfilter] at hkm1
          simp only [Finset.mem_range] at hkm1
          omega
        have hcard := Finset.card_le_card hsub
        simp only [← hK₁, Finset.card_range] at hcard
        exact hcard
    have hS1 : (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r), h m) =
        (∑ k ∈ Finset.range J, h (r + 6 * k)) +
          (if r + 6 * J < t then h (r + 6 * J) else 0) := by
      rw [hsum1, hfilter1]
      by_cases hpart : r + 6 * J < t
      · rw [if_pos hpart]
        have hJlt : J < K₁ := by
          have hmem : J ∈ (Finset.range t).filter (fun k => r + 6 * k < t) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hpart⟩
          rw [hfilter1] at hmem
          exact Finset.mem_range.mp hmem
        have hK₁eq : K₁ = J + 1 := by
          obtain ⟨h1, h2⟩ := hJKrel
          omega
        rw [hK₁eq, Finset.sum_range_succ]
      · rw [if_neg hpart]
        have hK₁eq : K₁ = J := by
          obtain ⟨h1, h2⟩ := hJKrel
          by_contra hne1
          have hlt : J < K₁ := by omega
          have hmem : J ∈ Finset.range K₁ := Finset.mem_range.mpr hlt
          rw [← hfilter1] at hmem
          simp only [Finset.mem_filter, Finset.mem_range] at hmem
          exact hpart hmem.2
        rw [hK₁eq, add_zero]
    have hJbound : r + 6 * J ≤ t + 3 := by
      by_cases hJ0 : J = 0
      · rw [hJ0]
        simp only [mul_zero, add_zero]
        omega
      · have hmem : J - 1 ∈ (Finset.range t).filter
            (fun k => r + 2 + 6 * k < t) := by
          rw [hPfilter]
          simp only [Finset.mem_range]
          omega
        simp only [Finset.mem_filter, Finset.mem_range] at hmem
        omega
    have hpartialb : (if r + 6 * J < t then h (r + 6 * J) else 0) ≤
        (1 / 3) * ∫ x in ((r : ℝ) + (o : ℝ) - 3 + 6 * ((J : ℕ) : ℝ))..
          ((t : ℝ) + (o : ℝ)), x ^ (o - 1) := by
      by_cases hpart : r + 6 * J < t
      · rw [if_pos hpart]
        have hple : (((r + 6 * J + o - 1 : ℕ)) : ℝ) + 2 ≤ (t : ℝ) + (o : ℝ) := by
          have hc := cast_add_sub_one ho (r + 6 * J)
          rw [hc]
          have htR : ((r + 6 * J + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast hpart
          push_cast at htR
          push_cast
          linarith
        have hb := hbin_bound (r + 6 * J) ((t : ℝ) + (o : ℝ)) hple
        have e : (((r + 6 * J + o - 1 : ℕ)) : ℝ) - 2 =
            (r : ℝ) + (o : ℝ) - 3 + 6 * ((J : ℕ) : ℝ) := by
          have hc := cast_add_sub_one ho (r + 6 * J)
          rw [hc]
          push_cast
          ring
        rw [e] at hb
        exact hb
      · rw [if_neg hpart]
        apply mul_nonneg (by norm_num)
        by_cases ho2 : o = 2
        · subst ho2
          simp only [show ((2 : ℕ) - 1) = 1 from rfl]
          rw [integral_pow]
          simp only [pow_one, Nat.cast_one, show ((1 : ℕ) + 1) = 2 from rfl, show (1 : ℝ) + 1 = 2 by norm_num, Nat.cast_ofNat]
          have hLle : (r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((J : ℕ) : ℝ) ≤
              (t : ℝ) + ((2 : ℕ) : ℝ) := by
            have h1 : ((r + 6 * J : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by
              exact_mod_cast hJbound
            push_cast at h1
            linarith
          have hLge : (-1 : ℝ) ≤
              (r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((J : ℕ) : ℝ) := by
            have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
            have h2 : (0 : ℝ) ≤ ((J : ℕ) : ℝ) := by positivity
            simp only [Nat.cast_ofNat]
            linarith
          have hYge : (1 : ℝ) ≤ (t : ℝ) + ((2 : ℕ) : ℝ) := by
            have h1 : ((1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            simp only [Nat.cast_ofNat] at h1 ⊢
            linarith
          have hL2 : ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((J : ℕ) : ℝ)) ^ 2 ≤
              ((t : ℝ) + ((2 : ℕ) : ℝ)) ^ 2 := by
            by_cases hL0 : (0 : ℝ) ≤
                (r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((J : ℕ) : ℝ)
            · exact pow_le_pow_left₀ hL0 hLle 2
            · have hsq1 : ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 +
                  6 * ((J : ℕ) : ℝ)) ^ 2 ≤ 1 := by
                have hLnn : (0 : ℝ) ≤ 1 -
                    ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((J : ℕ) : ℝ)) := by
                  linarith
                have hLnp : (0 : ℝ) ≤ 1 +
                    ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((J : ℕ) : ℝ)) := by
                  linarith
                have hprod := mul_nonneg hLnn hLnp
                nlinarith
              have hsq2 : (1 : ℝ) ≤ ((t : ℝ) + ((2 : ℕ) : ℝ)) ^ 2 := by
                have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hYge 2
                simpa using h
              linarith
          push_cast at hL2
          linarith
        · have ho3 : 3 ≤ o := by omega
          have hLle : (r : ℝ) + (o : ℝ) - 3 + 6 * ((J : ℕ) : ℝ) ≤
              (t : ℝ) + (o : ℝ) := by
            have h1 : ((r + 6 * J : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by
              exact_mod_cast hJbound
            push_cast at h1
            linarith
          have hL0 : (0 : ℝ) ≤ (r : ℝ) + (o : ℝ) - 3 + 6 * ((J : ℕ) : ℝ) := by
            have ho3R : (3 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho3
            have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
            have h2 : (0 : ℝ) ≤ 6 * ((J : ℕ) : ℝ) := by positivity
            linarith
          refine intervalIntegral.integral_nonneg hLle (fun x hx => ?_)
          exact pow_nonneg (le_trans hL0 (Set.mem_Icc.mp hx).1) _
    have hblocks : (∑ k ∈ Finset.range J,
        ((((r + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1) +
          (((r + 2 + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1)))
        ≤ (1 / 3) * ∫ x in ((r : ℝ) + (o : ℝ) - 3)..
            ((r : ℝ) + (o : ℝ) - 3 + 6 * ((J : ℕ) : ℝ)), x ^ (o - 1) :=
      full_blocks_le (r := r) ho J
    have hSeq : (∑ m ∈ (Finset.range t).filter
          (fun m => m % 6 = r ∨ m % 6 = r₂), h m) =
        (if r₂ < t then h r₂ else 0) +
          (∑ k ∈ Finset.range J, (h (r + 6 * k) + h (r + 2 + 6 * k))) +
          (if r + 6 * J < t then h (r + 6 * J) else 0) := by
      have hpair := Finset.sum_add_distrib (s := Finset.range J)
        (f := fun k => h (r + 6 * k)) (g := fun k => h (r + 2 + 6 * k))
      linarith [hdecomp0, hS1, hS2split, hpair]
    set a : ℝ := (r : ℝ) + (o : ℝ) - 3 with ha
    set Y : ℝ := (t : ℝ) + (o : ℝ) with hY
    have hcont : Continuous fun x : ℝ => x ^ (o - 1) := by fun_prop
    have hchain2 : (∫ x in a..(a + 6 * ((J : ℕ) : ℝ)), x ^ (o - 1)) +
        (∫ x in (a + 6 * ((J : ℕ) : ℝ))..Y, x ^ (o - 1)) =
        ∫ x in a..Y, x ^ (o - 1) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hfinal_a : ∫ x in a..Y, x ^ (o - 1) ≤ Y ^ o / (o : ℝ) := by
      by_cases ho2 : o = 2
      · subst ho2
        simp only [show ((2 : ℕ) - 1) = 1 from rfl]
        rw [integral_pow]
        simp only [pow_one, show ((1 : ℕ) + 1) = 2 from rfl, Nat.cast_ofNat]
        have hsq : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
        linarith
      · have ho3 : 3 ≤ o := by omega
        have ha0 : (0 : ℝ) ≤ a := by
          have ho3R : (3 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho3
          have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
          rw [ha]
          linarith
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable (0 : ℝ) a) (hcont.intervalIntegrable a Y)
        have hnn : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..a, x ^ (o - 1) :=
          intervalIntegral.integral_nonneg ha0
            (fun x hx => pow_nonneg (Set.mem_Icc.mp hx).1 _)
        have hint0 : ∫ x in (0 : ℝ)..Y, x ^ (o - 1) = Y ^ o / (o : ℝ) := by
          rw [integral_pow]
          have e : (o - 1) + 1 = o := by omega
          rw [e]
          simp only [zero_pow (by omega : o ≠ 0), sub_zero]
          have e2 : ((o - 1 : ℕ) : ℝ) + 1 = (o : ℝ) := by exact_mod_cast e
          rw [e2]
        linarith
    by_cases hinit : r₂ < t
    · -- Initial term present: tiling starts at a - 6.
      have hinitb : h r₂ ≤ (1 / 3) * ∫ x in (a - 4)..a, x ^ (o - 1) := by
        have hr₂eqR : (r₂ : ℝ) + 6 = (r : ℝ) + 2 := by exact_mod_cast hr₂eq
        have hple : (((r₂ + o - 1 : ℕ)) : ℝ) + 2 ≤ a := by
          have hc := cast_add_sub_one ho r₂
          rw [hc, ha]
          push_cast
          linarith
        have hb := hbin_bound r₂ a hple
        have e : (((r₂ + o - 1 : ℕ)) : ℝ) - 2 = a - 4 := by
          have hc := cast_add_sub_one ho r₂
          rw [hc, ha]
          push_cast
          linarith
        rw [e] at hb
        exact hb
      have hchain1 : (∫ x in (a - 4)..a, x ^ (o - 1)) +
          (∫ x in a..Y, x ^ (o - 1)) = ∫ x in (a - 4)..Y, x ^ (o - 1) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
      have hfinal : ∫ x in (a - 4)..Y, x ^ (o - 1) ≤ Y ^ o / (o : ℝ) := by
        by_cases ho2 : o = 2
        · subst ho2
          simp only [show ((2 : ℕ) - 1) = 1 from rfl]
          rw [integral_pow]
          simp only [pow_one, show ((1 : ℕ) + 1) = 2 from rfl, Nat.cast_ofNat]
          have hsq : (0 : ℝ) ≤ (a - 4) ^ 2 := sq_nonneg (a - 4)
          linarith
        · have ho3 : 3 ≤ o := by omega
          have ha6 : (0 : ℝ) ≤ a - 4 := by
            have ho3R : (3 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho3
            have hr4R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
            rw [ha]
            linarith
          have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
            (hcont.intervalIntegrable (0 : ℝ) (a - 4))
            (hcont.intervalIntegrable (a - 4) Y)
          have hnn : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..(a - 4), x ^ (o - 1) :=
            intervalIntegral.integral_nonneg ha6
              (fun x hx => pow_nonneg (Set.mem_Icc.mp hx).1 _)
          have hint0 : ∫ x in (0 : ℝ)..Y, x ^ (o - 1) = Y ^ o / (o : ℝ) := by
            rw [integral_pow]
            have e : (o - 1) + 1 = o := by omega
            rw [e]
            simp only [zero_pow (by omega : o ≠ 0), sub_zero]
            have e2 : ((o - 1 : ℕ) : ℝ) + 1 = (o : ℝ) := by exact_mod_cast e
            rw [e2]
          linarith
      rw [hSeq, if_pos hinit]
      simp only [hh] at hpartialb hinitb ⊢
      have hY3 : Y ^ o / (3 * (o : ℝ)) = (1 / 3) * (Y ^ o / (o : ℝ)) := by ring
      linarith
    · rw [hSeq, if_neg hinit]
      simp only [hh] at hpartialb ⊢
      have hY3 : Y ^ o / (3 * (o : ℝ)) = (1 / 3) * (Y ^ o / (o : ℝ)) := by ring
      linarith
  · -- Non-wrap case: r₂ = r + 2, so the two classes interleave with no initial term.
    have hr₂eq : r₂ = r + 2 := by
      rcases hr₂eq_or with h1 | h1
      · exact h1
      · omega
    have hPfilter : (Finset.range t).filter (fun k => r + 2 + 6 * k < t) =
        Finset.range K₂ := by
      rw [← hfilter2]
      apply Finset.filter_congr
      intro k _
      rw [hr₂eq]
    have hS2' : (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r₂), h m) =
        ∑ k ∈ Finset.range K₂, h (r + 2 + 6 * k) := by
      rw [hsum2, hfilter2]
      apply Finset.sum_congr rfl
      intro k _
      rw [hr₂eq]
    have hKrel : K₂ ≤ K₁ ∧ K₁ ≤ K₂ + 1 := by
      constructor
      · have hsub : (Finset.range t).filter (fun k => r + 2 + 6 * k < t) ⊆
            (Finset.range t).filter (fun k => r + 6 * k < t) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          exact ⟨hk.1, by omega⟩
        rw [hPfilter, hfilter1] at hsub
        have h2 := Finset.range_subset.mp hsub
        by_contra hc
        have h3 := Finset.mem_range.mp (h2 K₁ (by omega : K₁ < K₂))
        omega
      · have hsub : (Finset.range t).filter (fun k => r + 6 * k < t) ⊆
            Finset.range (K₂ + 1) := by
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          rw [Finset.mem_range]
          by_contra hkle
          push_neg at hkle
          have hkm1 : k - 1 ∈ (Finset.range t).filter
              (fun k => r + 2 + 6 * k < t) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, by omega⟩
          rw [hPfilter] at hkm1
          simp only [Finset.mem_range] at hkm1
          omega
        have hcard := Finset.card_le_card hsub
        simp only [← hK₁, Finset.card_range] at hcard
        exact hcard
    have hS1 : (∑ m ∈ (Finset.range t).filter (fun m => m % 6 = r), h m) =
        (∑ k ∈ Finset.range K₂, h (r + 6 * k)) +
          (if r + 6 * K₂ < t then h (r + 6 * K₂) else 0) := by
      rw [hsum1, hfilter1]
      by_cases hpart : r + 6 * K₂ < t
      · rw [if_pos hpart]
        have hK₂lt : K₂ < K₁ := by
          have hmem : K₂ ∈ (Finset.range t).filter
              (fun k => r + 6 * k < t) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, hpart⟩
          rw [hfilter1] at hmem
          exact Finset.mem_range.mp hmem
        have hK₁eq : K₁ = K₂ + 1 := by
          obtain ⟨h1, h2⟩ := hKrel
          omega
        rw [hK₁eq, Finset.sum_range_succ]
      · rw [if_neg hpart]
        have hK₁eq : K₁ = K₂ := by
          obtain ⟨h1, h2⟩ := hKrel
          by_contra hne1
          have hlt : K₂ < K₁ := by omega
          have hmem : K₂ ∈ Finset.range K₁ := Finset.mem_range.mpr hlt
          rw [← hfilter1] at hmem
          simp only [Finset.mem_filter, Finset.mem_range] at hmem
          exact hpart hmem.2
        rw [hK₁eq, add_zero]
    have hK₂bound : r + 6 * K₂ ≤ t + 3 := by
      by_cases hK0 : K₂ = 0
      · rw [hK0]
        simp only [mul_zero, add_zero]
        omega
      · have hmem : K₂ - 1 ∈ (Finset.range t).filter
            (fun k => r + 2 + 6 * k < t) := by
          rw [hPfilter]
          simp only [Finset.mem_range]
          omega
        simp only [Finset.mem_filter, Finset.mem_range] at hmem
        omega
    have hpartialb : (if r + 6 * K₂ < t then h (r + 6 * K₂) else 0) ≤
        (1 / 3) * ∫ x in ((r : ℝ) + (o : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ))..
          ((t : ℝ) + (o : ℝ)), x ^ (o - 1) := by
      by_cases hpart : r + 6 * K₂ < t
      · rw [if_pos hpart]
        have hple : (((r + 6 * K₂ + o - 1 : ℕ)) : ℝ) + 2 ≤
            (t : ℝ) + (o : ℝ) := by
          have hc := cast_add_sub_one ho (r + 6 * K₂)
          rw [hc]
          have htR : ((r + 6 * K₂ + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by
            exact_mod_cast hpart
          push_cast at htR
          push_cast
          linarith
        have hb := hbin_bound (r + 6 * K₂) ((t : ℝ) + (o : ℝ)) hple
        have e : (((r + 6 * K₂ + o - 1 : ℕ)) : ℝ) - 2 =
            (r : ℝ) + (o : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ) := by
          have hc := cast_add_sub_one ho (r + 6 * K₂)
          rw [hc]
          push_cast
          ring
        rw [e] at hb
        exact hb
      · rw [if_neg hpart]
        apply mul_nonneg (by norm_num)
        by_cases ho2 : o = 2
        · subst ho2
          simp only [show ((2 : ℕ) - 1) = 1 from rfl]
          rw [integral_pow]
          simp only [pow_one, Nat.cast_one, show ((1 : ℕ) + 1) = 2 from rfl, show (1 : ℝ) + 1 = 2 by norm_num, Nat.cast_ofNat]
          have hLle : (r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ) ≤
              (t : ℝ) + ((2 : ℕ) : ℝ) := by
            have h1 : ((r + 6 * K₂ : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by
              exact_mod_cast hK₂bound
            push_cast at h1
            linarith
          have hLge : (-1 : ℝ) ≤
              (r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ) := by
            have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
            have h2 : (0 : ℝ) ≤ ((K₂ : ℕ) : ℝ) := Nat.cast_nonneg _
            simp only [Nat.cast_ofNat]
            linarith
          have hYge : (1 : ℝ) ≤ (t : ℝ) + ((2 : ℕ) : ℝ) := by
            have h1 : ((1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
            simp only [Nat.cast_ofNat] at h1 ⊢
            linarith
          have hL2 : ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 +
                6 * ((K₂ : ℕ) : ℝ)) ^ 2 ≤
              ((t : ℝ) + ((2 : ℕ) : ℝ)) ^ 2 := by
            by_cases hL0 : (0 : ℝ) ≤
                (r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ)
            · exact pow_le_pow_left₀ hL0 hLle 2
            · have hsq1 : ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 +
                  6 * ((K₂ : ℕ) : ℝ)) ^ 2 ≤ 1 := by
                have hLnn : (0 : ℝ) ≤ 1 -
                    ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ)) := by
                  linarith
                have hLnp : (0 : ℝ) ≤ 1 +
                    ((r : ℝ) + ((2 : ℕ) : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ)) := by
                  linarith
                have hprod := mul_nonneg hLnn hLnp
                nlinarith
              have hsq2 : (1 : ℝ) ≤ ((t : ℝ) + ((2 : ℕ) : ℝ)) ^ 2 := by
                have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hYge 2
                simpa using h
              linarith
          push_cast at hL2
          linarith
        · have ho3 : 3 ≤ o := by omega
          have hLle : (r : ℝ) + (o : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ) ≤
              (t : ℝ) + (o : ℝ) := by
            have h1 : ((r + 6 * K₂ : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) := by
              exact_mod_cast hK₂bound
            push_cast at h1
            linarith
          have hL0 : (0 : ℝ) ≤ (r : ℝ) + (o : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ) := by
            have ho3R : (3 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho3
            have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
            have h2 : (0 : ℝ) ≤ 6 * ((K₂ : ℕ) : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg _)
            linarith only [ho3R, h1, h2]
          refine intervalIntegral.integral_nonneg hLle (fun x hx => ?_)
          exact pow_nonneg (le_trans hL0 (Set.mem_Icc.mp hx).1) _
    have hblocks : (∑ k ∈ Finset.range K₂,
        ((((r + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1) +
          (((r + 2 + 6 * k + o - 1 : ℕ)) : ℝ) ^ (o - 1)))
        ≤ (1 / 3) * ∫ x in ((r : ℝ) + (o : ℝ) - 3)..
            ((r : ℝ) + (o : ℝ) - 3 + 6 * ((K₂ : ℕ) : ℝ)), x ^ (o - 1) :=
      full_blocks_le (r := r) ho K₂
    have hSeq : (∑ m ∈ (Finset.range t).filter
          (fun m => m % 6 = r ∨ m % 6 = r₂), h m) =
        (∑ k ∈ Finset.range K₂, (h (r + 6 * k) + h (r + 2 + 6 * k))) +
          (if r + 6 * K₂ < t then h (r + 6 * K₂) else 0) := by
      have hpair := Finset.sum_add_distrib (s := Finset.range K₂)
        (f := fun k => h (r + 6 * k)) (g := fun k => h (r + 2 + 6 * k))
      linarith [hdecomp0, hS1, hS2', hpair]
    set a : ℝ := (r : ℝ) + (o : ℝ) - 3 with ha
    set Y : ℝ := (t : ℝ) + (o : ℝ) with hY
    have hcont : Continuous fun x : ℝ => x ^ (o - 1) := by fun_prop
    have hchain : (∫ x in a..(a + 6 * ((K₂ : ℕ) : ℝ)), x ^ (o - 1)) +
        (∫ x in (a + 6 * ((K₂ : ℕ) : ℝ))..Y, x ^ (o - 1)) =
        ∫ x in a..Y, x ^ (o - 1) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    have hfinal : ∫ x in a..Y, x ^ (o - 1) ≤ Y ^ o / (o : ℝ) := by
      by_cases ho2 : o = 2
      · subst ho2
        simp only [show ((2 : ℕ) - 1) = 1 from rfl]
        rw [integral_pow]
        simp only [pow_one, show ((1 : ℕ) + 1) = 2 from rfl, Nat.cast_ofNat]
        have hsq : (0 : ℝ) ≤ a ^ 2 := sq_nonneg a
        linarith
      · have ho3 : 3 ≤ o := by omega
        have ha0 : (0 : ℝ) ≤ a := by
          have ho3R : (3 : ℝ) ≤ (o : ℝ) := by exact_mod_cast ho3
          have h1 : (0 : ℝ) ≤ (r : ℝ) := by positivity
          rw [ha]
          linarith
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable (0 : ℝ) a) (hcont.intervalIntegrable a Y)
        have hnn : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..a, x ^ (o - 1) :=
          intervalIntegral.integral_nonneg ha0
            (fun x hx => pow_nonneg (Set.mem_Icc.mp hx).1 _)
        have hint0 : ∫ x in (0 : ℝ)..Y, x ^ (o - 1) = Y ^ o / (o : ℝ) := by
          rw [integral_pow]
          have e : (o - 1) + 1 = o := by omega
          rw [e]
          simp only [zero_pow (by omega : o ≠ 0), sub_zero]
          have e2 : ((o - 1 : ℕ) : ℝ) + 1 = (o : ℝ) := by exact_mod_cast e
          rw [e2]
        linarith
    rw [hSeq]
    simp only [hh] at hpartialb ⊢
    have hY3 : Y ^ o / (3 * (o : ℝ)) = (1 / 3) * (Y ^ o / (o : ℝ)) := by ring
    linarith

theorem two_pow_modEq_nine (m : ℕ) : (2 : ℤ) ^ m ≡ (2 : ℤ) ^ (m % 6) [ZMOD 9] := by
  have h64 : (64 : ℤ) ≡ 1 [ZMOD 9] := by decide
  have hpow : ((2 : ℤ) ^ 6) ^ (m / 6) ≡ 1 [ZMOD 9] := by
    have e64 : (2 : ℤ) ^ 6 = 64 := by norm_num
    rw [e64]
    simpa using h64.pow (m / 6)
  have h1 : ((2 : ℤ) ^ 6) ^ (m / 6) * (2 : ℤ) ^ (m % 6) ≡
      (2 : ℤ) ^ (m % 6) [ZMOD 9] := by
    have h := hpow.mul_right ((2 : ℤ) ^ (m % 6))
    rwa [one_mul] at h
  have h2 : (2 : ℤ) ^ m = ((2 : ℤ) ^ 6) ^ (m / 6) * (2 : ℤ) ^ (m % 6) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    exact (Nat.div_add_mod m 6).symm
  rw [h2]
  exact h1

theorem allowed_iff {a : ℤ} {m : ℕ} :
    ((3 : ℤ) ∣ a - (2 : ℤ) ^ m ∧ ¬ ((a - (2 : ℤ) ^ m) / 3 ≡ 0 [ZMOD 3])) ↔
      ((2 : ℤ) ^ m % 3 = a % 3 ∧ (2 : ℤ) ^ m % 9 ≠ a % 9) := by
  have hdvd3 : ((3 : ℤ) ∣ a - (2 : ℤ) ^ m) ↔ (2 : ℤ) ^ m % 3 = a % 3 := by
    have h : ((3 : ℤ) ∣ a - (2 : ℤ) ^ m) ↔ ((2 : ℤ) ^ m ≡ a [ZMOD 3]) := by
      rw [Int.modEq_iff_dvd]
    rw [h]
    exact Iff.rfl
  have hsub : ∀ (hd : (3 : ℤ) ∣ a - (2 : ℤ) ^ m),
      (¬ ((a - (2 : ℤ) ^ m) / 3 ≡ 0 [ZMOD 3])) ↔ ((2 : ℤ) ^ m % 9 ≠ a % 9) := by
    intro hd
    constructor
    · intro hnot heq
      apply hnot
      have h9 : a ≡ (2 : ℤ) ^ m [ZMOD 9] := heq.symm
      obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h9
      show ((a - (2 : ℤ) ^ m) / 3) % 3 = 0
      omega
    · intro hne hcon
      have hq3 : ((a - (2 : ℤ) ^ m) / 3) % 3 = 0 := hcon
      obtain ⟨k, hk⟩ := hd
      have hquot : (a - (2 : ℤ) ^ m) / 3 = k := by omega
      rw [hquot] at hq3
      obtain ⟨j, hj⟩ : (3 : ℤ) ∣ k := by omega
      have hdvd9 : (9 : ℤ) ∣ a - (2 : ℤ) ^ m := ⟨j, by rw [hk, hj]; ring⟩
      have h9 : a ≡ (2 : ℤ) ^ m [ZMOD 9] := by
        apply Int.modEq_iff_dvd.mpr
        have h := dvd_neg.mpr hdvd9
        rwa [neg_sub] at h
      have heq : (2 : ℤ) ^ m % 9 = a % 9 := h9.symm
      exact hne heq
  constructor
  · rintro ⟨hd, hnot⟩
    exact ⟨hdvd3.mp hd, (hsub hd).mp hnot⟩
  · rintro ⟨h3, h9⟩
    exact ⟨hdvd3.mpr h3, (hsub (hdvd3.mpr h3)).mpr h9⟩

theorem shift_suppression_bound : ∀ o : ℕ, 1 ≤ o → ∀ (t : ℕ) (a : ℤ),
    (Ncount t o a : ℝ) ≤ (3 / 2) * (((t : ℝ) + (o : ℝ)) / 3) ^ o /
      ((Nat.factorial o : ℕ) : ℝ) := by
  intro o ho
  induction o, ho using Nat.le_induction with
  | base =>
    intro t a
    have h := Ncount_one_le t a
    simp only [Nat.factorial_one, Nat.cast_one, pow_one]
    linarith
  | succ n hn ih =>
    intro t a
    by_cases ha0 : a ≡ 0 [ZMOD 3]
    · rw [Ncount_eq_zero_of_modEq_zero (o := n + 1) (by omega) ha0]
      simp only [Nat.cast_zero]
      positivity
    · obtain ⟨r, hr6, hchar⟩ : ∃ r : ℕ, r < 6 ∧ ∀ m : ℕ,
          ((3 : ℤ) ∣ a - (2 : ℤ) ^ m ∧
            ¬ ((a - (2 : ℤ) ^ m) / 3 ≡ 0 [ZMOD 3])) ↔
            (m % 6 = r ∨ m % 6 = (r + 2) % 6) := by
        have ha9nn : 0 ≤ a % 9 := Int.emod_nonneg a (by norm_num)
        have ha9lt : a % 9 < 9 := Int.emod_lt a (by norm_num)
        have ha93 : (a % 9) % 3 ≠ 0 := by
          rw [Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)]
          intro h0
          apply ha0
          exact h0
        have hvals : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨ a % 9 = 5 ∨
            a % 9 = 7 ∨ a % 9 = 8 := by omega
        rcases hvals with h9 | h9 | h9 | h9 | h9 | h9
        · refine ⟨2, by norm_num, fun m => ?_⟩
          rw [allowed_iff]
          have hm9 : (2 : ℤ) ^ m % 9 = ((2 : ℤ) ^ (m % 6)) % 9 :=
            two_pow_modEq_nine m
          have hm3 : (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ (m % 6)) % 3 := by
            calc (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ m % 9) % 3 :=
                  (Int.emod_emod_of_dvd ((2 : ℤ) ^ m)
                    (show (3 : ℤ) ∣ 9 by norm_num)).symm
              _ = (((2 : ℤ) ^ (m % 6)) % 9) % 3 := by rw [hm9]
              _ = (2 : ℤ) ^ (m % 6) % 3 :=
                  Int.emod_emod_of_dvd ((2 : ℤ) ^ (m % 6))
                    (show (3 : ℤ) ∣ 9 by norm_num)
          have ha3 : a % 3 = (a % 9) % 3 :=
            (Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)).symm
          have hscases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
              m % 6 = 4 ∨ m % 6 = 5 := by
            have hslt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hscases with hs | hs | hs | hs | hs | hs <;>
            rw [hs] at hm9 hm3 ⊢ <;>
            rw [hm3, hm9, ha3, h9] <;>
            decide
        · refine ⟨3, by norm_num, fun m => ?_⟩
          rw [allowed_iff]
          have hm9 : (2 : ℤ) ^ m % 9 = ((2 : ℤ) ^ (m % 6)) % 9 :=
            two_pow_modEq_nine m
          have hm3 : (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ (m % 6)) % 3 := by
            calc (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ m % 9) % 3 :=
                  (Int.emod_emod_of_dvd ((2 : ℤ) ^ m)
                    (show (3 : ℤ) ∣ 9 by norm_num)).symm
              _ = (((2 : ℤ) ^ (m % 6)) % 9) % 3 := by rw [hm9]
              _ = (2 : ℤ) ^ (m % 6) % 3 :=
                  Int.emod_emod_of_dvd ((2 : ℤ) ^ (m % 6))
                    (show (3 : ℤ) ∣ 9 by norm_num)
          have ha3 : a % 3 = (a % 9) % 3 :=
            (Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)).symm
          have hscases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
              m % 6 = 4 ∨ m % 6 = 5 := by
            have hslt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hscases with hs | hs | hs | hs | hs | hs <;>
            rw [hs] at hm9 hm3 ⊢ <;>
            rw [hm3, hm9, ha3, h9] <;>
            decide
        · refine ⟨4, by norm_num, fun m => ?_⟩
          rw [allowed_iff]
          have hm9 : (2 : ℤ) ^ m % 9 = ((2 : ℤ) ^ (m % 6)) % 9 :=
            two_pow_modEq_nine m
          have hm3 : (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ (m % 6)) % 3 := by
            calc (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ m % 9) % 3 :=
                  (Int.emod_emod_of_dvd ((2 : ℤ) ^ m)
                    (show (3 : ℤ) ∣ 9 by norm_num)).symm
              _ = (((2 : ℤ) ^ (m % 6)) % 9) % 3 := by rw [hm9]
              _ = (2 : ℤ) ^ (m % 6) % 3 :=
                  Int.emod_emod_of_dvd ((2 : ℤ) ^ (m % 6))
                    (show (3 : ℤ) ∣ 9 by norm_num)
          have ha3 : a % 3 = (a % 9) % 3 :=
            (Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)).symm
          have hscases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
              m % 6 = 4 ∨ m % 6 = 5 := by
            have hslt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hscases with hs | hs | hs | hs | hs | hs <;>
            rw [hs] at hm9 hm3 ⊢ <;>
            rw [hm3, hm9, ha3, h9] <;>
            decide
        · refine ⟨1, by norm_num, fun m => ?_⟩
          rw [allowed_iff]
          have hm9 : (2 : ℤ) ^ m % 9 = ((2 : ℤ) ^ (m % 6)) % 9 :=
            two_pow_modEq_nine m
          have hm3 : (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ (m % 6)) % 3 := by
            calc (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ m % 9) % 3 :=
                  (Int.emod_emod_of_dvd ((2 : ℤ) ^ m)
                    (show (3 : ℤ) ∣ 9 by norm_num)).symm
              _ = (((2 : ℤ) ^ (m % 6)) % 9) % 3 := by rw [hm9]
              _ = (2 : ℤ) ^ (m % 6) % 3 :=
                  Int.emod_emod_of_dvd ((2 : ℤ) ^ (m % 6))
                    (show (3 : ℤ) ∣ 9 by norm_num)
          have ha3 : a % 3 = (a % 9) % 3 :=
            (Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)).symm
          have hscases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
              m % 6 = 4 ∨ m % 6 = 5 := by
            have hslt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hscases with hs | hs | hs | hs | hs | hs <;>
            rw [hs] at hm9 hm3 ⊢ <;>
            rw [hm3, hm9, ha3, h9] <;>
            decide
        · refine ⟨0, by norm_num, fun m => ?_⟩
          rw [allowed_iff]
          have hm9 : (2 : ℤ) ^ m % 9 = ((2 : ℤ) ^ (m % 6)) % 9 :=
            two_pow_modEq_nine m
          have hm3 : (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ (m % 6)) % 3 := by
            calc (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ m % 9) % 3 :=
                  (Int.emod_emod_of_dvd ((2 : ℤ) ^ m)
                    (show (3 : ℤ) ∣ 9 by norm_num)).symm
              _ = (((2 : ℤ) ^ (m % 6)) % 9) % 3 := by rw [hm9]
              _ = (2 : ℤ) ^ (m % 6) % 3 :=
                  Int.emod_emod_of_dvd ((2 : ℤ) ^ (m % 6))
                    (show (3 : ℤ) ∣ 9 by norm_num)
          have ha3 : a % 3 = (a % 9) % 3 :=
            (Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)).symm
          have hscases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
              m % 6 = 4 ∨ m % 6 = 5 := by
            have hslt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hscases with hs | hs | hs | hs | hs | hs <;>
            rw [hs] at hm9 hm3 ⊢ <;>
            rw [hm3, hm9, ha3, h9] <;>
            decide
        · refine ⟨5, by norm_num, fun m => ?_⟩
          rw [allowed_iff]
          have hm9 : (2 : ℤ) ^ m % 9 = ((2 : ℤ) ^ (m % 6)) % 9 :=
            two_pow_modEq_nine m
          have hm3 : (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ (m % 6)) % 3 := by
            calc (2 : ℤ) ^ m % 3 = ((2 : ℤ) ^ m % 9) % 3 :=
                  (Int.emod_emod_of_dvd ((2 : ℤ) ^ m)
                    (show (3 : ℤ) ∣ 9 by norm_num)).symm
              _ = (((2 : ℤ) ^ (m % 6)) % 9) % 3 := by rw [hm9]
              _ = (2 : ℤ) ^ (m % 6) % 3 :=
                  Int.emod_emod_of_dvd ((2 : ℤ) ^ (m % 6))
                    (show (3 : ℤ) ∣ 9 by norm_num)
          have ha3 : a % 3 = (a % 9) % 3 :=
            (Int.emod_emod_of_dvd a (show (3 : ℤ) ∣ 9 by norm_num)).symm
          have hscases : m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨
              m % 6 = 4 ∨ m % 6 = 5 := by
            have hslt : m % 6 < 6 := Nat.mod_lt _ (by norm_num)
            omega
          rcases hscases with hs | hs | hs | hs | hs | hs <;>
            rw [hs] at hm9 hm3 ⊢ <;>
            rw [hm3, hm9, ha3, h9] <;>
            decide
      have hn1 : 1 ≤ n := hn
      have h3n : (3 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hfn : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
      have hn1R : (((n + 1 : ℕ)) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (show 0 < n + 1 by omega)).ne'
      have hc0 : (0 : ℝ) ≤ (3 / 2) / ((3 : ℝ) ^ n * ((Nat.factorial n : ℕ) : ℝ)) := by
        positivity
      have hfact : (((n + 1).factorial : ℕ) : ℝ) =
          (((n + 1 : ℕ)) : ℝ) * ((Nat.factorial n : ℕ) : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfin : ((3 / 2) / ((3 : ℝ) ^ n * ((Nat.factorial n : ℕ) : ℝ))) *
            (((t : ℝ) + (((n + 1 : ℕ)) : ℝ)) ^ (n + 1) /
              (3 * (((n + 1 : ℕ)) : ℝ)))
          = (3 / 2) * (((t : ℝ) + (((n + 1 : ℕ)) : ℝ)) / 3) ^ (n + 1) /
              (((n + 1).factorial : ℕ) : ℝ) := by
        have e3 : (3 : ℝ) ^ (n + 1) = (3 : ℝ) ^ n * 3 := by rw [pow_succ]
        rw [hfact, div_pow, e3]
        field_simp
      have hsumB : (∑ m ∈ Finset.range t,
            if m % 6 = r ∨ m % 6 = (r + 2) % 6 then
              (3 / 2) * (((m : ℝ) + (n : ℝ)) / 3) ^ n /
                ((Nat.factorial n : ℕ) : ℝ)
            else 0)
          = ((3 / 2) / ((3 : ℝ) ^ n * ((Nat.factorial n : ℕ) : ℝ))) *
            ∑ m ∈ (Finset.range t).filter
              (fun m => m % 6 = r ∨ m % 6 = (r + 2) % 6),
              (((m + n : ℕ)) : ℝ) ^ n := by
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hm2 : m % 6 = r ∨ m % 6 = (r + 2) % 6
        · rw [if_pos hm2, if_pos hm2, div_pow]
          push_cast
          field_simp
        · rw [if_neg hm2, if_neg hm2, mul_zero]
      calc (Ncount t (n + 1) a : ℝ)
          = ∑ m ∈ Finset.range t,
              if (3 : ℤ) ∣ a - (2 : ℤ) ^ m then
                ((Ncount m n ((a - (2 : ℤ) ^ m) / 3) : ℕ) : ℝ)
              else 0 := by
            rw [Ncount_succ, Nat.cast_sum]
            apply Finset.sum_congr rfl
            intro m _
            by_cases hm : (3 : ℤ) ∣ a - (2 : ℤ) ^ m <;> simp [hm]
        _ ≤ ∑ m ∈ Finset.range t,
              if m % 6 = r ∨ m % 6 = (r + 2) % 6 then
                (3 / 2) * (((m : ℝ) + (n : ℝ)) / 3) ^ n /
                  ((Nat.factorial n : ℕ) : ℝ)
              else 0 := by
            apply Finset.sum_le_sum
            intro m _
            by_cases hall : (3 : ℤ) ∣ a - (2 : ℤ) ^ m ∧
                ¬ ((a - (2 : ℤ) ^ m) / 3 ≡ 0 [ZMOD 3])
            · rw [if_pos hall.1, if_pos ((hchar m).mp hall)]
              exact ih m ((a - (2 : ℤ) ^ m) / 3)
            · have hnotpair : ¬ (m % 6 = r ∨ m % 6 = (r + 2) % 6) :=
                fun hp => hall ((hchar m).mpr hp)
              rw [if_neg hnotpair]
              by_cases hd : (3 : ℤ) ∣ a - (2 : ℤ) ^ m
              · rw [if_pos hd]
                have hsub0 : ((a - (2 : ℤ) ^ m) / 3) ≡ 0 [ZMOD 3] := by
                  by_contra hcon
                  exact hall ⟨hd, hcon⟩
                rw [Ncount_eq_zero_of_modEq_zero hn1 hsub0]
                simp
              · simp [hd]
        _ = ((3 / 2) / ((3 : ℝ) ^ n * ((Nat.factorial n : ℕ) : ℝ))) *
            ∑ m ∈ (Finset.range t).filter
              (fun m => m % 6 = r ∨ m % 6 = (r + 2) % 6),
              (((m + n : ℕ)) : ℝ) ^ n := hsumB
        _ ≤ ((3 / 2) / ((3 : ℝ) ^ n * ((Nat.factorial n : ℕ) : ℝ))) *
            (((t : ℝ) + (((n + 1 : ℕ)) : ℝ)) ^ (n + 1) /
              (3 * (((n + 1 : ℕ)) : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (sum_bound (o := n + 1) (r := r) (t := t) (by omega) hr6) hc0
        _ = (3 / 2) * (((t : ℝ) + (((n + 1 : ℕ)) : ℝ)) / 3) ^ (n + 1) /
              (((n + 1).factorial : ℕ) : ℝ) := hfin

theorem shift_suppression_exp {t o : ℕ} (ht : 1 ≤ t) (ho : 1 ≤ o) (a : ℤ) :
    (Ncount t o a : ℝ) ≤ (3 / 2) * ((t : ℝ) / 3) ^ o /
        ((Nat.factorial o : ℕ) : ℝ) * Real.exp ((o : ℝ) ^ 2 / (t : ℝ)) := by
  have ht0 : (0 : ℝ) < (t : ℝ) := by
    have h1 : 0 < t := by omega
    exact_mod_cast h1
  have htne : (t : ℝ) ≠ 0 := ne_of_gt ht0
  have hofn : ((Nat.factorial o : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos o)).ne'
  have hK : (3 / 2) * (((t : ℝ) + (o : ℝ)) / 3) ^ o /
        ((Nat.factorial o : ℕ) : ℝ)
      = ((3 / 2) * ((t : ℝ) / 3) ^ o / ((Nat.factorial o : ℕ) : ℝ)) *
        (1 + (o : ℝ) / (t : ℝ)) ^ o := by
    have e1 : ((t : ℝ) + (o : ℝ)) / 3 =
        ((t : ℝ) / 3) * (1 + (o : ℝ) / (t : ℝ)) := by
      field_simp
    rw [e1, mul_pow]
    ring
  have hexp : (1 + (o : ℝ) / (t : ℝ)) ^ o ≤ Real.exp ((o : ℝ) ^ 2 / (t : ℝ)) := by
    have h1 : (1 : ℝ) + (o : ℝ) / (t : ℝ) ≤ Real.exp ((o : ℝ) / (t : ℝ)) := by
      have h := Real.add_one_le_exp ((o : ℝ) / (t : ℝ))
      linarith
    have h2 : (1 + (o : ℝ) / (t : ℝ)) ^ o ≤
        (Real.exp ((o : ℝ) / (t : ℝ))) ^ o :=
      pow_le_pow_left₀ (by positivity) h1 o
    have h3 : (Real.exp ((o : ℝ) / (t : ℝ))) ^ o =
        Real.exp ((o : ℝ) ^ 2 / (t : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rwa [h3] at h2
  calc (Ncount t o a : ℝ)
      ≤ (3 / 2) * (((t : ℝ) + (o : ℝ)) / 3) ^ o /
          ((Nat.factorial o : ℕ) : ℝ) :=
        shift_suppression_bound o ho t a
    _ = ((3 / 2) * ((t : ℝ) / 3) ^ o / ((Nat.factorial o : ℕ) : ℝ)) *
          (1 + (o : ℝ) / (t : ℝ)) ^ o := hK
    _ ≤ ((3 / 2) * ((t : ℝ) / 3) ^ o / ((Nat.factorial o : ℕ) : ℝ)) *
          Real.exp ((o : ℝ) ^ 2 / (t : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

end CollatzConjecture.ShiftSuppression
