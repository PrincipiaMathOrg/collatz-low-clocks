import Mathlib
import Collatz.Community.Ledger.ShortcutBasics

open Finset

namespace CollatzConjecture.PairSync

/-- Pair states `(g,c)`: the pair `(X, 3^g X + c)`. Next state when `X` is even. -/
def nx0 (s : ℕ × ℤ) : ℕ × ℤ :=
  if s.2 % 2 = 0 then (s.1, s.2 / 2) else (s.1 + 1, (3 * s.2 + 1) / 2)

/-- Next state when `X` is odd (at `g = 0`, `c` odd, the two arms are swapped). -/
def nx1 (s : ℕ × ℤ) : ℕ × ℤ :=
  if s.2 % 2 = 0 then (s.1, (3 * s.2 + 1 - 3 ^ s.1) / 2)
  else if s.1 = 0 then (1, (1 - 3 * s.2) / 2) else (s.1 - 1, (s.2 - 3 ^ (s.1 - 1)) / 2)

/-- Unmerged mass after `n` fair steps. -/
noncomputable def p : ℕ → ℕ × ℤ → ℝ
  | 0, s => if s = (0, 0) then 0 else 1
  | n + 1, s => (p n (nx0 s) + p n (nx1 s)) / 2

/-- Discounted (killing rate `ε`) version. -/
noncomputable def Q (ε : ℝ) : ℕ → ℕ × ℤ → ℝ
  | 0, _ => 0
  | n + 1, s => if s = (0, 0) then 0 else ε + (1 - ε) * ((Q ε n (nx0 s) + Q ε n (nx1 s)) / 2)

/-! ### Abstract recursion -/

lemma p_succ (n : ℕ) (s : ℕ × ℤ) : p (n + 1) s = (p n (nx0 s) + p n (nx1 s)) / 2 := rfl

lemma Q_succ (ε : ℝ) (n : ℕ) (s : ℕ × ℤ) : Q ε (n + 1) s =
    if s = (0, 0) then 0 else ε + (1 - ε) * ((Q ε n (nx0 s) + Q ε n (nx1 s)) / 2) := rfl

lemma nx0_zero : nx0 (0, 0) = (0, 0) := by decide
lemma nx1_zero : nx1 (0, 0) = (0, 0) := by decide

lemma p_zero (n : ℕ) : p n (0, 0) = 0 := by
  induction n with
  | zero => simp [p]
  | succ n ih => rw [p_succ, nx0_zero, nx1_zero, ih]; norm_num

lemma p_nonneg (n : ℕ) : ∀ s, 0 ≤ p n s := by
  induction n with
  | zero => intro s; simp only [p]; split_ifs <;> norm_num
  | succ n ih => intro s; rw [p_succ]; linarith [ih (nx0 s), ih (nx1 s)]

lemma p_le_one (n : ℕ) : ∀ s, p n s ≤ 1 := by
  induction n with
  | zero => intro s; simp only [p]; split_ifs <;> norm_num
  | succ n ih => intro s; rw [p_succ]; linarith [ih (nx0 s), ih (nx1 s)]

section
variable {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1)
include h0 h1

lemma Q_nonneg (n : ℕ) : ∀ s, 0 ≤ Q ε n s := by
  induction n with
  | zero => intro s; simp [Q]
  | succ n ih =>
    intro s; rw [Q_succ]; split_ifs
    · exact le_rfl
    · have := mul_nonneg (sub_nonneg.2 h1)
        (div_nonneg (add_nonneg (ih (nx0 s)) (ih (nx1 s))) (by norm_num : (0:ℝ) ≤ 2))
      linarith

lemma Q_le_one (n : ℕ) : ∀ s, Q ε n s ≤ 1 := by
  induction n with
  | zero => intro s; simp [Q]
  | succ n ih =>
    intro s; rw [Q_succ]; split_ifs
    · norm_num
    · have h2 : (Q ε n (nx0 s) + Q ε n (nx1 s)) / 2 ≤ 1 := by linarith [ih (nx0 s), ih (nx1 s)]
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
      linarith

lemma Q_mono_succ (n : ℕ) : ∀ s, Q ε n s ≤ Q ε (n + 1) s := by
  induction n with
  | zero => intro s; exact (by simp [Q] : Q ε 0 s = 0) ▸ Q_nonneg h0 h1 1 s
  | succ n ih =>
    intro s; rw [Q_succ, Q_succ ε (n + 1)]; split_ifs
    · exact le_rfl
    · have h2 : (Q ε n (nx0 s) + Q ε n (nx1 s)) / 2
          ≤ (Q ε (n + 1) (nx0 s) + Q ε (n + 1) (nx1 s)) / 2 := by
        linarith [ih (nx0 s), ih (nx1 s)]
      have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
      linarith

lemma Q_mono {m n : ℕ} (h : m ≤ n) (s : ℕ × ℤ) : Q ε m s ≤ Q ε n s :=
  monotone_nat_of_le_succ (f := fun k => Q ε k s) (fun k => Q_mono_succ h0 h1 k s) h

lemma Q_succ_le (n : ℕ) (s : ℕ × ℤ) :
    Q ε (n + 1) s ≤ ε + (Q ε n (nx0 s) + Q ε n (nx1 s)) / 2 := by
  have a := Q_nonneg h0 h1 n (nx0 s)
  have b := Q_nonneg h0 h1 n (nx1 s)
  rw [Q_succ]; split_ifs
  · linarith
  · have := mul_nonneg h0 (div_nonneg (add_nonneg a b) (by norm_num : (0:ℝ) ≤ 2))
    linarith

lemma Q_step (n : ℕ) (s : ℕ × ℤ) :
    Q ε n s ≤ ε + (Q ε n (nx0 s) + Q ε n (nx1 s)) / 2 :=
  (Q_mono_succ h0 h1 n s).trans (Q_succ_le h0 h1 n s)

lemma p_le_Q (n : ℕ) : ∀ s, (1 - (1 - ε) ^ n) * p n s ≤ Q ε n s := by
  induction n with
  | zero => intro s; simp [Q]
  | succ n ih =>
    intro s
    by_cases hs : s = (0, 0)
    · rw [hs, p_zero, mul_zero]; exact Q_nonneg h0 h1 _ _
    · rw [Q_succ, if_neg hs, p_succ]
      set P := (p n (nx0 s) + p n (nx1 s)) / 2 with hP
      have hP1 : P ≤ 1 := by linarith [p_le_one n (nx0 s), p_le_one n (nx1 s)]
      have h2 : (1 - (1 - ε) ^ n) * P ≤ (Q ε n (nx0 s) + Q ε n (nx1 s)) / 2 := by
        have a := ih (nx0 s); have b := ih (nx1 s); rw [hP]; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
      have h4 := mul_le_mul_of_nonneg_left hP1 h0
      have h5 : (1 - (1 - ε) ^ (n + 1)) * P = ε * P + (1 - ε) * ((1 - (1 - ε) ^ n) * P) := by
        ring
      rw [h5]; linarith
end

/-! ### Shared parity runs -/

/-- 2-adic valuation, with value `0` at `0`. -/
noncomputable def vv (n : ℕ) : ℕ := if n = 0 then 0 else multiplicity 2 n

noncomputable def av (g : ℕ) : ℕ := vv (3 ^ g - 1)

open Classical in
/-- Expected length of the current run of equal parities. -/
noncomputable def L (g : ℕ) (c : ℤ) : ℕ :=
  if g = 0 then 0 else if (2:ℤ) ^ av g ∣ c then av g + 1 else vv c.natAbs

noncomputable def bb (g : ℕ) : ℕ := if g = 0 then 0 else vv g + 3

lemma vv_zero : vv 0 = 0 := by unfold vv; exact if_pos rfl

lemma vv_eq {n : ℕ} (h : n ≠ 0) : vv n = multiplicity 2 n := by unfold vv; exact if_neg h

lemma val_nat (j m : ℕ) (hm : Odd m) : vv (2 ^ j * m) = j := by
  have hm0 : m ≠ 0 := by rintro rfl; exact absurd hm (by decide)
  rw [vv_eq (mul_ne_zero (by positivity) hm0)]
  apply multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl)
  rintro ⟨t, ht⟩
  have h2 : 2 ^ j * m = 2 ^ j * (2 * t) := by rw [ht]; ring
  have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) h2
  obtain ⟨u, hu⟩ := hm
  omega

lemma vv_one : vv 1 = 0 := by
  have h := val_nat 0 1 (by decide)
  rwa [pow_zero, one_mul] at h

lemma vv_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : vv (a * b) = vv a + vv b := by
  obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  obtain ⟨k, n, hn, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb
  rw [show 2 ^ j * m * (2 ^ k * n) = 2 ^ (j + k) * (m * n) by ring,
    val_nat _ _ (hm.mul hn), val_nat _ _ hm, val_nat _ _ hn]

lemma val_int (j : ℕ) (o : ℤ) (ho : Odd o) : vv (2 ^ j * o).natAbs = j := by
  rw [Int.natAbs_mul, Int.natAbs_pow]
  exact val_nat j _ (Int.natAbs_odd.2 ho)

lemma int_decomp (d : ℤ) (hd : d ≠ 0) : ∃ (j : ℕ) (o : ℤ), Odd o ∧ d = 2 ^ j * o := by
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hd)
  have h1 : (d.natAbs : ℤ) = 2 ^ k * m := by exact_mod_cast he
  have h2 : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Int.natAbs_eq d with h | h
  · exact ⟨k, m, h2, by rw [h, h1]⟩
  · exact ⟨k, -m, h2.neg, by rw [h, h1]; ring⟩

lemma av_spec (g : ℕ) (hg : g ≠ 0) :
    ∃ (A : ℕ) (o : ℤ), Odd o ∧ av g = A + 1 ∧ (3:ℤ) ^ g = 1 + 2 ^ (A + 1) * o := by
  have h3 : 3 ≤ 3 ^ g := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ g := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hg)
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 ^ g - 1) (by omega)
  have hk : k ≠ 0 := by
    rintro rfl
    have : Odd (3 ^ g) := Odd.pow (by decide)
    obtain ⟨r, hr⟩ := this
    obtain ⟨t, ht⟩ := hm
    rw [pow_zero, one_mul] at he
    omega
  obtain ⟨A, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  refine ⟨A, m, by exact_mod_cast hm, ?_, ?_⟩
  · unfold av; rw [he]; exact val_nat _ _ hm
  · have h4 : 3 ^ g = 1 + 2 ^ (A + 1) * m := by
      have : 3 ^ g = 1 + (3 ^ g - 1) := by omega
      rw [this, he]
    exact_mod_cast h4

lemma three_mod (k : ℕ) : (3:ℤ) ^ (2 * k + 1) % 4 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show (3:ℤ) ^ (2 * (k + 1) + 1) = 9 * 3 ^ (2 * k + 1) by ring]; omega

lemma av_le (g : ℕ) (hg : g ≠ 0) : av g ≤ vv g + 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Nat.even_or_odd g with h | h
  · have key := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) hg h
    have h4 : multiplicity 2 (3 + 1) = 2 := by
      rw [show (3 + 1 : ℕ) = 2 ^ 2 * 1 by norm_num, ← vv_eq (by norm_num)]
      exact val_nat 2 1 (by decide)
    have h2 : multiplicity 2 (3 - 1) = 1 := by
      rw [show (3 - 1 : ℕ) = 2 ^ 1 * 1 by norm_num, ← vv_eq (by norm_num)]
      exact val_nat 1 1 (by decide)
    have h3 : 1 < 3 ^ g := Nat.one_lt_pow hg (by norm_num)
    rw [one_pow, h4, h2, ← vv_eq hg, ← vv_eq (by omega)] at key
    unfold av; omega
  · obtain ⟨A, o, ho, hA, he⟩ := av_spec g hg
    have : A = 0 := by
      by_contra hA0
      obtain ⟨B, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hA0
      obtain ⟨k, rfl⟩ := h
      have h9 := three_mod k
      rw [he, show (1 + 2 ^ (B.succ + 1) * o : ℤ) = 1 + 4 * (2 ^ B * o) by
        rw [Nat.succ_eq_add_one]; ring] at h9
      omega
    omega

lemma L_dvd {g : ℕ} {c : ℤ} (hg : g ≠ 0) (h : (2:ℤ) ^ av g ∣ c) : L g c = av g + 1 := by
  unfold L; rw [if_neg hg, if_pos h]

lemma pow_dvd_odd {a j : ℕ} {o : ℤ} (ho : Odd o) (h : (2:ℤ) ^ a ∣ 2 ^ j * o) : a ≤ j := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  obtain ⟨t, ht⟩ := h
  have : o = 2 * (2 ^ r * t) := by
    have h2 : (2:ℤ) ^ j ≠ 0 := by positivity
    apply mul_left_cancel₀ h2
    rw [ht]; ring
  obtain ⟨u, hu⟩ := ho
  omega

lemma L_eq {g j : ℕ} {o : ℤ} (hg : g ≠ 0) (ho : Odd o) (hj : j < av g) :
    L g (2 ^ j * o) = j := by
  unfold L
  rw [if_neg hg, if_neg (fun h => absurd (pow_dvd_odd ho h) (by omega)), val_int _ _ ho]

lemma L_odd {g : ℕ} {c : ℤ} (hc : c % 2 ≠ 0) : L g c = 0 := by
  by_cases hg : g = 0
  · unfold L; rw [if_pos hg]
  · obtain ⟨A, o, ho, hA, he⟩ := av_spec g hg
    have := L_eq (g := g) (j := 0) (o := c) hg (Int.odd_iff.2 (by omega)) (by omega)
    rwa [pow_zero, one_mul] at this

lemma L_zero (c : ℤ) : L 0 c = 0 := by unfold L; rw [if_pos rfl]

lemma L_le (g : ℕ) (c : ℤ) : L g c ≤ bb g := by
  by_cases hg : g = 0
  · subst hg; rw [L_zero]; exact Nat.zero_le _
  · have hb : bb g = vv g + 3 := by unfold bb; rw [if_neg hg]
    have ha := av_le g hg
    by_cases h : (2:ℤ) ^ av g ∣ c
    · rw [L_dvd hg h]; omega
    · have hc : c ≠ 0 := by rintro rfl; exact h (dvd_zero _)
      obtain ⟨j, o, ho, rfl⟩ := int_decomp c hc
      have hj : j < av g := by
        by_contra hn; push Not at hn
        exact h (Dvd.dvd.mul_right (pow_dvd_pow 2 hn) o)
      rw [L_eq hg ho hj]; omega

/-- Along a shared step the run length drops by one on average. -/
lemma L_lazy {g : ℕ} {c : ℤ} (hg : g ≠ 0) (hc : c % 2 = 0) :
    L g (c / 2) + L g ((3 * c + 1 - 3 ^ g) / 2) + 2 ≤ 2 * L g c := by
  obtain ⟨A, o, ho, hA, he⟩ := av_spec g hg
  obtain ⟨d, rfl⟩ : ∃ d, c = 2 * d := ⟨c / 2, by omega⟩
  have e1 : 2 * d / 2 = d := by omega
  have e2 : (3 * (2 * d) + 1 - 3 ^ g) / 2 = 3 * d - 2 ^ A * o := by
    rw [he, show (3 * (2 * d) + 1 - (1 + 2 ^ (A + 1) * o) : ℤ) = 2 * (3 * d - 2 ^ A * o) by ring]
    omega
  rw [e1, e2]
  by_cases h : (2:ℤ) ^ A ∣ d
  · obtain ⟨e, rfl⟩ := h
    have hc : L g (2 * (2 ^ A * e)) = av g + 1 :=
      L_dvd hg ⟨e, by rw [hA]; ring⟩
    have e3 : 3 * (2 ^ A * e) - 2 ^ A * o = 2 ^ A * (3 * e - o) := by ring
    rw [hc, e3]
    obtain ⟨w, hw⟩ := ho
    rcases Int.even_or_odd e with h1 | h1
    · obtain ⟨f, hf⟩ := h1
      have a1 : L g (2 ^ A * e) = av g + 1 := L_dvd hg ⟨f, by rw [hA, hf]; ring⟩
      have a2 : L g (2 ^ A * (3 * e - o)) = A :=
        L_eq hg ⟨3 * f - w - 1, by rw [hf, hw]; ring⟩ (by omega)
      rw [a1, a2]; omega
    · have a1 : L g (2 ^ A * e) = A := L_eq hg h1 (by omega)
      obtain ⟨f, hf⟩ := h1
      have a2 : L g (2 ^ A * (3 * e - o)) = av g + 1 :=
        L_dvd hg ⟨3 * f - w + 1, by rw [hA, hf, hw]; ring⟩
      rw [a1, a2]; omega
  · have hd : d ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    obtain ⟨j, o', ho', rfl⟩ := int_decomp d hd
    have hj : j < A := by
      by_contra hn; push Not at hn
      exact h (Dvd.dvd.mul_right (pow_dvd_pow 2 hn) o')
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hj
    have e3 : 3 * (2 ^ j * o') - 2 ^ (j + r + 1) * o = 2 ^ j * (3 * o' - 2 * (2 ^ r * o)) := by
      ring
    have e4 : 2 * (2 ^ j * o') = 2 ^ (j + 1) * o' := by ring
    have ho2 : Odd (3 * o' - 2 * (2 ^ r * o)) := by
      obtain ⟨w, hw⟩ := ho'
      exact ⟨3 * w + 1 - 2 ^ r * o, by rw [hw]; ring⟩
    rw [e3, e4, L_eq hg ho' (by omega), L_eq hg ho2 (by omega), L_eq hg ho' (by omega)]
    omega

lemma sum_val (i : ℕ) : ∑ j ∈ range i, vv (j + 1) ≤ i := by
  have h : ∑ j ∈ range i, vv (j + 1) = vv i.factorial := by
    induction i with
    | zero => rw [sum_range_zero, Nat.factorial_zero, vv_one]
    | succ i ih =>
      rw [sum_range_succ, ih, Nat.factorial_succ,
        vv_mul (Nat.succ_ne_zero i) (Nat.factorial_ne_zero i), add_comm]
  have h2 := Nat.Prime.sub_one_mul_multiplicity_factorial (n := i) Nat.prime_two
  rw [← vv_eq (Nat.factorial_ne_zero i)] at h2
  rw [h]; omega

noncomputable def ee (j : ℕ) : ℕ := 2 + bb (j + 2) + bb j

lemma bb_le (j : ℕ) : bb j ≤ vv j + 3 := by unfold bb; split_ifs <;> omega

lemma sum_ee (i : ℕ) : ∑ j ∈ range i, ee j ≤ 10 * i + 1 := by
  have h1 : ∑ j ∈ range i, vv (j + 2) ≤ i + 1 := by
    have h := sum_val (i + 1)
    rw [sum_range_succ'] at h
    exact (Nat.le_add_right _ _).trans h
  have h2 : ∑ j ∈ range i, vv j ≤ i := by
    have h := sum_val i
    have h3 : ∑ j ∈ range (i + 1), vv j = ∑ j ∈ range i, vv (j + 1) + vv 0 :=
      sum_range_succ' _ _
    have h4 : ∑ j ∈ range (i + 1), vv j = ∑ j ∈ range i, vv j + vv i := sum_range_succ _ _
    rw [vv_zero] at h3
    omega
  calc ∑ j ∈ range i, ee j
      ≤ ∑ j ∈ range i, (8 + vv (j + 2) + vv j) := by
        apply sum_le_sum; intro j _
        have a := bb_le (j + 2); have b := bb_le j; unfold ee; omega
    _ = 8 * i + ∑ j ∈ range i, vv (j + 2) + ∑ j ∈ range i, vv j := by
        rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm]
    _ ≤ _ := by omega

lemma val_le_self (n : ℕ) : vv n ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [vv_zero]
  · obtain ⟨j, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h.ne'
    rw [val_nat _ _ hm]
    have h1 : j < 2 ^ j := Nat.lt_two_pow_self
    exact h1.le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by
      rintro rfl; exact absurd hm (by decide))))

lemma ee_le (j : ℕ) : ee j ≤ 2 * j + 10 := by
  have a := bb_le (j + 2); have b := bb_le j
  have a' := val_le_self (j + 2); have b' := val_le_self j
  unfold ee; omega

lemma geom_ee (i : ℕ) : ∑ j ∈ range i, (0.97:ℝ) ^ j * ee j
    ≤ 2500 - 0.97 ^ i * (67 * i + 2500) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ]
    have h1 : (ee i : ℝ) ≤ 2 * i + 10 := by exact_mod_cast ee_le i
    have h2 : (0:ℝ) < 0.97 ^ i := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2.le
    have h4 : (0:ℝ) ≤ 0.97 ^ i * i := by positivity
    rw [pow_succ]; push_cast
    nlinarith

/-! ### The normalized offset -/

noncomputable def V (g : ℕ) (c : ℤ) : ℝ := Real.sqrt (|(c:ℝ)| / 3 ^ g)

lemma V_nonneg (g : ℕ) (c : ℤ) : 0 ≤ V g c := Real.sqrt_nonneg _

lemma V_step {g g' : ℕ} {c c' : ℤ} {r t : ℝ} (ht : 0 ≤ t) (hr : r ≤ t ^ 2)
    (h : |(c':ℝ)| / 3 ^ g' ≤ r * (|(c:ℝ)| / 3 ^ g) + 1) : V g' c' ≤ t * V g c + 1 := by
  have hv : V g c ^ 2 = |(c:ℝ)| / 3 ^ g := Real.sq_sqrt (by positivity)
  have h0 := V_nonneg g c
  refine Real.sqrt_le_iff.2 ⟨by positivity, h.trans ?_⟩
  rw [← hv]
  have := mul_le_mul_of_nonneg_right hr (sq_nonneg (V g c))
  nlinarith [mul_nonneg ht h0]

lemma V_up {g : ℕ} {c c' : ℤ} (h : 2 * c' = 3 * c + 1) :
    V (g + 1) c' ≤ 0.7072 * V g c + 1 := by
  apply V_step (r := 1 / 2) (by norm_num) (by norm_num)
  have h' : (2:ℝ) * c' = 3 * c + 1 := by exact_mod_cast h
  have hP : (1:ℝ) ≤ 3 ^ g := one_le_pow₀ (by norm_num)
  have h2 : |(c':ℝ)| ≤ 3 / 2 * |(c:ℝ)| + 1 / 2 := by
    rw [abs_le]; constructor <;> cases abs_cases (c:ℝ) <;> linarith
  rw [pow_succ, div_le_iff₀ (by positivity)]
  have h3 : (1 / 2 * (|(c:ℝ)| / 3 ^ g) + 1) * (3 ^ g * 3) = 3 / 2 * |(c:ℝ)| + 3 * 3 ^ g := by
    field_simp
  rw [h3]; linarith

lemma V_swap {c c' : ℤ} (h : 2 * c' = 1 - 3 * c) : V 1 c' ≤ 0.7072 * V 0 c + 1 := by
  apply V_step (r := 1 / 2) (by norm_num) (by norm_num)
  have h' : (2:ℝ) * c' = 1 - 3 * c := by exact_mod_cast h
  have h2 : |(c':ℝ)| ≤ 3 / 2 * |(c:ℝ)| + 1 / 2 := by
    rw [abs_le]; constructor <;> cases abs_cases (c:ℝ) <;> linarith
  rw [pow_one, pow_zero, div_one]; linarith

lemma V_down {k : ℕ} {c c' : ℤ} (h : 2 * c' = c - 3 ^ k) :
    V k c' ≤ 1.2248 * V (k + 1) c + 1 := by
  apply V_step (r := 3 / 2) (by norm_num) (by norm_num)
  have h' : (2:ℝ) * c' = c - 3 ^ k := by exact_mod_cast h
  have hP : (1:ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have h2 : |(c':ℝ)| ≤ 1 / 2 * |(c:ℝ)| + 1 / 2 * 3 ^ k := by
    rw [abs_le]; constructor <;> cases abs_cases (c:ℝ) <;> linarith
  rw [pow_succ, div_le_iff₀ (by positivity)]
  have h3 : (3 / 2 * (|(c:ℝ)| / (3 ^ k * 3)) + 1) * 3 ^ k = 1 / 2 * |(c:ℝ)| + 3 ^ k := by
    field_simp
  rw [h3]; linarith

lemma V_half {g : ℕ} {c c' : ℤ} (h : 2 * c' = c) : V g c' ≤ 0.7072 * V g c + 1 := by
  apply V_step (r := 1 / 2) (by norm_num) (by norm_num)
  have h' : (2:ℝ) * c' = c := by exact_mod_cast h
  have h2 : |(c':ℝ)| = 1 / 2 * |(c:ℝ)| := by
    rw [← h', abs_mul, abs_two]; ring
  rw [h2, mul_div_assoc]; linarith

lemma V_three {g : ℕ} {c c' : ℤ} (h : 2 * c' = 3 * c + 1 - 3 ^ g) :
    V g c' ≤ 1.2248 * V g c + 1 := by
  apply V_step (r := 3 / 2) (by norm_num) (by norm_num)
  have h' : (2:ℝ) * c' = 3 * c + 1 - 3 ^ g := by exact_mod_cast h
  have hP : (1:ℝ) ≤ 3 ^ g := one_le_pow₀ (by norm_num)
  have h2 : |(c':ℝ)| ≤ 3 / 2 * |(c:ℝ)| + 1 / 2 * 3 ^ g := by
    rw [abs_le]; constructor <;> cases abs_cases (c:ℝ) <;> linarith
  rw [div_le_iff₀ (by positivity)]
  have h3 : (3 / 2 * (|(c:ℝ)| / 3 ^ g) + 1) * 3 ^ g = 3 / 2 * |(c:ℝ)| + 3 ^ g := by
    field_simp
  rw [h3]; linarith

/-! Shape of the four kinds of step. -/

lemma pow3_odd (g : ℕ) : (3:ℤ) ^ g % 2 = 1 := Int.odd_iff.1 (Odd.pow (by decide))

lemma nx0_even {g : ℕ} {c : ℤ} (hc : c % 2 = 0) :
    nx0 (g, c) = (g, c / 2) := by simp [nx0, hc]
lemma nx1_even {g : ℕ} {c : ℤ} (hc : c % 2 = 0) :
    nx1 (g, c) = (g, (3 * c + 1 - 3 ^ g) / 2) := by simp [nx1, hc]
lemma nx0_odd {g : ℕ} {c : ℤ} (hc : c % 2 ≠ 0) :
    nx0 (g, c) = (g + 1, (3 * c + 1) / 2) := by
  unfold nx0; exact if_neg hc
lemma nx1_odd_zero {c : ℤ} (hc : c % 2 ≠ 0) :
    nx1 (0, c) = (1, (1 - 3 * c) / 2) := by
  unfold nx1; rw [if_neg hc]; rfl
lemma nx1_odd_succ {k : ℕ} {c : ℤ} (hc : c % 2 ≠ 0) :
    nx1 (k + 1, c) = (k, (c - 3 ^ k) / 2) := by
  unfold nx1; rw [if_neg hc, if_neg (Nat.succ_ne_zero k)]; rfl

/-! ### The supersolution -/

noncomputable def Hs (η : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, (η ^ 2 + η * 0.97 ^ j) * ee j
noncomputable def H (η : ℝ) (g : ℕ) : ℝ := ∑ i ∈ range g, (2512 * η - Hs η i)

noncomputable def W (η : ℝ) (s : ℕ × ℤ) : ℝ :=
  η * 0.97 ^ s.1 * (V s.1 s.2 + L s.1 s.2) + η ^ 2 * L s.1 s.2 + H η s.1

section
variable {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1)

include h0 in
lemma Hs_nonneg (i : ℕ) : 0 ≤ Hs η i := sum_nonneg fun j _ => by positivity

include h0 h1 in
lemma Hs_le {i : ℕ} (hi : η * i ≤ 1) : Hs η i ≤ 2511 * η := by
  have e : Hs η i = η ^ 2 * ((∑ j ∈ range i, ee j : ℕ) : ℝ)
      + η * ∑ j ∈ range i, (0.97:ℝ) ^ j * ee j := by
    unfold Hs; push_cast; rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  have a : ((∑ j ∈ range i, ee j : ℕ) : ℝ) ≤ 10 * i + 1 := by exact_mod_cast sum_ee i
  have b := geom_ee i
  have b' : (0:ℝ) ≤ 0.97 ^ i * (67 * i + 2500) := by positivity
  have c1 := mul_le_mul_of_nonneg_left a (sq_nonneg η)
  have c2 := mul_le_mul_of_nonneg_left (b.trans (sub_le_self _ b')) h0.le
  have c3 := mul_le_mul_of_nonneg_left hi h0.le
  rw [e]; nlinarith

include h0 in
lemma H_le (g : ℕ) : H η g ≤ 2512 * η * g := by
  unfold H
  calc _ ≤ ∑ _i ∈ range g, 2512 * η := sum_le_sum fun i _ => by linarith [Hs_nonneg h0 i]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

include h0 h1 in
lemma le_H {g : ℕ} (hg : η * g ≤ 1 + η) : η * g ≤ H η g := by
  unfold H
  calc η * g = ∑ _i ∈ range g, η := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := sum_le_sum fun i hi => by
      have : (i:ℝ) + 1 ≤ g := by exact_mod_cast mem_range.1 hi
      have := Hs_le h0 h1 (i := i) (by nlinarith)
      linarith

lemma H_rel (k : ℕ) : H η (k + 2) + H η k
    = 2 * H η (k + 1) - (η ^ 2 + η * 0.97 ^ k) * (2 + bb (k + 2) + bb k) := by
  have e : ((ee k : ℕ) : ℝ) = 2 + bb (k + 2) + bb k := by unfold ee; push_cast; ring
  unfold H
  rw [sum_range_succ _ (k + 1), sum_range_succ _ k]
  have : Hs η (k + 1) = Hs η k + (η ^ 2 + η * 0.97 ^ k) * ee k := by
    unfold Hs; rw [sum_range_succ]
  rw [this, e]; ring

include h0 h1 in
lemma W_nonneg {s : ℕ × ℤ} (hg : η * s.1 ≤ 1 + η) : η * s.1 ≤ W η s := by
  have := le_H h0 h1 hg
  have a := V_nonneg s.1 s.2
  have : 0 ≤ η * 0.97 ^ s.1 * (V s.1 s.2 + L s.1 s.2) + η ^ 2 * L s.1 s.2 := by positivity
  unfold W; linarith

include h0 h1 in
lemma W_step (s : ℕ × ℤ) (hs : ¬ (s.1 = 0 ∧ |s.2| ≤ 100000000)) :
    η ^ 2 + (W η (nx0 s) + W η (nx1 s)) / 2 ≤ W η s := by
  obtain ⟨g, c⟩ := s
  have hη2 : η ^ 2 ≤ η := by nlinarith
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have hc : (100000000:ℤ) ≤ |c| := by
      by_contra h; exact hs ⟨rfl, by simpa using (not_le.1 h).le⟩
    have hV : (10000:ℝ) ≤ V 0 c := by
      unfold V
      apply Real.le_sqrt_of_sq_le
      have : (100000000:ℝ) ≤ |(c:ℝ)| := by exact_mod_cast hc
      rw [pow_zero, div_one]; norm_num; exact this
    have hW : W η (0, c) = η * V 0 c := by
      unfold W; simp [L_zero, H]
    rw [hW]
    have key := mul_le_mul_of_nonneg_left hV h0.le
    by_cases h : c % 2 = 0
    · rw [nx0_even h, nx1_even h]
      have a := V_half (g := 0) (c := c) (c' := c / 2) (by omega)
      have b := V_three (g := 0) (c := c) (c' := (3 * c + 1 - 3 ^ 0) / 2) (by
        rw [pow_zero]; omega)
      have a' := mul_le_mul_of_nonneg_left a h0.le
      have b' := mul_le_mul_of_nonneg_left b h0.le
      have e1 : ∀ d, W η (0, d) = η * V 0 d := fun d => by unfold W; simp [L_zero, H]
      rw [e1, e1]; nlinarith
    · rw [nx0_odd h, nx1_odd_zero h]
      have a := V_up (g := 0) (c := c) (c' := (3 * c + 1) / 2) (by omega)
      have b := V_swap (c := c) (c' := (1 - 3 * c) / 2) (by omega)
      have hW1 : ∀ d, V 1 d ≤ 0.7072 * V 0 c + 1 →
          W η (0 + 1, d) ≤ η * (0.7 * V 0 c + 4) + 3 * η ^ 2 + 2512 * η := by
        intro d hd
        have hL : (L 1 d : ℝ) ≤ 3 := by
          have := L_le 1 d
          have h3 : bb 1 = 3 := by unfold bb; rw [if_neg one_ne_zero, vv_one]
          rw [h3] at this; exact_mod_cast this
        have hH := H_le h0 1
        have m1 : 0.97 * (V 1 d + L 1 d) ≤ 0.7 * V 0 c + 4 := by linarith
        have m2 := mul_le_mul_of_nonneg_left m1 h0.le
        have m3 := mul_le_mul_of_nonneg_left hL (sq_nonneg η)
        unfold W
        simp only [zero_add, pow_one]
        push_cast at hH
        nlinarith
      have a2 := hW1 _ a
      have b2 := hW1 _ b
      simp only [zero_add] at a2 b2 ⊢
      nlinarith
  · obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    have hV := V_nonneg (k + 1) c
    by_cases h : c % 2 = 0
    · rw [nx0_even h, nx1_even h]
      have a := V_half (g := k + 1) (c := c) (c' := c / 2) (by omega)
      have b := V_three (g := k + 1) (c := c) (c' := (3 * c + 1 - 3 ^ (k + 1)) / 2) (by
        have := pow3_odd (k + 1); omega)
      have l : (L (k + 1) (c / 2) : ℝ) + L (k + 1) ((3 * c + 1 - 3 ^ (k + 1)) / 2) + 2
          ≤ 2 * L (k + 1) c := by exact_mod_cast L_lazy (Nat.succ_ne_zero k) h
      have t0 : (0:ℝ) ≤ η * 0.97 ^ (k + 1) := by positivity
      unfold W
      simp only
      set V0 := V (k + 1) (c / 2)
      set V1 := V (k + 1) ((3 * c + 1 - 3 ^ (k + 1)) / 2)
      set l0 : ℝ := (L (k + 1) (c / 2) : ℝ)
      set l1 : ℝ := (L (k + 1) ((3 * c + 1 - 3 ^ (k + 1)) / 2) : ℝ)
      have m1 : V0 + V1 + l0 + l1 ≤ 2 * V (k + 1) c + 2 * L (k + 1) c := by linarith
      have m2 := mul_le_mul_of_nonneg_left m1 t0
      have m3 := mul_le_mul_of_nonneg_left l (sq_nonneg η)
      linarith
    · rw [nx0_odd h, nx1_odd_succ h]
      have a := V_up (g := k + 1) (c := c) (c' := (3 * c + 1) / 2) (by omega)
      have b := V_down (k := k) (c := c) (c' := (c - 3 ^ k) / 2) (by
        have := pow3_odd k; omega)
      have la : (L (k + 1 + 1) ((3 * c + 1) / 2) : ℝ) ≤ bb (k + 2) := by exact_mod_cast L_le _ _
      have lb : (L k ((c - 3 ^ k) / 2) : ℝ) ≤ bb k := by exact_mod_cast L_le _ _
      have hL : L (k + 1) c = 0 := L_odd h
      have hr := H_rel (η := η) k
      have t0 : (0:ℝ) ≤ η * 0.97 ^ k := by positivity
      unfold W
      simp only
      rw [hL]
      rw [show (k + 1 + 1) = k + 2 from rfl] at *
      set V0 := V (k + 2) ((3 * c + 1) / 2)
      set V1 := V k ((c - 3 ^ k) / 2)
      set l0 : ℝ := (L (k + 2) ((3 * c + 1) / 2) : ℝ)
      set l1 : ℝ := (L k ((c - 3 ^ k) / 2) : ℝ)
      have hb : (0:ℝ) ≤ bb (k + 2) := by positivity
      have m1 : 0.97 ^ 2 * (V0 + l0) + (V1 + l1)
          ≤ 2 * (0.97 * V (k + 1) c) + (2 + bb (k + 2) + bb k) := by linarith
      have m2 := mul_le_mul_of_nonneg_left m1 t0
      have m3 := mul_le_mul_of_nonneg_left (add_le_add la lb) (sq_nonneg η)
      have e1 : η * (0.97:ℝ) ^ (k + 2) * (V0 + l0) = η * 0.97 ^ k * (0.97 ^ 2 * (V0 + l0)) := by
        ring
      have e2 : η * (0.97:ℝ) ^ (k + 1) * (V (k + 1) c + ((0:ℕ):ℝ))
          = η * 0.97 ^ k * (0.97 * V (k + 1) c) := by push_cast; ring
      rw [e1, e2]
      push_cast
      nlinarith
end

/-! ### Return to the core, and escape from the core by merging -/

lemma nx0_fst (s : ℕ × ℤ) : (nx0 s).1 ≤ s.1 + 1 := by
  unfold nx0; split_ifs <;> simp
lemma nx1_fst (s : ℕ × ℤ) : (nx1 s).1 ≤ s.1 + 1 := by
  unfold nx1; split_ifs <;> simp <;> omega

lemma ret_W {η q : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hq0 : 0 ≤ q) {n : ℕ}
    (hq : ∀ c : ℤ, |c| ≤ 100000000 → Q (η ^ 2) n (0, c) ≤ q) :
    ∀ m ≤ n, ∀ s : ℕ × ℤ, η * s.1 ≤ 1 + η → Q (η ^ 2) m s ≤ q + W η s := by
  have e0 : 0 ≤ η ^ 2 := sq_nonneg η
  have e1 : η ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  intro m
  induction m with
  | zero =>
    intro _ s hs
    have a := W_nonneg h0 h1 hs
    have b : 0 ≤ η * (s.1:ℝ) := by positivity
    simp only [Q]; linarith
  | succ m ih =>
    intro hm s hs
    have a := W_nonneg h0 h1 hs
    have b : 0 ≤ η * (s.1:ℝ) := by positivity
    by_cases hc : s.1 = 0 ∧ |s.2| ≤ 100000000
    · obtain ⟨g, c⟩ := s
      obtain ⟨hg, hc⟩ := hc
      simp only at hg hc
      subst hg
      have := (Q_mono e0 e1 hm (0, c)).trans (hq c hc)
      linarith
    · by_cases hg : 1 ≤ η * (s.1:ℝ)
      · have := Q_le_one e0 e1 (m + 1) s
        linarith
      · have f : ∀ k : ℕ, k ≤ s.1 + 1 → η * (k:ℝ) ≤ 1 + η := by
          intro k hk
          have : (k:ℝ) ≤ s.1 + 1 := by exact_mod_cast hk
          have := mul_le_mul_of_nonneg_left this h0.le
          linarith
        have i0 := ih (by omega) (nx0 s) (f _ (nx0_fst s))
        have i1 := ih (by omega) (nx1 s) (f _ (nx1_fst s))
        have := Q_succ_le e0 e1 m s
        have := W_step h0 h1 s hc
        linarith

/-- Cost of returning to the core `g = 0`, `|c| ≤ 10^8`. -/
lemma ret {η q : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (hq0 : 0 ≤ q) {n : ℕ}
    (hq : ∀ c : ℤ, |c| ≤ 100000000 → Q (η ^ 2) n (0, c) ≤ q) (s : ℕ × ℤ) :
    Q (η ^ 2) n s ≤ q + 2520 * η * (s.1 + V s.1 s.2 + 1) := by
  have hV := V_nonneg s.1 s.2
  have hg0 : (0:ℝ) ≤ s.1 := by positivity
  by_cases hs : η * (s.1:ℝ) ≤ 1 + η
  · refine (ret_W h0 h1 hq0 hq n le_rfl s hs).trans ?_
    have hL : (L s.1 s.2 : ℝ) ≤ s.1 + 3 := by
      have a := L_le s.1 s.2; have b := bb_le s.1; have c := val_le_self s.1
      exact_mod_cast (by omega : L s.1 s.2 ≤ s.1 + 3)
    have hH := H_le h0 s.1
    have hp : (0.97:ℝ) ^ s.1 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hL0 : (0:ℝ) ≤ L s.1 s.2 := by positivity
    have m1 : η * 0.97 ^ s.1 * (V s.1 s.2 + L s.1 s.2) ≤ η * (V s.1 s.2 + L s.1 s.2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith
    have m2 : η ^ 2 * L s.1 s.2 ≤ η * L s.1 s.2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) hL0
    have m3 := mul_le_mul_of_nonneg_left hL h0.le
    have m4 := mul_nonneg h0.le hV
    have m5 := mul_nonneg h0.le hg0
    unfold W; nlinarith
  · push Not at hs
    have := Q_le_one (sq_nonneg η) (pow_le_one₀ h0.le h1) n s
    have m4 := mul_nonneg h0.le hV
    nlinarith

def Good (s : ℕ × ℤ) : Prop := ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ B ∧
  ∀ (η q : ℝ) (n : ℕ), 0 < η → η ≤ 1 → 0 ≤ q →
    (∀ c : ℤ, |c| ≤ 100000000 → Q (η ^ 2) n (0, c) ≤ q) → Q (η ^ 2) n s ≤ (1 - δ) * q + B * η

lemma good_merged : Good (0, 0) := by
  refine ⟨1, 0, one_pos, le_rfl, le_rfl, fun η q n h0 h1 _ _ => ?_⟩
  cases n with
  | zero => simp [Q]
  | succ n => rw [Q_succ, if_pos rfl]; simp

lemma good_aux {s t t' : ℕ × ℤ} (ht : Good t)
    (hst : ∀ (ε : ℝ) (n : ℕ), 0 ≤ ε → ε ≤ 1 → Q ε n s ≤ ε + (Q ε n t + Q ε n t') / 2) :
    Good s := by
  obtain ⟨δ, B, hδ, hδ1, hB, H⟩ := ht
  have hV := V_nonneg t'.1 t'.2
  refine ⟨δ / 2, 1 + B + 2520 * (t'.1 + V t'.1 t'.2 + 1), by linarith, by linarith,
    by positivity, fun η q n h0 h1 hq0 hq => ?_⟩
  have a := H η q n h0 h1 hq0 hq
  have b := ret h0 h1 hq0 hq t'
  have c := hst (η ^ 2) n (sq_nonneg η) (pow_le_one₀ h0.le h1)
  have d : η ^ 2 ≤ η := by nlinarith
  have e : 0 ≤ B * η := by positivity
  have f : 0 ≤ 2520 * η * (t'.1 + V t'.1 t'.2 + 1) := by positivity
  nlinarith

lemma good0 {s t : ℕ × ℤ} (h : nx0 s = t) (ht : Good t) : Good s :=
  good_aux (t' := nx1 s) ht fun ε n h0 h1 => h ▸ Q_step h0 h1 n s

lemma good1 {s t : ℕ × ℤ} (h : nx1 s = t) (ht : Good t) : Good s :=
  good_aux (t' := nx0 s) ht fun ε n h0 h1 => by
    have := Q_step h0 h1 n s
    rw [h] at this; linarith

lemma good_neg_one : Good (0, -1) :=
  good1 (t := (1, 2)) (by decide) <| good0 (t := (1, 1)) (by decide) <|
    good1 (t := (0, 0)) (by decide) good_merged

lemma good_one : Good (0, 1) :=
  good1 (t := (1, -1)) (by decide) <| good1 (t := (0, -1)) (by decide) good_neg_one

/-- From every offset there is a finite word that merges the pair. -/
lemma good_all : ∀ (k : ℕ) (c : ℤ), c.natAbs = k → Good (0, c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro c hc
    by_cases hz : c = 0
    · rw [hz]; exact good_merged
    by_cases h1 : c = 1
    · rw [h1]; exact good_one
    by_cases h2 : c = -1
    · rw [h2]; exact good_neg_one
    by_cases he : c % 2 = 0
    · exact good0 (nx0_even he) (ih _ (by omega) (c / 2) rfl)
    by_cases h3 : c % 4 = 3
    · have ho : ((3 * c + 1) / 2) % 2 ≠ 0 := by omega
      refine good0 (nx0_odd he) (good1 (nx1_odd_succ ho) ?_)
      rw [pow_zero]
      exact ih _ (by omega) _ rfl
    · have ho : ((1 - 3 * c) / 2) % 2 ≠ 0 := by omega
      refine good1 (nx1_odd_zero he) (good1 (nx1_odd_succ (k := 0) ho) ?_)
      rw [pow_zero]
      exact ih _ (by omega) _ rfl

lemma good_unif (S : Finset ℤ) : ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ B ∧ ∀ c ∈ S,
    ∀ (η q : ℝ) (n : ℕ), 0 < η → η ≤ 1 → 0 ≤ q →
    (∀ c : ℤ, |c| ≤ 100000000 → Q (η ^ 2) n (0, c) ≤ q) →
      Q (η ^ 2) n (0, c) ≤ (1 - δ) * q + B * η := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, 0, one_pos, le_rfl, le_rfl, fun c hc => absurd hc (Finset.notMem_empty c)⟩
  | insert a S _ ih =>
    obtain ⟨δ, B, hδ, hδ1, hB, H⟩ := ih
    obtain ⟨δ', B', hδ', hδ1', hB', H'⟩ := good_all _ a rfl
    refine ⟨min δ δ', B + B', lt_min hδ hδ', (min_le_left _ _).trans hδ1, by linarith, ?_⟩
    intro c hc η q n h0 h1 hq0 hq
    have b1 := mul_nonneg hB h0.le
    have b2 := mul_nonneg hB' h0.le
    have c1 := mul_le_mul_of_nonneg_right (min_le_left δ δ') hq0
    have c2 := mul_le_mul_of_nonneg_right (min_le_right δ δ') hq0
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have := H' η q n h0 h1 hq0 hq
      nlinarith
    · have := H c hc η q n h0 h1 hq0 hq
      nlinarith

theorem core : ∃ C : ℝ, 0 < C ∧ ∀ (η : ℝ) (n : ℕ) (s : ℕ × ℤ), 0 < η → η ≤ 1 →
    Q (η ^ 2) n s ≤ C * η * (s.1 + V s.1 s.2 + 1) := by
  obtain ⟨δ, B, hδ, hδ1, hB, H⟩ := good_unif (Finset.Icc (-100000000) 100000000)
  refine ⟨B / δ + 2520, by positivity, fun η n s h0 h1 => ?_⟩
  obtain ⟨c₀, hc₀, hmax⟩ := Finset.exists_max_image (Finset.Icc (-100000000 : ℤ) 100000000)
    (fun c => Q (η ^ 2) n (0, c)) ⟨0, Finset.mem_Icc.2 ⟨by norm_num, by norm_num⟩⟩
  set q := Q (η ^ 2) n (0, c₀) with hqd
  have hq0 : 0 ≤ q := Q_nonneg (sq_nonneg η) (pow_le_one₀ h0.le h1) _ _
  have hq : ∀ c : ℤ, |c| ≤ 100000000 → Q (η ^ 2) n (0, c) ≤ q := fun c hc =>
    hmax c (Finset.mem_Icc.2 (abs_le.1 hc))
  have a := H c₀ hc₀ η q n h0 h1 hq0 hq
  have b : q ≤ B / δ * η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
  have c := ret h0 h1 hq0 hq s
  have hV := V_nonneg s.1 s.2
  have d : B / δ * η ≤ B / δ * η * (s.1 + V s.1 s.2 + 1) := by
    apply le_mul_of_one_le_right (by positivity)
    have : (0:ℝ) ≤ s.1 := by positivity
    linarith
  linarith

/-! ### Unmerged mass -/

lemma p_core : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (s : ℕ × ℤ), 1 ≤ n →
    p n s ≤ C / Real.sqrt n * (s.1 + V s.1 s.2 + 1) := by
  obtain ⟨C, hC, H⟩ := core
  refine ⟨2 * C, by positivity, fun n s hn => ?_⟩
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hn1
  have hs0 : 0 < Real.sqrt n := by linarith
  have hsq : (1 / Real.sqrt n) ^ 2 = 1 / n := by
    rw [div_pow, Real.sq_sqrt (by linarith), one_pow]
  have h1n : (1:ℝ) / n ≤ 1 := by rw [div_le_one (by linarith)]; exact hn1
  have a := H (1 / Real.sqrt n) n s (by positivity) (by rw [div_le_one hs0]; exact hs1)
  rw [hsq] at a
  have b := p_le_Q (ε := 1 / n) (by positivity) h1n n s
  have c : (1 - 1 / (n:ℝ)) ^ n ≤ 1 / 2 := by
    have h2 : 1 - 1 / (n:ℝ) ≤ Real.exp (-(1 / n)) := by
      have := Real.add_one_le_exp (-(1 / (n:ℝ))); linarith
    calc (1 - 1 / (n:ℝ)) ^ n ≤ Real.exp (-(1 / n)) ^ n :=
          pow_le_pow_left₀ (by linarith) h2 n
      _ = Real.exp (-1) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, one_div]
          apply inv_anti₀ (by norm_num)
          have := Real.add_one_le_exp (1:ℝ); linarith
  have d := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - (1 - 1 / (n:ℝ)) ^ n)
    (p_nonneg n s)
  have e : 2 * C / Real.sqrt n * (s.1 + V s.1 s.2 + 1)
      = 2 * (C * (1 / Real.sqrt n) * (s.1 + V s.1 s.2 + 1)) := by ring
  rw [e]; linarith

lemma V_avg (s : ℕ × ℤ) :
    V (nx0 s).1 (nx0 s).2 + V (nx1 s).1 (nx1 s).2 ≤ 2 * (0.97 * V s.1 s.2 + 1) := by
  obtain ⟨g, c⟩ := s
  have hV := V_nonneg g c
  by_cases h : c % 2 = 0
  · rw [nx0_even h, nx1_even h]
    have a := V_half (g := g) (c := c) (c' := c / 2) (by omega)
    have b := V_three (g := g) (c := c) (c' := (3 * c + 1 - 3 ^ g) / 2) (by
      have := pow3_odd g; omega)
    simp only; linarith
  · rw [nx0_odd h]
    have a := V_up (g := g) (c := c) (c' := (3 * c + 1) / 2) (by omega)
    cases g with
    | zero =>
      rw [nx1_odd_zero h]
      have b := V_swap (c := c) (c' := (1 - 3 * c) / 2) (by omega)
      simp only; linarith
    | succ k =>
      rw [nx1_odd_succ h]
      have b := V_down (k := k) (c := c) (c' := (c - 3 ^ k) / 2) (by
        have := pow3_odd k; omega)
      simp only; linarith

lemma g_avg (s : ℕ × ℤ) :
    ((nx0 s).1 : ℝ) ^ 2 + ((nx1 s).1 : ℝ) ^ 2 ≤ 2 * ((s.1:ℝ) ^ 2 + 1) := by
  obtain ⟨g, c⟩ := s
  by_cases h : c % 2 = 0
  · rw [nx0_even h, nx1_even h]; simp only; linarith
  · rw [nx0_odd h]
    cases g with
    | zero => rw [nx1_odd_zero h]; norm_num
    | succ k => rw [nx1_odd_succ h]; simp only; push_cast; nlinarith

/-- `m` preliminary steps forget the offset. -/
lemma p_pre {D μ : ℝ} (hD : 0 ≤ D) (hμ : 0 < μ) {n : ℕ}
    (hp : ∀ s : ℕ × ℤ, p n s ≤ D * (s.1 + V s.1 s.2 + 1)) :
    ∀ (m : ℕ) (s : ℕ × ℤ), p (n + m) s ≤
      D * (((s.1:ℝ) ^ 2 + m) / (2 * μ) + μ / 2 + 0.97 ^ m * V s.1 s.2 + (35 - 34 * 0.97 ^ m)) := by
  intro m
  induction m with
  | zero =>
    intro s
    refine (hp s).trans (mul_le_mul_of_nonneg_left ?_ hD)
    have : (s.1:ℝ) ≤ (s.1:ℝ) ^ 2 / (2 * μ) + μ / 2 := by
      rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((s.1:ℝ) - μ)]
    norm_num
    linarith
  | succ m ih =>
    intro s
    rw [← add_assoc, p_succ]
    have a := ih (nx0 s)
    have b := ih (nx1 s)
    have hv := V_avg s
    have hg := g_avg s
    have hr : (0:ℝ) < 0.97 ^ m := by positivity
    have hv' := mul_le_mul_of_nonneg_left hv hr.le
    have hg' := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1 / (2 * μ))
    have key : (((nx0 s).1:ℝ) ^ 2 + m) / (2 * μ) + μ / 2 + 0.97 ^ m * V (nx0 s).1 (nx0 s).2
          + (35 - 34 * 0.97 ^ m)
        + ((((nx1 s).1:ℝ) ^ 2 + m) / (2 * μ) + μ / 2 + 0.97 ^ m * V (nx1 s).1 (nx1 s).2
          + (35 - 34 * 0.97 ^ m))
        ≤ 2 * (((s.1:ℝ) ^ 2 + (m + 1 : ℕ)) / (2 * μ) + μ / 2 + 0.97 ^ (m + 1) * V s.1 s.2
          + (35 - 34 * 0.97 ^ (m + 1))) := by
      obtain ⟨z, hz⟩ : ∃ z, z = 1 / (2 * μ) := ⟨_, rfl⟩
      have e : ∀ a : ℝ, a / (2 * μ) = a * z := by intro a; rw [hz]; ring
      rw [← hz] at hg'
      rw [pow_succ (0.97:ℝ) m]; push_cast
      simp only [e]
      nlinarith
    have := mul_le_mul_of_nonneg_left key hD
    linarith

theorem p_bound : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (c : ℤ), 1 ≤ N →
    p N (0, c) ≤ C * Real.sqrt ((1 + Real.log (2 + |(c:ℝ)|)) / N) := by
  obtain ⟨C, hC, H⟩ := p_core
  refine ⟨100 * C + 7, by positivity, fun N c hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have habs : 0 ≤ |(c:ℝ)| := abs_nonneg _
  set lg := Real.log (2 + |(c:ℝ)|) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by linarith)
  set l := 1 + lg with hl
  have hl1 : 1 ≤ l := by linarith
  set sl := Real.sqrt l
  have hsl1 : 1 ≤ sl := Real.one_le_sqrt.2 hl1
  have hsl2 : sl ^ 2 = l := Real.sq_sqrt (by linarith)
  set sN := Real.sqrt N
  have hsN0 : 0 < sN := Real.sqrt_pos.2 (by linarith)
  have hsN2 : sN ^ 2 = N := Real.sq_sqrt (by linarith)
  rw [Real.sqrt_div (by linarith : 0 ≤ l)]
  by_cases hsmall : (N:ℝ) < 42 * l
  · have h1 : sN ≤ 7 * sl := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have h2 : 1 ≤ 7 * (sl / sN) := by
      rw [← mul_div_assoc, le_div_iff₀ hsN0]; linarith
    have h3 : 0 ≤ 100 * C * (sl / sN) := by positivity
    linarith [p_le_one N (0, c)]
  · push Not at hsmall
    set m := ⌈20 * lg⌉₊ with hm
    have hm1 : 20 * lg ≤ m := Nat.le_ceil _
    have hm2 : (m:ℝ) ≤ 21 * l := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 20 * lg)).le
      linarith
    have hmN : m ≤ N := by
      have : (m:ℝ) ≤ N := by linarith
      exact_mod_cast this
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hmN
    have hnr : (N:ℝ) = n + m := by exact_mod_cast hn
    have hnh : (N:ℝ) / 2 ≤ n := by linarith
    have hn1 : 1 ≤ n := by
      have : (0:ℝ) < n := by linarith
      exact_mod_cast this
    have hsn : sN ≤ 2 * Real.sqrt n := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hsn0 : 0 < Real.sqrt n := by linarith
    have hD : C / Real.sqrt n ≤ 2 * C / sN := by
      rw [div_le_div_iff₀ hsn0 hsN0]; nlinarith
    have a := p_pre (D := C / Real.sqrt n) (μ := 5 * sl) (by positivity) (by positivity)
      (fun s => H n s hn1) m (0, c)
    rw [← hn] at a
    have hexp : (0.97:ℝ) ^ m * V 0 c ≤ 1 := by
      have e1 : (0.97:ℝ) ^ m ≤ Real.exp (-(0.03 * m)) := by
        have : (0.97:ℝ) ≤ Real.exp (-0.03) := by
          have := Real.add_one_le_exp (-0.03:ℝ); linarith
        calc (0.97:ℝ) ^ m ≤ Real.exp (-0.03) ^ m := pow_le_pow_left₀ (by norm_num) this m
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
      have e2 : V 0 c ≤ Real.exp (lg / 2) := by
        unfold V
        apply Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
        rw [← Real.exp_nat_mul, pow_zero, div_one,
          show ((2:ℕ):ℝ) * (lg / 2) = lg by push_cast; ring, hlg, Real.exp_log (by linarith)]
        linarith
      calc (0.97:ℝ) ^ m * V 0 c ≤ Real.exp (-(0.03 * m)) * Real.exp (lg / 2) :=
            mul_le_mul e1 e2 (V_nonneg _ _) (Real.exp_pos _).le
        _ = Real.exp (-(0.03 * m) + lg / 2) := (Real.exp_add _ _).symm
        _ ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    have hq : (((0:ℕ):ℝ) ^ 2 + m) / (2 * (5 * sl)) ≤ 2.1 * sl := by
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith
    have hr : (0:ℝ) ≤ 0.97 ^ m := by positivity
    have br : (((0:ℕ):ℝ) ^ 2 + m) / (2 * (5 * sl)) + 5 * sl / 2 + 0.97 ^ m * V 0 c
        + (35 - 34 * 0.97 ^ m) ≤ 41 * sl := by linarith
    calc p N (0, c) ≤ C / Real.sqrt n * (41 * sl) :=
          a.trans (mul_le_mul_of_nonneg_left br (by positivity))
      _ ≤ 2 * C / sN * (41 * sl) := mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 82 * C * (sl / sN) := by ring
      _ ≤ (100 * C + 7) * (sl / sN) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith

/-! ### From the chain to integers -/

/-- The shortcut map on the integers. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

lemma T_even (y : ℤ) : T (2 * y) = y := by
  unfold T; rw [if_pos (by omega)]; omega
lemma T_odd (y : ℤ) : T (2 * y + 1) = 3 * y + 2 := by
  unfold T; rw [if_neg (by omega)]; omega

def mv (s : ℕ × ℤ) (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else if s.1 = 0 ∧ s.2 % 2 ≠ 0 then (x + s.2) / 2 else (3 * x + 1) / 2

/-- Indicator that the pair started at `x` in state `s` is unmerged after `n` steps. -/
noncomputable def ind : ℕ → ℕ × ℤ → ℤ → ℝ
  | 0, s, _ => if s = (0, 0) then 0 else 1
  | n + 1, s, x => ind n (if x % 2 = 0 then nx0 s else nx1 s) (mv s x)

lemma ind_succ (n : ℕ) (s : ℕ × ℤ) (x : ℤ) :
    ind (n + 1) s x = ind n (if x % 2 = 0 then nx0 s else nx1 s) (mv s x) := rfl

lemma ind_vals (n : ℕ) : ∀ s x, ind n s x = 0 ∨ ind n s x = 1 := by
  induction n with
  | zero => intro s x; simp only [ind]; split_ifs <;> simp
  | succ n ih => intro s x; exact ih _ _

lemma ind_periodic (n : ℕ) : ∀ s x k, ind n s (x + 2 ^ n * k) = ind n s x := by
  induction n with
  | zero => intro s x k; rfl
  | succ n ih =>
    intro s x k
    rw [ind_succ, ind_succ]
    have e : x + 2 ^ (n + 1) * k = x + 2 * (2 ^ n * k) := by ring
    have hp : (x + 2 ^ (n + 1) * k) % 2 = x % 2 := by rw [e]; omega
    rw [hp]
    have hm : mv s (x + 2 ^ (n + 1) * k) = mv s x + 2 ^ n * k ∨
        mv s (x + 2 ^ (n + 1) * k) = mv s x + 2 ^ n * (3 * k) := by
      have e3 : (2:ℤ) ^ n * (3 * k) = 3 * (2 ^ n * k) := by ring
      unfold mv
      rw [hp, e, e3]
      generalize (2:ℤ) ^ n * k = z
      split_ifs
      · left; omega
      · left; omega
      · right; omega
    rcases hm with h | h <;> rw [h, ih]

lemma sum_affine (M : ℕ) [NeZero M] (f : ℤ → ℝ) (hf : ∀ x k, f (x + M * k) = f x)
    (a b : ℤ) (ha : IsUnit (a : ZMod M)) :
    ∑ x ∈ range M, f (a * x + b) = ∑ x ∈ range M, f x := by
  have hc : ∀ x y : ℤ, (x : ZMod M) = y → f x = f y := by
    intro x y h
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub x y M).1 h
    have : y = x + M * k := by linarith
    rw [this, hf]
  have key : ∀ F : ZMod M → ℝ, ∑ x ∈ range M, F (x : ZMod M) = ∑ z, F z := by
    intro F
    refine sum_nbij' (fun x : ℕ => (x : ZMod M)) (fun z => z.val) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_univ _
    · intro z _; exact mem_range.2 (ZMod.val_lt z)
    · intro x hx; exact ZMod.val_cast_of_lt (mem_range.1 hx)
    · intro z _; exact ZMod.natCast_zmod_val z
    · intro x _; rfl
  obtain ⟨u, hu⟩ := ha
  let F : ZMod M → ℝ := fun z => f (z.val : ℤ)
  have hF : ∀ x : ℤ, F (x : ZMod M) = f x := by
    intro x; apply hc; push_cast; exact ZMod.natCast_zmod_val _
  calc ∑ x ∈ range M, f (a * x + b)
      = ∑ x ∈ range M, (fun z : ZMod M => F (u * z + b)) (x : ZMod M) := by
        apply sum_congr rfl; intro x _
        rw [← hF]; push_cast; rw [hu]
    _ = ∑ z : ZMod M, F (u * z + b) := key (fun z : ZMod M => F (u * z + b))
    _ = ∑ z : ZMod M, F z :=
        Equiv.sum_comp ((Units.mulLeft u).trans (Equiv.addRight (b : ZMod M))) F
    _ = ∑ x ∈ range M, F (x : ZMod M) := (key F).symm
    _ = _ := by
        apply sum_congr rfl; intro x _
        have := hF (x : ℤ); push_cast at this; exact this

lemma sum_two (M : ℕ) (F : ℕ → ℝ) :
    ∑ x ∈ range (2 * M), F x = ∑ x ∈ range M, F (2 * x) + ∑ x ∈ range M, F (2 * x + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]; ring

lemma sum_ind (n : ℕ) : ∀ s, ∑ x ∈ range (2 ^ n), ind n s (x : ℤ) = 2 ^ n * p n s := by
  induction n with
  | zero => intro s; simp [ind, p]
  | succ n ih =>
    intro s
    rw [pow_succ' 2 n, sum_two, p_succ]
    have h0 : ∀ x : ℕ, ind (n + 1) s ((2 * x : ℕ) : ℤ) = ind n (nx0 s) (x : ℤ) := by
      intro x
      have e : ((2 * x : ℕ) : ℤ) = 2 * (x:ℤ) := by push_cast; ring
      have hx : (2 * (x:ℤ)) % 2 = 0 := by omega
      have hm : mv s (2 * (x:ℤ)) = x := by unfold mv; rw [if_pos hx]; omega
      rw [ind_succ, e, if_pos hx, hm]
    have h1 : ∃ a b : ℤ, IsUnit (a : ZMod (2 ^ n)) ∧ ∀ x : ℕ,
        ind (n + 1) s ((2 * x + 1 : ℕ) : ℤ) = ind n (nx1 s) (a * x + b) := by
      by_cases hs : s.1 = 0 ∧ s.2 % 2 ≠ 0
      · refine ⟨1, (s.2 + 1) / 2, by simp, fun x => ?_⟩
        have hx : ¬ ((2 * x + 1 : ℕ) : ℤ) % 2 = 0 := by push_cast; omega
        have hm : mv s ((2 * x + 1 : ℕ) : ℤ) = 1 * x + (s.2 + 1) / 2 := by
          unfold mv; rw [if_neg hx, if_pos hs]; push_cast; omega
        rw [ind_succ, if_neg hx, hm]
      · refine ⟨3, 2, ?_, fun x => ?_⟩
        · have : IsUnit ((3:ℕ) : ZMod (2 ^ n)) :=
            (ZMod.isUnit_iff_coprime 3 (2 ^ n)).2 (Nat.Coprime.pow_right n (by norm_num))
          exact_mod_cast this
        · have hx : ¬ ((2 * x + 1 : ℕ) : ℤ) % 2 = 0 := by push_cast; omega
          have hm : mv s ((2 * x + 1 : ℕ) : ℤ) = 3 * x + 2 := by
            unfold mv; rw [if_neg hx, if_neg hs]; push_cast; omega
          rw [ind_succ, if_neg hx, hm]
    obtain ⟨a, b, ha, h1⟩ := h1
    simp only [h0, h1]
    haveI : NeZero (2 ^ n) := ⟨by positivity⟩
    rw [sum_affine (2 ^ n) (ind n (nx1 s))
      (fun x k => by push_cast; exact ind_periodic n _ x k) a b ha, ih, ih]
    ring

/-- A merged chain means the two orbits agree. -/
lemma ind_merge (n : ℕ) : ∀ (g : ℕ) (c x : ℤ), ind n (g, c) x = 0 →
    T^[n] x = T^[n] (3 ^ g * x + c) := by
  induction n with
  | zero =>
    intro g c x h
    have : (g, c) = ((0, 0) : ℕ × ℤ) := by
      by_contra hn; simp only [ind, if_neg hn] at h; exact one_ne_zero h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    simp
  | succ n ih =>
    intro g c x h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [ind_succ] at h
    obtain ⟨r, hr⟩ : ∃ r, (3:ℤ) ^ g = 2 * r + 1 := ⟨(3 ^ g) / 2, by have := pow3_odd g; omega⟩
    rcases Int.even_or_odd' x with ⟨y, rfl | rfl⟩
    · have hx : (2 * y) % 2 = 0 := by omega
      have hm : mv (g, c) (2 * y) = y := by unfold mv; rw [if_pos hx]; omega
      rw [if_pos hx, hm] at h
      rw [T_even]
      rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
      · rw [nx0_even (by omega)] at h
        rw [ih _ _ _ h, show 3 ^ g * (2 * y) + 2 * d = 2 * (3 ^ g * y + d) by ring, T_even]
        congr 1; congr 1; omega
      · rw [nx0_odd (by omega)] at h
        rw [ih _ _ _ h, show 3 ^ g * (2 * y) + (2 * d + 1) = 2 * (3 ^ g * y + d) + 1 by ring,
          T_odd, show (3 * (2 * d + 1) + 1) / 2 = 3 * d + 2 by omega]
        congr 1; ring
    · have hx : ¬ (2 * y + 1) % 2 = 0 := by omega
      rw [if_neg hx] at h
      rcases Int.even_or_odd' c with ⟨d, rfl | rfl⟩
      · have hm : mv (g, 2 * d) (2 * y + 1) = 3 * y + 2 := by
          unfold mv; rw [if_neg hx, if_neg (by simp)]; omega
        rw [nx1_even (by omega), hm] at h
        rw [T_odd, ih _ _ _ h, show 3 ^ g * (2 * y + 1) + 2 * d = 2 * (3 ^ g * y + r + d) + 1 by
          rw [mul_add, mul_one]; linear_combination hr, T_odd,
          show (3 * (2 * d) + 1 - 3 ^ g) / 2 = 3 * d - r by omega]
        congr 1; linear_combination 2 * hr
      · cases g with
        | zero =>
          have hm : mv (0, 2 * d + 1) (2 * y + 1) = y + d + 1 := by
            unfold mv; rw [if_neg hx, if_pos ⟨rfl, by simp only; omega⟩]; simp only; omega
          rw [nx1_odd_zero (by omega), hm] at h
          have := ih _ _ _ h
          rw [T_odd, show (3:ℤ) ^ 0 * (2 * y + 1) + (2 * d + 1) = 2 * (y + d + 1) by ring, T_even,
            this, show (1 - 3 * (2 * d + 1)) / 2 = -3 * d - 1 by omega]
          congr 1; ring
        | succ k =>
          have hm : mv (k + 1, 2 * d + 1) (2 * y + 1) = 3 * y + 2 := by
            unfold mv; rw [if_neg hx, if_neg (by simp)]; omega
          rw [nx1_odd_succ (by omega), hm] at h
          obtain ⟨t, ht⟩ : ∃ t, (3:ℤ) ^ k = 2 * t + 1 :=
            ⟨(3 ^ k) / 2, by have := pow3_odd k; omega⟩
          rw [T_odd, ih _ _ _ h,
            show (3:ℤ) ^ (k + 1) * (2 * y + 1) + (2 * d + 1)
              = 2 * (3 ^ (k + 1) * y + 3 * t + d + 2) by
              rw [pow_succ]; linear_combination 3 * ht, T_even,
            show (2 * d + 1 - 3 ^ k) / 2 = d - t by omega]
          congr 1; rw [pow_succ]; linear_combination 2 * ht

/-- **Synchronization theorem** for the shortcut map on `ℤ`. There is an absolute constant `C`
such that for every offset `c`, every `n ≥ 1` and every window of `2^n` consecutive integers,
at most `C √((1 + log (2+|c|)) / n) · 2^n` starts `x` of the window have
`T^n x ≠ T^n (x + c)`. -/
theorem synchronization : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (a c : ℤ), 1 ≤ n →
    (((range (2 ^ n)).filter fun x : ℕ => T^[n] (a + x) ≠ T^[n] (a + x + c)).card : ℝ)
      ≤ C * Real.sqrt ((1 + Real.log (2 + |(c:ℝ)|)) / n) * 2 ^ n := by
  obtain ⟨C, hC, H⟩ := p_bound
  refine ⟨C, hC, fun n a c hn => ?_⟩
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  have h1 : (((range (2 ^ n)).filter fun x : ℕ => T^[n] (a + x) ≠ T^[n] (a + x + c)).card : ℝ)
      ≤ ∑ x ∈ range (2 ^ n), ind n (0, c) (1 * (x:ℤ) + a) := by
    rw [card_filter]; push_cast
    apply sum_le_sum; intro x _
    rw [show (1 * (x:ℤ) + a) = a + x by ring]
    rcases ind_vals n (0, c) (a + x) with h | h
    · have := ind_merge n 0 c (a + x) h
      rw [pow_zero, one_mul] at this
      rw [if_neg (not_not.2 this), h]
    · rw [h]; split_ifs <;> norm_num
  rw [sum_affine (2 ^ n) (ind n (0, c))
    (fun x k => by push_cast; exact ind_periodic n _ x k) 1 a (by simp), sum_ind] at h1
  have h2 := mul_le_mul_of_nonneg_left (H n c hn) (by positivity : (0:ℝ) ≤ 2 ^ n)
  linarith

/-! ### The project's `shortcutStep` on naturals -/

lemma T_natCast (n : ℕ) : T (n : ℤ) = (shortcutStep n : ℤ) := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [shortcutStep_two_mul]; push_cast; exact T_even k
  · rw [shortcutStep_of_odd ⟨k, rfl⟩, show (3 * (2 * k + 1) + 1) / 2 = 3 * k + 2 by omega]
    push_cast; exact T_odd k

lemma T_iterate_natCast (m : ℕ) : ∀ n : ℕ, T^[m] (n : ℤ) = (shortcutStep^[m] n : ℤ) := by
  induction m with
  | zero => intro n; rfl
  | succ m ih =>
    intro n
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_natCast, ih]

/-- **Synchronization theorem**, natural-number form for `shortcutStep`. -/
theorem shortcut_synchronization : ∃ C : ℝ, 0 < C ∧ ∀ n a c : ℕ, 1 ≤ n →
    (((range (2 ^ n)).filter fun x =>
        shortcutStep^[n] (a + x) ≠ shortcutStep^[n] (a + x + c)).card : ℝ)
      ≤ C * Real.sqrt ((1 + Real.log (2 + c)) / n) * 2 ^ n := by
  obtain ⟨C, hC, H⟩ := synchronization
  refine ⟨C, hC, fun n a c hn => ?_⟩
  have h := H n a c hn
  rw [Int.cast_natCast, abs_of_nonneg (by positivity : (0:ℝ) ≤ c)] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  apply filter_congr; intro x _
  rw [← Nat.cast_add, ← Nat.cast_add, T_iterate_natCast, T_iterate_natCast, Ne, Ne, Nat.cast_inj]

end CollatzConjecture.PairSync
