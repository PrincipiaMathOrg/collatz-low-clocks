import Collatz.Community.Ledger.TriplingPhysicalBitHorizonCount
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonLowerDensity
import Mathlib

namespace CollatzConjecture.TriplingPhysicalBitHorizonTail
open Function
open CollatzConjecture.TriplingPhysicalBitHorizonWords
open CollatzConjecture.TriplingPhysicalBitHorizonCount
open CollatzConjecture.TriplingPhysicalBitHorizonSandwich
open CollatzConjecture.TriplingPhysicalBitHorizonLowerDensity
open Classical

/-! The tail count on the physical progression `B = 10 + 144 * (r + q * n)`: the number of
`n < N` carrying a tail candidate `High` at level `M` is at most
`40 * N * G * (39/40)^(M+1) + (20/19) * (39/20)^(H+1)`, with `G = a * (144 * q)` and `H` the
binary horizon of the largest parent. Each word contributes one residue class
(`TriplingPhysicalBitHorizonCount.one_class`), the words of length `m` with `2^m ≤ 3^o` number
at most `(39/20)^m` (`potential_count`), and the two geometric sums are summed exactly. -/

/-- The 3-adic compatibility of the word `w` at the `n`-th physical parent. -/
def cong (a r q : ℕ) (w : List Bool) (n : ℕ) : Prop :=
  2 ^ w.length * (a * (10 + 144 * (r + q * n)) - 1) ≡ offset w [MOD 3 ^ odds w]

private theorem affine (a r q m n : ℕ) (ap : 0 < a) :
    2 ^ m * (a * (10 + 144 * (r + q * n)) - 1)
      = 2 ^ m * (a * (10 + 144 * r) - 1) + 2 ^ m * (a * (144 * q)) * n := by
  have h1 : a * (10 + 144 * (r + q * n)) = a * (10 + 144 * r) + a * (144 * q) * n := by ring
  have h2 : 1 ≤ a * (10 + 144 * r) := Nat.mul_pos ap (by omega)
  have h3 : a * (10 + 144 * (r + q * n)) - 1 = (a * (10 + 144 * r) - 1) + a * (144 * q) * n := by
    rw [h1]; omega
  rw [h3]; ring

private theorem count_zero_of_not (p : ℕ → Prop) (h : ∀ n, ¬ p n) (N : ℕ) :
    Nat.count p N = 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.count_succ, ih, if_neg (h N)]

private theorem class_bound (P C G N x₀ : ℕ) (p : ℕ → Prop) (hP : 0 < P) (hG : 0 < G)
    (hgG : Nat.gcd P C ∣ G) (cls : ∀ n, p n → n ≡ x₀ [MOD P / Nat.gcd P C]) :
    Nat.count p N * P ≤ N * G + P ∧ (P ∣ N → Nat.count p N * P ≤ N * G) := by
  have hg : 0 < Nat.gcd P C := Nat.gcd_pos_of_pos_left C hP
  have hDg : P / Nat.gcd P C * Nat.gcd P C = P := Nat.div_mul_cancel (Nat.gcd_dvd_left P C)
  have hD : 0 < P / Nat.gcd P C := Nat.div_pos (Nat.le_of_dvd hP (Nat.gcd_dvd_left P C)) hg
  have hgG' : Nat.gcd P C ≤ G := Nat.le_of_dvd hG hgG
  have hc : Nat.count p N ≤ N / (P / Nat.gcd P C) +
      if x₀ % (P / Nat.gcd P C) < N % (P / Nat.gcd P C) then 1 else 0 :=
    le_of_le_of_eq (Nat.count_mono_left fun n _ h => cls n h) (Nat.count_modEq_card N hD x₀)
  generalize P / Nat.gcd P C = D at hDg hD hc
  generalize Nat.gcd P C = g at hDg hgG'
  constructor
  · have h1 : Nat.count p N ≤ N / D + 1 := by
      refine hc.trans ?_
      split_ifs <;> omega
    calc Nat.count p N * P ≤ (N / D + 1) * P := Nat.mul_le_mul_right _ h1
      _ = (N / D * D) * g + P := by rw [← hDg]; ring
      _ ≤ N * g + P :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_mul_le_self N D)) _
      _ ≤ N * G + P := Nat.add_le_add_right (Nat.mul_le_mul_left _ hgG') _
  · intro hPN
    have hDN : D ∣ N := (Dvd.intro g hDg).trans hPN
    have h0 : N % D = 0 := Nat.mod_eq_zero_of_dvd hDN
    have h1 : Nat.count p N ≤ N / D := by
      refine hc.trans ?_
      rw [h0]; simp
    calc Nat.count p N * P ≤ (N / D) * P := Nat.mul_le_mul_right _ h1
      _ = (N / D * D) * g := by rw [← hDg]; ring
      _ ≤ N * g := Nat.mul_le_mul_right _ (Nat.div_mul_le_self N D)
      _ ≤ N * G := Nat.mul_le_mul_left _ hgG'

/-- One word meets at most `N * G / 3^o + 1` of the first `N` parents, and at most
`N * G / 3^o` when `3^o` divides `N`. -/
theorem cong_count {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) (w : List Bool) (N : ℕ) :
    Nat.count (cong a r q w) N * 3 ^ odds w ≤ N * (a * (144 * q)) + 3 ^ odds w ∧
    (3 ^ odds w ∣ N → Nat.count (cong a r q w) N * 3 ^ odds w ≤ N * (a * (144 * q))) := by
  have hP : 0 < 3 ^ odds w := by positivity
  have hG : 0 < a * (144 * q) := by positivity
  by_cases hsol : ∃ x₀, cong a r q w x₀
  · obtain ⟨x₀, hx₀⟩ := hsol
    have form : ∀ n, cong a r q w n ↔
        2 ^ w.length * (a * (10 + 144 * r) - 1) + 2 ^ w.length * (a * (144 * q)) * n ≡
          offset w [MOD 3 ^ odds w] := by
      intro n; unfold cong; rw [affine a r q w.length n ap]
    have cls : ∀ n, cong a r q w n → n ≡ x₀
        [MOD 3 ^ odds w / Nat.gcd (3 ^ odds w) (2 ^ w.length * (a * (144 * q)))] :=
      fun n hn => (one_class hP ((form x₀).mp hx₀) n).mp ((form n).mp hn)
    have cop : Nat.Coprime (Nat.gcd (3 ^ odds w) (2 ^ w.length * (a * (144 * q))))
        (2 ^ w.length) :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _)
        (Nat.Coprime.pow (odds w) w.length (by decide : Nat.Coprime 3 2))
    have hgG : Nat.gcd (3 ^ odds w) (2 ^ w.length * (a * (144 * q))) ∣ a * (144 * q) :=
      cop.dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
    exact class_bound _ _ _ N x₀ _ hP hG hgG cls
  · have h0 : Nat.count (cong a r q w) N = 0 :=
      count_zero_of_not _ (fun n hn => hsol ⟨n, hn⟩) N
    rw [h0, Nat.zero_mul]
    exact ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩

private theorem words_succ (n : ℕ) :
    words (n + 1) = (words n).map (false :: ·) ++ (words n).map (true :: ·) := rfl

theorem mem_words (w : List Bool) : w ∈ words w.length := by
  induction w with
  | nil =>
    show ([] : List Bool) ∈ [[]]
    exact List.mem_singleton.mpr rfl
  | cons b w ih =>
    rw [List.length_cons, words_succ, List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨w, ih, rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨w, ih, rfl⟩)

theorem length_of_mem_words : ∀ (m : ℕ) (w : List Bool), w ∈ words m → w.length = m := by
  intro m
  induction m with
  | zero =>
    intro w hw
    have hw' : w ∈ [([] : List Bool)] := hw
    rw [List.mem_singleton.mp hw']
    rfl
  | succ m ih =>
    intro w hw
    rw [words_succ, List.mem_append] at hw
    rcases hw with hw | hw
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [List.length_cons, ih u hu]
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
      rw [List.length_cons, ih u hu]

/-- Level `m` of the tail: a compatible word of length exactly `m` with gain at least one. -/
def lvl (a r q m n : ℕ) : Prop :=
  ∃ w : List Bool, w.length = m ∧ cong a r q w n ∧ 2 ^ m ≤ 3 ^ odds w

/-- Some member of the list `L` satisfies `p` at `n`. -/
def anyOf (L : List (List Bool)) (p : List Bool → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ w ∈ L, p w n

private theorem count_anyOf (L : List (List Bool)) (p : List Bool → ℕ → Prop) (U N : ℕ)
    (hU : ∀ w ∈ L, Nat.count (p w) N ≤ U) :
    Nat.count (anyOf L p) N ≤ L.length * U := by
  induction L with
  | nil =>
    rw [count_zero_of_not (anyOf [] p) (fun n h => by obtain ⟨w, hw, _⟩ := h; cases hw)]
    exact Nat.zero_le _
  | cons x L ih =>
    have h1 := count_le_of_imp_or (anyOf (x :: L) p) (p x) (anyOf L p) 0
      (fun n _ h => by
        obtain ⟨w, hw, hp⟩ := h
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl hp
        · exact Or.inr ⟨w, hw', hp⟩) N
    have h2 := hU x (List.mem_cons.mpr (Or.inl rfl))
    have h3 := ih (fun w hw => hU w (List.mem_cons_of_mem _ hw))
    rw [List.length_cons, Nat.add_one_mul]
    omega

theorem lvl_count_nat {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) (m N : ℕ) :
    Nat.count (lvl a r q m) N ≤
      ((words m).filter (fun w => decide (2 ^ m ≤ 3 ^ odds w))).length *
        (N * (a * (144 * q)) / 2 ^ m + 1) := by
  have hmono : Nat.count (lvl a r q m) N ≤
      Nat.count (anyOf ((words m).filter (fun w => decide (2 ^ m ≤ 3 ^ odds w)))
        (cong a r q)) N :=
    Nat.count_mono_left fun n _ h => by
      obtain ⟨w, hlen, hc, hg⟩ := h
      exact ⟨w, List.mem_filter.mpr ⟨by rw [← hlen]; exact mem_words w, decide_eq_true hg⟩, hc⟩
  refine hmono.trans
    (count_anyOf ((words m).filter (fun w => decide (2 ^ m ≤ 3 ^ odds w)))
      (cong a r q) _ N ?_)
  intro w hw
  obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
  have hg : 2 ^ m ≤ 3 ^ odds w := of_decide_eq_true hw2
  have h := (cong_count r ap qp w N).1
  have e : (Nat.count (cong a r q w) N - 1) * 3 ^ odds w ≤ N * (a * (144 * q)) := by
    rw [Nat.sub_mul, Nat.one_mul]; omega
  have h3 : Nat.count (cong a r q w) N - 1 ≤ N * (a * (144 * q)) / 2 ^ m :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr (le_trans (Nat.mul_le_mul_left _ hg) e)
  omega

private theorem pot_le (m : ℕ) :
    ((words m).filter (fun w => decide (2 ^ m ≤ 3 ^ odds w))).length * 20 ^ m ≤ 39 ^ m := by
  have h := potential_count m
  generalize ((words m).filter (fun w => decide (2 ^ m ≤ 3 ^ odds w))).length = c at h ⊢
  have h8 := Nat.pow_le_pow_left h 8
  rw [mul_pow] at h8
  have he : (2 ^ m) ^ 5 ≤ (2 ^ ((5 * m + 7) / 8)) ^ 8 := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hnum : ((3 : ℕ) ^ 8 * 20 ^ 8) ^ m ≤ (39 ^ 8 * 2 ^ 5) ^ m :=
    Nat.pow_le_pow_left (by norm_num) m
  rw [mul_pow, mul_pow, pow_right_comm 3 8 m, pow_right_comm 20 8 m, pow_right_comm 39 8 m,
    pow_right_comm 2 5 m] at hnum
  by_contra! bad
  have b8 := Nat.pow_lt_pow_left bad (by decide : 8 ≠ 0)
  rw [mul_pow] at b8
  have hZ : 0 < (2 ^ m) ^ 5 := by positivity
  generalize (2 ^ ((5 * m + 7) / 8)) ^ 8 = Ee at h8 he
  generalize (2 ^ m) ^ 5 = Z at he hnum hZ
  generalize (3 ^ m) ^ 8 = T at h8 hnum
  generalize (20 ^ m) ^ 8 = W at hnum b8
  generalize (39 ^ m) ^ 8 = V at hnum b8
  generalize c ^ 8 = c8 at h8 b8
  have s1 : V * Z < c8 * W * Z := Nat.mul_lt_mul_of_pos_right b8 hZ
  have s2 : c8 * W * Z ≤ c8 * W * Ee := Nat.mul_le_mul_left _ he
  have s3 : Ee * c8 * W ≤ T * W := Nat.mul_le_mul_right _ h8
  nlinarith [s1, s2, s3, hnum]

/-- The level-`m` tail count, in closed form. -/
theorem lvl_count {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) (m N : ℕ) :
    (Nat.count (lvl a r q m) N : ℝ) ≤
      (N : ℝ) * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ m + (39 / 20 : ℝ) ^ m := by
  have h := lvl_count_nat r ap qp m N
  have hp := pot_le m
  generalize ((words m).filter (fun w => decide (2 ^ m ≤ 3 ^ odds w))).length = c at h hp
  have hR : (Nat.count (lvl a r q m) N : ℝ) ≤
      (c : ℝ) * (((N * (a * (144 * q)) / 2 ^ m : ℕ) : ℝ) + 1) := by
    exact_mod_cast h
  have hdiv : ((N * (a * (144 * q)) / 2 ^ m : ℕ) : ℝ) ≤
      ((N * (a * (144 * q)) : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := Nat.cast_div_le
  have hc : (c : ℝ) ≤ (39 / 20 : ℝ) ^ m := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast hp
  have e : (39 / 40 : ℝ) ^ m = (39 / 20 : ℝ) ^ m / 2 ^ m := by
    rw [← div_pow]; norm_num
  calc (Nat.count (lvl a r q m) N : ℝ)
      ≤ (c : ℝ) * (((N * (a * (144 * q)) / 2 ^ m : ℕ) : ℝ) + 1) := hR
    _ ≤ (39 / 20 : ℝ) ^ m *
          (((N * (a * (144 * q)) : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) + 1) :=
        mul_le_mul hc (by linarith) (by positivity) (by positivity)
    _ = (N : ℝ) * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ m + (39 / 20 : ℝ) ^ m := by
        rw [e]; push_cast; ring

/-- Tail candidates with length in `(M, M + J]`. -/
def highUpTo (a r q M J n : ℕ) : Prop :=
  ∃ w : List Bool, M < w.length ∧ w.length ≤ M + J ∧ cong a r q w n ∧
    2 ^ w.length ≤ 3 ^ odds w

theorem highUpTo_count {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) (M N J : ℕ) :
    (Nat.count (highUpTo a r q M J) N : ℝ) ≤
      (N : ℝ) * ((a * (144 * q) : ℕ) : ℝ) *
          (40 * (39 / 40 : ℝ) ^ (M + 1) - 40 * (39 / 40 : ℝ) ^ (M + 1 + J))
        + 20 / 19 * (39 / 20 : ℝ) ^ (M + 1 + J) := by
  induction J with
  | zero =>
    rw [count_zero_of_not _ (fun n h => by obtain ⟨w, h1, h2, _⟩ := h; omega)]
    have e : (40 * (39 / 40 : ℝ) ^ (M + 1) - 40 * (39 / 40 : ℝ) ^ (M + 1 + 0)) = 0 := by
      rw [Nat.add_zero]; ring
    rw [e, mul_zero, zero_add, Nat.cast_zero]
    positivity
  | succ J ih =>
    have h1 := count_le_of_imp_or (highUpTo a r q M (J + 1)) (highUpTo a r q M J)
      (lvl a r q (M + 1 + J)) 0
      (fun n _ h => by
        obtain ⟨w, hl1, hl2, hc, hg⟩ := h
        by_cases hle : w.length ≤ M + J
        · exact Or.inl ⟨w, hl1, hle, hc, hg⟩
        · have hlen : w.length = M + 1 + J := by omega
          exact Or.inr ⟨w, hlen, hc, by rw [← hlen]; exact hg⟩) N
    have h1' : Nat.count (highUpTo a r q M (J + 1)) N ≤
        Nat.count (highUpTo a r q M J) N + Nat.count (lvl a r q (M + 1 + J)) N := by omega
    have h1R : (Nat.count (highUpTo a r q M (J + 1)) N : ℝ) ≤
        (Nat.count (highUpTo a r q M J) N : ℝ) + (Nat.count (lvl a r q (M + 1 + J)) N : ℝ) := by
      exact_mod_cast h1'
    have h2 := lvl_count r ap qp (M + 1 + J) N
    have ex : (39 / 40 : ℝ) ^ (M + 1 + (J + 1)) = (39 / 40 : ℝ) ^ (M + 1 + J) * (39 / 40) := by
      rw [← add_assoc, pow_succ]
    have ey : (39 / 20 : ℝ) ^ (M + 1 + (J + 1)) = (39 / 20 : ℝ) ^ (M + 1 + J) * (39 / 20) := by
      rw [← add_assoc, pow_succ]
    rw [ex, ey]
    nlinarith [ih, h1R, h2]

/-- The tail count: at most `40 * N * G * (39/40)^(M+1) + (20/19) * (39/20)^(M+1+(H-M))`,
where `H = log2 (B N) + 1` bounds every binary horizon below `N`. -/
theorem high_count {a q : ℕ} (r : ℕ) (ap : 0 < a) (qp : 0 < q) (M N : ℕ) :
    (Nat.count (highAt a r q M) N : ℝ) ≤
      40 * (N : ℝ) * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ (M + 1)
        + 20 / 19 * (39 / 20 : ℝ) ^ (M + 1 + ((10 + 144 * (r + q * N)).log2 + 1 - M)) := by
  have hm : Nat.count (highAt a r q M) N ≤
      Nat.count (highUpTo a r q M ((10 + 144 * (r + q * N)).log2 + 1 - M)) N :=
    Nat.count_mono_left fun n hn h => by
      obtain ⟨w, h1, h2, hc, hg⟩ := h
      have hB : 10 + 144 * (r + q * n) ≤ 10 + 144 * (r + q * N) := by
        have := Nat.mul_le_mul_left q hn.le
        omega
      have hl : (10 + 144 * (r + q * n)).log2 ≤ (10 + 144 * (r + q * N)).log2 :=
        (Nat.le_log2 (by omega)).mpr
          (le_trans ((Nat.le_log2 (by omega)).mp (Nat.le_refl _)) hB)
      exact ⟨w, h1, by omega, hc, hg⟩
  have hR : (Nat.count (highAt a r q M) N : ℝ) ≤
      (Nat.count (highUpTo a r q M ((10 + 144 * (r + q * N)).log2 + 1 - M)) N : ℝ) := by
    exact_mod_cast hm
  have h := highUpTo_count r ap qp M N ((10 + 144 * (r + q * N)).log2 + 1 - M)
  have hx : (0 : ℝ) ≤ (N : ℝ) * ((a * (144 * q) : ℕ) : ℝ) *
      (40 * (39 / 40 : ℝ) ^ (M + 1 + ((10 + 144 * (r + q * N)).log2 + 1 - M))) := by
    positivity
  nlinarith [h, hR, hx]

/-- The explicit finite-level upper bound for the weak physical count. -/
theorem weak_count_upper_explicit {a r q : ℕ} (ha : a = 6 ∨ a = 9) (hq : 1 ≤ q) (M N : ℕ) :
    (Nat.count (weakAt a r q) N : ℝ) ≤
      (N : ℝ) * lowDensity a r q M + 196610 * (3 : ℝ) ^ M
        + 40 * (N : ℝ) * ((a * (144 * q) : ℕ) : ℝ) * (39 / 40 : ℝ) ^ (M + 1)
        + 20 / 19 * (39 / 20 : ℝ) ^ (M + 1 + ((10 + 144 * (r + q * N)).log2 + 1 - M)) := by
  have h1 := weak_count_upper (r := r) ha hq M N
  have h2 := high_count r (by omega : 0 < a) hq M N
  linarith

#print axioms cong_count
#print axioms lvl_count
#print axioms high_count
#print axioms weak_count_upper_explicit
end CollatzConjecture.TriplingPhysicalBitHorizonTail
