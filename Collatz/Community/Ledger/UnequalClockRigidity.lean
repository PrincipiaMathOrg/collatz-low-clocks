import Mathlib

/-!
# Unequal-clock rigidity on the expanding rational grid (n-4ee0ace044 §3)

Part lean-aca38d59d447. `T` is the shortcut map `n ↦ n/2` (even), `(3n+1)/2` (odd).
Write `E = h+2`, `v = 2^h w`. The upper arm through `h+4+r` consists of
`9B-1 = (16v-5)/3`, `8v-2`, `2^(E-t) 3^t w - 1` (`t ≤ E`) and `X/2^l` (`l ≤ r`),
`X = 3^E w - 1`. If `d` is odd, `7 d 3^r < w`, `3 ∤ w`, `d x = A w + c` with `|c| ≤ d`,
and `T^[i] x` is an upper-arm vertex for some `i ≤ r`, then `x + 1 = 2^a 3^b w` with
`a + b ∈ {E-1, E}`. The only use of the size of `r` is `r ≥ 2`, which follows from the
defining inequality `18·196609·3^h ≤ 2^(h+r)`; `r < h` gives `r < E`.

Proof: `2^i T^i x = 3^o x + J` with `3^o ≤ J + 2^o`, `J + 2^i ≤ 3^i` (`affine`,
`jay_lower`, `jay_upper`). At each vertex the equation reads `w·N = R` with `|R| < w`, so
`R = 0`. This kills the first two vertices, forces `c = -d`, `o = i` at the pre-exit
vertices, and at `X/2^l` forces `J + 2^a = 3^o`, whence `a ∈ {o, o-1}` (`jay_eq`).
-/

namespace CollatzConjecture.UnequalClockRigidity

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd steps among the first `i` steps from `x`. -/
def oc : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, i + 1 => oc (T x) i + (if x % 2 = 0 then 0 else 1)

/-- The additive term `J` of `2^i T^i x = 3^o x + J`. -/
def jay : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, i + 1 => (if x % 2 = 0 then 0 else 3 ^ oc (T x) i) + 2 * jay (T x) i

theorem affine (i : ℕ) : ∀ x : ℕ, 2 ^ i * T^[i] x = 3 ^ oc x i * x + jay x i := by
  induction i with
  | zero => intro x; simp [oc, jay]
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply]
    have h := ih (T x)
    by_cases hx : x % 2 = 0
    · have e1 : oc x (i + 1) = oc (T x) i := by simp [oc, hx]
      have e2 : jay x (i + 1) = 2 * jay (T x) i := by simp [jay, hx]
      have hT : 2 * T x = x := by unfold T; rw [if_pos hx]; omega
      rw [e1, e2, pow_succ]
      calc 2 ^ i * 2 * T^[i] (T x) = 2 * (2 ^ i * T^[i] (T x)) := by ring
        _ = 2 * (3 ^ oc (T x) i * T x + jay (T x) i) := by rw [h]
        _ = 3 ^ oc (T x) i * (2 * T x) + 2 * jay (T x) i := by ring
        _ = 3 ^ oc (T x) i * x + 2 * jay (T x) i := by rw [hT]
    · have e1 : oc x (i + 1) = oc (T x) i + 1 := by simp [oc, hx]
      have e2 : jay x (i + 1) = 3 ^ oc (T x) i + 2 * jay (T x) i := by simp [jay, hx]
      have hT : 2 * T x = 3 * x + 1 := by unfold T; rw [if_neg hx]; omega
      rw [e1, e2, pow_succ]
      calc 2 ^ i * 2 * T^[i] (T x) = 2 * (2 ^ i * T^[i] (T x)) := by ring
        _ = 2 * (3 ^ oc (T x) i * T x + jay (T x) i) := by rw [h]
        _ = 3 ^ oc (T x) i * (2 * T x) + 2 * jay (T x) i := by ring
        _ = 3 ^ (oc (T x) i + 1) * x + (3 ^ oc (T x) i + 2 * jay (T x) i) := by
          rw [hT]; ring

theorem oc_le (i : ℕ) : ∀ x, oc x i ≤ i := by
  induction i with
  | zero => intro x; simp [oc]
  | succ i ih =>
    intro x
    have h := ih (T x)
    by_cases hx : x % 2 = 0
    · have e1 : oc x (i + 1) = oc (T x) i := by simp [oc, hx]
      omega
    · have e1 : oc x (i + 1) = oc (T x) i + 1 := by simp [oc, hx]
      omega

theorem jay_upper (i : ℕ) : ∀ x, jay x i + 2 ^ i ≤ 3 ^ i := by
  induction i with
  | zero => intro x; simp [jay]
  | succ i ih =>
    intro x
    have h1 := ih (T x)
    have h2 : 3 ^ oc (T x) i ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) (oc_le i (T x))
    rw [pow_succ, pow_succ]
    by_cases hx : x % 2 = 0
    · have e2 : jay x (i + 1) = 2 * jay (T x) i := by simp [jay, hx]
      omega
    · have e2 : jay x (i + 1) = 3 ^ oc (T x) i + 2 * jay (T x) i := by simp [jay, hx]
      omega

theorem jay_lower (i : ℕ) : ∀ x, 3 ^ oc x i ≤ jay x i + 2 ^ oc x i := by
  induction i with
  | zero => intro x; simp [oc, jay]
  | succ i ih =>
    intro x
    have h1 := ih (T x)
    by_cases hx : x % 2 = 0
    · have e1 : oc x (i + 1) = oc (T x) i := by simp [oc, hx]
      have e2 : jay x (i + 1) = 2 * jay (T x) i := by simp [jay, hx]
      rw [e1, e2]; omega
    · have e1 : oc x (i + 1) = oc (T x) i + 1 := by simp [oc, hx]
      have e2 : jay x (i + 1) = 3 ^ oc (T x) i + 2 * jay (T x) i := by simp [jay, hx]
      rw [e1, e2, pow_succ, pow_succ]; omega

/-- If `J + 2^a = 3^o` then `a = o` or `a = o - 1`. -/
theorem jay_eq (i : ℕ) : ∀ x a, jay x i + 2 ^ a = 3 ^ oc x i →
    a = oc x i ∨ a + 1 = oc x i := by
  induction i with
  | zero =>
    intro x a h
    simp only [jay, oc, pow_zero, zero_add] at h
    left
    simp only [oc]
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exact h0
    · have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h0
      omega
  | succ i ih =>
    intro x a h
    have hl := jay_lower i (T x)
    have hodd : 3 ^ oc (T x) i % 2 = 1 := by norm_num [Nat.pow_mod]
    by_cases hx : x % 2 = 0
    · have e1 : oc x (i + 1) = oc (T x) i := by simp [oc, hx]
      have e2 : jay x (i + 1) = 2 * jay (T x) i := by simp [jay, hx]
      rw [e1, e2] at h
      rw [e1]
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simp only [pow_zero] at h
        rcases Nat.lt_or_ge (oc (T x) i) 2 with ho | ho
        · omega
        · exfalso
          obtain ⟨k, hk⟩ : ∃ k, oc (T x) i = k + 2 := ⟨oc (T x) i - 2, by omega⟩
          rw [hk] at h hl
          have hk2 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
          simp only [pow_add] at h hl
          norm_num at h hl
          omega
      · exfalso
        obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ] at h
        omega
    · have e1 : oc x (i + 1) = oc (T x) i + 1 := by simp [oc, hx]
      have e2 : jay x (i + 1) = 3 ^ oc (T x) i + 2 * jay (T x) i := by simp [jay, hx]
      rw [e1, e2, pow_succ] at h
      rw [e1]
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0
        simp only [pow_zero] at h
        omega
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
        rw [pow_succ] at h
        have h' : jay (T x) i + 2 ^ b = 3 ^ oc (T x) i := by omega
        rcases ih (T x) b h' with hb | hb
        · left; omega
        · right; omega

theorem sep {w N R : ℤ} (hlo : -w < R) (hhi : R < w) (h : w * N = R) : R = 0 ∧ N = 0 := by
  have hw0 : 0 < w := by linarith
  rcases lt_trichotomy N 0 with hN | hN | hN
  · exfalso
    have : w * N ≤ -w := by nlinarith
    linarith
  · subst hN
    exact ⟨by simpa using h.symm, rfl⟩
  · exfalso
    have : w ≤ w * N := by nlinarith
    linarith

set_option maxHeartbeats 1000000 in
/-- **Unequal-clock rigidity.** Any start on the rational grid `x = (A w + c)/d` that meets
the upper arm by clock `i ≤ r` is `2^a 3^b w - 1` with `a + b ∈ {E-1, E}`, `E = h+2`. -/
theorem rigidity {h r d w i x : ℕ} {A c : ℤ}
    (hr : 18 * 196609 * 3 ^ h ≤ 2 ^ (h + r)) (hrh : r < h)
    (hd : d % 2 = 1) (hw : 7 * d * 3 ^ r < w) (h3 : ¬ 3 ∣ w)
    (hgrid : (d : ℤ) * x = A * w + c) (hc : |c| ≤ d) (hi : i ≤ r)
    (harm : T^[i] x + 2 = 2 ^ (h + 3) * w ∨
            3 * T^[i] x + 5 = 2 ^ (h + 4) * w ∨
            (∃ t ≤ h + 2, T^[i] x + 1 = 2 ^ (h + 2 - t) * 3 ^ t * w) ∨
            (∃ l ≤ r, 2 ^ l * T^[i] x + 1 = 3 ^ (h + 2) * w)) :
    ∃ a b : ℕ, x + 1 = 2 ^ a * 3 ^ b * w ∧ (a + b + 1 = h + 2 ∨ a + b = h + 2) := by
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have h1 : 2 ^ (h + r) ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ h ≤ 3 ^ h := Nat.pow_le_pow_left (by norm_num) h
    have h3p : 0 < 3 ^ h := by positivity
    rw [pow_succ] at h1
    omega
  have h2rN : 2 * 2 ^ r ≤ 3 ^ r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 3 by norm_num) k
    rw [pow_add, pow_add]
    norm_num
    omega
  have haffN := affine i x
  have hJuN := jay_upper i x
  have hJlN := jay_lower i x
  have hoi := oc_le i x
  have hJeq := jay_eq i x
  generalize T^[i] x = y at haffN harm
  generalize oc x i = o at haffN hJlN hoi hJeq
  generalize jay x i = J at haffN hJuN hJlN hJeq
  -- integer facts
  have key : (d : ℤ) * 2 ^ i * y = 3 ^ o * (A * w + c) + d * J := by
    have h0 : (2 : ℤ) ^ i * y = 3 ^ o * x + J := by exact_mod_cast haffN
    rw [← hgrid]
    linear_combination (d : ℤ) * h0
  have hD : (1 : ℤ) ≤ d := by
    have : 1 ≤ d := by omega
    exact_mod_cast this
  have hcl : -(d : ℤ) ≤ c := (abs_le.mp hc).1
  have hch : c ≤ (d : ℤ) := (abs_le.mp hc).2
  have hP : (0 : ℤ) < 3 ^ o := by positivity
  have hPS : (3 : ℤ) ^ o ≤ 3 ^ i := pow_le_pow_right₀ (by norm_num) hoi
  have hSR : (3 : ℤ) ^ i ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) hi
  have hQ1 : (1 : ℤ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hQO : (2 : ℤ) ^ o ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) hoi
  have hQr : (2 : ℤ) ^ i ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hi
  have h2r : 2 * (2 : ℤ) ^ r ≤ 3 ^ r := by exact_mod_cast h2rN
  have hJu : (J : ℤ) + 2 ^ i ≤ 3 ^ i := by exact_mod_cast hJuN
  have hJl : (3 : ℤ) ^ o ≤ J + 2 ^ o := by exact_mod_cast hJlN
  have hJ0 : (0 : ℤ) ≤ J := by positivity
  have hwZ : 7 * (d : ℤ) * 3 ^ r < w := by exact_mod_cast hw
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have hPc_lo : -(d : ℤ) * 3 ^ o ≤ 3 ^ o * c := by
    have := mul_le_mul_of_nonneg_left hcl hP.le
    linarith [show (3 : ℤ) ^ o * -(d : ℤ) = -(d : ℤ) * 3 ^ o by ring]
  have hPc_hi : 3 ^ o * c ≤ (d : ℤ) * 3 ^ o := by
    have := mul_le_mul_of_nonneg_left hch hP.le
    linarith [show (3 : ℤ) ^ o * (d : ℤ) = (d : ℤ) * 3 ^ o by ring]
  have hDP : (d : ℤ) * 3 ^ o ≤ d * 3 ^ i := mul_le_mul_of_nonneg_left hPS hd0
  have hDS : (d : ℤ) * 3 ^ i ≤ d * 3 ^ r := mul_le_mul_of_nonneg_left hSR hd0
  have hDJ : (d : ℤ) * (J + 2 ^ i) ≤ d * 3 ^ i := mul_le_mul_of_nonneg_left hJu hd0
  have hDQ1 : (d : ℤ) * 1 ≤ d * 2 ^ i := mul_le_mul_of_nonneg_left hQ1 hd0
  have hDO : (d : ℤ) * 3 ^ o ≤ d * (J + 2 ^ o) := mul_le_mul_of_nonneg_left hJl hd0
  have hDOQ : (d : ℤ) * 2 ^ o ≤ d * 2 ^ i := mul_le_mul_of_nonneg_left hQO hd0
  have hDQr : (d : ℤ) * 2 ^ i ≤ d * 2 ^ r := mul_le_mul_of_nonneg_left hQr hd0
  have hD2r : (d : ℤ) * (2 * 2 ^ r) ≤ d * 3 ^ r := mul_le_mul_of_nonneg_left h2r hd0
  have hdJ0 : (0 : ℤ) ≤ d * J := mul_nonneg hd0 hJ0
  have hdR0 : (0 : ℤ) ≤ d * 3 ^ r := by positivity
  rcases harm with e | e | ⟨t, ht, e⟩ | ⟨l, hl, e⟩
  · -- vertex 8v - 2
    exfalso
    have eZ : (y : ℤ) + 2 = 2 ^ (h + 3) * w := by exact_mod_cast e
    have hEq : (w : ℤ) * (d * 2 ^ i * 2 ^ (h + 3) - 3 ^ o * A) =
        3 ^ o * c + d * J + 2 * d * 2 ^ i := by
      linear_combination key - ((d : ℤ) * 2 ^ i) * eZ
    obtain ⟨hR, -⟩ := sep (by linarith) (by linarith) hEq
    linarith
  · -- vertex 9B - 1 = (16v - 5)/3
    exfalso
    have eZ : 3 * (y : ℤ) + 5 = 2 ^ (h + 4) * w := by exact_mod_cast e
    have hEq : (w : ℤ) * (d * 2 ^ i * 2 ^ (h + 4) - 3 * 3 ^ o * A) =
        3 * 3 ^ o * c + 3 * d * J + 5 * d * 2 ^ i := by
      linear_combination 3 * key - ((d : ℤ) * 2 ^ i) * eZ
    obtain ⟨hR, -⟩ := sep (by linarith) (by linarith) hEq
    linarith
  · -- pre-exit vertices 2^(E-t) 3^t w - 1
    have eZ : (y : ℤ) + 1 = 2 ^ (h + 2 - t) * 3 ^ t * w := by exact_mod_cast e
    have hEq : (w : ℤ) * (d * 2 ^ i * (2 ^ (h + 2 - t) * 3 ^ t) - 3 ^ o * A) =
        3 ^ o * c + d * J + d * 2 ^ i := by
      linear_combination key - ((d : ℤ) * 2 ^ i) * eZ
    obtain ⟨hR, hN⟩ := sep (by linarith) (by linarith) hEq
    -- o = i
    have hQle : (d : ℤ) * 2 ^ i ≤ d * 2 ^ o := by linarith
    have hQle' : (2 : ℤ) ^ i ≤ 2 ^ o := le_of_mul_le_mul_left hQle (by linarith)
    have hQleN : 2 ^ i ≤ 2 ^ o := by exact_mod_cast hQle'
    have hoe : o = i := by
      by_contra hne
      have h1 : 2 ^ (o + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 0 < 2 ^ o := by positivity
      rw [pow_succ] at h1
      omega
    subst hoe
    have hJE : (J : ℤ) + 2 ^ o = 3 ^ o := by linarith
    have hc' : c = -(d : ℤ) := by
      have h0 : (3 : ℤ) ^ o * (c + d) = 0 := by linear_combination hR - (d : ℤ) * hJE
      rcases mul_eq_zero.mp h0 with h0 | h0
      · exact absurd h0 (by positivity)
      · linarith
    have hmainZ : (d : ℤ) * (3 ^ o * (x + 1) - 2 ^ o * (2 ^ (h + 2 - t) * 3 ^ t) * w) = 0 := by
      linear_combination (3 : ℤ) ^ o * hgrid + (3 : ℤ) ^ o * hc' - (w : ℤ) * hN
    have hmainZ' : (3 : ℤ) ^ o * (x + 1) = 2 ^ o * (2 ^ (h + 2 - t) * 3 ^ t) * w := by
      rcases mul_eq_zero.mp hmainZ with h0 | h0
      · linarith
      · linarith
    have hmain : 3 ^ o * (x + 1) = 2 ^ o * (2 ^ (h + 2 - t) * 3 ^ t) * w := by
      exact_mod_cast hmainZ'
    have hot : o ≤ t := by
      by_contra hlt
      have hsp : 3 ^ o = 3 ^ t * 3 ^ (o - t) := by rw [← pow_add]; congr 1; omega
      have heq : 3 ^ (o - t) * (x + 1) = 2 ^ o * 2 ^ (h + 2 - t) * w := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 ^ t by positivity)
        calc 3 ^ t * (3 ^ (o - t) * (x + 1)) = 3 ^ o * (x + 1) := by rw [hsp]; ring
          _ = 2 ^ o * (2 ^ (h + 2 - t) * 3 ^ t) * w := hmain
          _ = 3 ^ t * (2 ^ o * 2 ^ (h + 2 - t) * w) := by ring
      have h3d : 3 ∣ 2 ^ o * 2 ^ (h + 2 - t) * w := by
        rw [← heq]
        exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3d with h1 | h1
      · rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h1 with h2 | h2
        · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
          norm_num at this
        · have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h2
          norm_num at this
      · exact h3 h1
    refine ⟨o + (h + 2 - t), t - o, ?_, Or.inr (by omega)⟩
    have hsp : 3 ^ t = 3 ^ o * 3 ^ (t - o) := by rw [← pow_add]; congr 1; omega
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 ^ o by positivity)
    calc 3 ^ o * (x + 1) = 2 ^ o * (2 ^ (h + 2 - t) * 3 ^ t) * w := hmain
      _ = 3 ^ o * (2 ^ (o + (h + 2 - t)) * 3 ^ (t - o) * w) := by rw [hsp, pow_add]; ring
  · -- post-exit vertices X / 2^l
    have eZ : (2 : ℤ) ^ l * y + 1 = 3 ^ (h + 2) * w := by exact_mod_cast e
    have hcore : ∃ a : ℕ, (3 : ℤ) ^ o * c + d * J = -(d * 2 ^ a) ∧
        (d : ℤ) * 2 ^ a * 3 ^ (h + 2) = 3 ^ o * A := by
      rcases le_or_gt i l with hil | hli
      · obtain ⟨e', rfl⟩ : ∃ e', l = i + e' := ⟨l - i, by omega⟩
        rw [pow_add] at eZ
        have hE1 : (1 : ℤ) ≤ 2 ^ e' := one_le_pow₀ (by norm_num)
        have hEN : 2 ^ e' * 3 ^ i ≤ 3 ^ r := by
          calc 2 ^ e' * 3 ^ i ≤ 3 ^ e' * 3 ^ i :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) e')
            _ = 3 ^ (i + e') := by rw [pow_add]; ring
            _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hl
        have hE : (2 : ℤ) ^ e' * 3 ^ i ≤ 3 ^ r := by exact_mod_cast hEN
        have hDE : (d : ℤ) * (2 ^ e' * 3 ^ i) ≤ d * 3 ^ r := mul_le_mul_of_nonneg_left hE hd0
        have hDE1 : (d : ℤ) * 1 ≤ d * 2 ^ e' := mul_le_mul_of_nonneg_left hE1 hd0
        have hX1 : (3 : ℤ) ^ o * c + d * J ≤ 2 * (d * 3 ^ i) - d := by linarith
        have hX2 : -((d : ℤ) * 3 ^ i) ≤ 3 ^ o * c + d * J := by linarith
        have hY1 := mul_le_mul_of_nonneg_left hX1 (by positivity : (0 : ℤ) ≤ 2 ^ e')
        have hY2 := mul_le_mul_of_nonneg_left hX2 (by positivity : (0 : ℤ) ≤ 2 ^ e')
        have hEq : (w : ℤ) * (d * 3 ^ (h + 2) - 2 ^ e' * 3 ^ o * A) =
            2 ^ e' * (3 ^ o * c + d * J) + d := by
          linear_combination (2 : ℤ) ^ e' * key - (d : ℤ) * eZ
        have eY1 : (2 : ℤ) ^ e' * (2 * ((d : ℤ) * 3 ^ i) - d) =
            2 * ((d : ℤ) * (2 ^ e' * 3 ^ i)) - d * 2 ^ e' := by ring
        have eY2 : (2 : ℤ) ^ e' * (-((d : ℤ) * 3 ^ i)) = -((d : ℤ) * (2 ^ e' * 3 ^ i)) := by ring
        rw [eY1] at hY1
        rw [eY2] at hY2
        obtain ⟨hR, hN⟩ := sep (by linarith) (by linarith) hEq
        have he0 : e' = 0 := by
          by_contra hne
          obtain ⟨e'', rfl⟩ : ∃ e'', e' = e'' + 1 := ⟨e' - 1, by omega⟩
          have h2d : (2 : ℤ) ∣ (d : ℤ) :=
            ⟨2 ^ e'' * (-(3 ^ o * c + d * J)), by linear_combination hR⟩
          have h2dN : 2 ∣ d := by exact_mod_cast h2d
          omega
        subst he0
        refine ⟨0, ?_, ?_⟩
        · linear_combination hR
        · linear_combination hN
      · obtain ⟨e', rfl⟩ : ∃ e', i = l + e' := ⟨i - l, by omega⟩
        rw [pow_add] at key
        have hEQ : (2 : ℤ) ^ e' ≤ 2 ^ (l + e') := pow_le_pow_right₀ (by norm_num) (by omega)
        have hDEQ : (d : ℤ) * 2 ^ e' ≤ d * 2 ^ (l + e') := mul_le_mul_of_nonneg_left hEQ hd0
        have hDE0 : (0 : ℤ) ≤ d * 2 ^ e' := by positivity
        have hEq : (w : ℤ) * (d * 2 ^ e' * 3 ^ (h + 2) - 3 ^ o * A) =
            3 ^ o * c + d * J + d * 2 ^ e' := by
          linear_combination key - ((d : ℤ) * 2 ^ e') * eZ
        obtain ⟨hR, hN⟩ := sep (by linarith) (by linarith) hEq
        exact ⟨e', by linear_combination hR, by linear_combination hN⟩
    obtain ⟨a, hR, hN⟩ := hcore
    have hoE : o ≤ h + 2 := by omega
    have hsplit : (3 : ℤ) ^ (h + 2) = 3 ^ o * 3 ^ (h + 2 - o) := by
      rw [← pow_add]; congr 1; omega
    have h3o : (3 : ℤ) ^ o ≠ 0 := by positivity
    have hA : A = d * 2 ^ a * 3 ^ (h + 2 - o) := by
      apply mul_left_cancel₀ h3o
      linear_combination -hN + ((d : ℤ) * 2 ^ a) * hsplit
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (x : ℤ) - 2 ^ a * 3 ^ (h + 2 - o) * w := ⟨_, rfl⟩
    have hck : c = d * k := by
      rw [hk]
      linear_combination -hgrid - (w : ℤ) * hA
    have hk1 : -1 ≤ k := by
      by_contra hlt
      have h1 : (d : ℤ) * k ≤ d * (-2) := mul_le_mul_of_nonneg_left (by omega) hd0
      linarith
    have hk2 : k ≤ 1 := by
      by_contra hlt
      have h1 : (d : ℤ) * 2 ≤ d * k := mul_le_mul_of_nonneg_left (by omega) hd0
      linarith
    have hR' : (d : ℤ) * (3 ^ o * k + J + 2 ^ a) = 0 := by
      rw [hck] at hR
      linear_combination hR
    have hR'' : (3 : ℤ) ^ o * k + J + 2 ^ a = 0 := by
      rcases mul_eq_zero.mp hR' with h0 | h0
      · linarith
      · exact h0
    have hkm : k = -1 := by
      by_contra hne
      have hk0 : 0 ≤ k := by omega
      have : (0 : ℤ) < 2 ^ a := by positivity
      have : (0 : ℤ) ≤ 3 ^ o * k := mul_nonneg hP.le hk0
      linarith
    have hJE : J + 2 ^ a = 3 ^ o := by
      have : (J : ℤ) + 2 ^ a = 3 ^ o := by rw [hkm] at hR''; linarith
      exact_mod_cast this
    have hx1 : x + 1 = 2 ^ a * 3 ^ (h + 2 - o) * w := by
      have : (x : ℤ) + 1 = 2 ^ a * 3 ^ (h + 2 - o) * w := by
        have := hk; rw [hkm] at this; linarith
      exact_mod_cast this
    refine ⟨a, h + 2 - o, hx1, ?_⟩
    rcases hJeq a hJE with ha | ha
    · right; omega
    · left; omega

end CollatzConjecture.UnequalClockRigidity
