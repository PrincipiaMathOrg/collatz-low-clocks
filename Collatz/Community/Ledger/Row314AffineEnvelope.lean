import Collatz.Community.Ledger.Row314ExternalArm

/-!
# Finite envelope for signed-intercept affine arms (n-a72d191794)

For `D` odd, `a > 0`, `|b| + D ≤ 2^C`, an actual arm `X` with `D·X = a·2^L + b`, a signed
intercept orbit `b_t = F_D^t(b)` avoiding `-D` before `L`, and `(C+4)·2^r ≤ L`:
for every `t ≤ L + r`, `D·(T^t X + 1)·2^r ≤ 3^L·(a + D)`.

* `correspondence`: `D·T^t X = a·2^s·3^(o_t) + b_t` whenever `t + s = L`;
* `even_threshold`: by clock `m_r = (C+1)(2^r-1) ≤ L` at least `r` even inputs occurred
  (odd runs from `b_u` have length `≤ u + C`, `Row314SignedGrowth.run_length`);
* `envelope`: the stated bound.
-/

namespace CollatzConjecture.Row314AffineEnvelope

open Function Row314SignedGrowth

/-- Even inputs among `b_0, …, b_{t-1}`. -/
def evenCount (D b : ℤ) : ℕ → ℕ
  | 0 => 0
  | t+1 => evenCount D b t + if Even ((signedNumeratorStep D)^[t] b) then 1 else 0

/-- Odd inputs among `b_0, …, b_{t-1}`. -/
def oddCount (D b : ℤ) : ℕ → ℕ
  | 0 => 0
  | t+1 => oddCount D b t + if Even ((signedNumeratorStep D)^[t] b) then 0 else 1

theorem count_sum (D b : ℤ) (t : ℕ) : oddCount D b t + evenCount D b t = t := by
  induction t with
  | zero => simp [oddCount, evenCount]
  | succ t ih =>
    by_cases h : Even ((signedNumeratorStep D)^[t] b)
    · simp only [oddCount, evenCount, h, if_true] <;> omega
    · simp only [oddCount, evenCount, h, if_false] <;> omega

theorem evenCount_mono (D b : ℤ) (t k : ℕ) : evenCount D b t ≤ evenCount D b (t+k) := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [evenCount]
    split <;> omega

theorem evenCount_even (D b : ℤ) (t : ℕ) (h : Even ((signedNumeratorStep D)^[t] b)) :
    evenCount D b (t+1) = evenCount D b t + 1 := by
  simp only [evenCount, h, if_true]

/-- No even input in `[u, u+k)` forces an odd run of length `k` from `b_u`. -/
theorem odd_run_of_flat (D b : ℤ) (u k : ℕ) (flat : evenCount D b (u+k) = evenCount D b u) :
    ∀ i < k, Odd ((signedNumeratorStep D)^[i] ((signedNumeratorStep D)^[u] b)) := by
  intro i hi
  rw [← iterate_add_apply]
  by_contra h
  have he : Even ((signedNumeratorStep D)^[i+u] b) := Int.not_odd_iff_even.mp h
  have h1 := evenCount_even D b (i+u) he
  have h2 := evenCount_mono D b u i
  have h3 := evenCount_mono D b (i+u+1) (k-i-1)
  rw [show i+u+1+(k-i-1) = u+k by omega] at h3
  rw [show u+i = i+u by omega] at h2
  omega

/-- The signed numerator stays below `2^(u+C)` in the shifted envelope. -/
theorem numerator_bound (D b : ℤ) (hD : 0 < D) (C : ℕ) (hC : |b| + D ≤ 2^C) (u : ℕ) :
    (2:ℤ)^u * (|(signedNumeratorStep D)^[u] b| + D) ≤ 3^u * 2^C := by
  have h1 := envelope_iter D b hD u
  have h3 : (3:ℤ)^u * (|b| + D) ≤ 3^u * 2^C := mul_le_mul_of_nonneg_left hC (by positivity)
  linarith

theorem numerator_bound' (D b : ℤ) (hD : 0 < D) (C : ℕ) (hC : |b| + D ≤ 2^C) (u : ℕ) :
    |(signedNumeratorStep D)^[u] b| + D ≤ 2^(u+C) := by
  have h1 := numerator_bound D b hD C hC u
  have h2 : (3:ℤ)^u ≤ 2^u * 2^u := by
    calc (3:ℤ)^u ≤ 4^u := by exact_mod_cast Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) u
      _ = 2^u * 2^u := by rw [← mul_pow]; norm_num
  have h4 : (3:ℤ)^u * 2^C ≤ 2^u * 2^u * 2^C := mul_le_mul_of_nonneg_right h2 (by positivity)
  have h5 : (2:ℤ)^u * (|(signedNumeratorStep D)^[u] b| + D) ≤ 2^u * 2^(u+C) := by
    rw [pow_add]; linarith
  exact le_of_mul_le_mul_left h5 (by positivity)

/-- One even input is gained in every window `[u, 2u+C+1)` inside the avoided range. -/
theorem even_gain (D b : ℤ) (hD : Odd D) (hD0 : 0 < D) (C L : ℕ) (hC : |b| + D ≤ 2^C)
    (avoid : ∀ t < L, (signedNumeratorStep D)^[t] b ≠ -D) (u : ℕ) (hu : 2*u + C + 1 ≤ L) :
    evenCount D b u + 1 ≤ evenCount D b (2*u+C+1) := by
  by_contra hlt
  have hm := evenCount_mono D b u (u+C+1)
  rw [show u+(u+C+1) = 2*u+C+1 by omega] at hm
  have flat : evenCount D b (u+(u+C+1)) = evenCount D b u := by
    rw [show u+(u+C+1) = 2*u+C+1 by omega]; omega
  have run := odd_run_of_flat D b u (u+C+1) flat
  have hne : (signedNumeratorStep D)^[u] b + D ≠ 0 := by
    have := avoid u (by omega); omega
  have hk := run_length hD hD0 run hne (numerator_bound' D b hD0 C hC u)
  omega

/-- The thresholds `m_0 = 0`, `m_{r+1} = 2 m_r + C + 1`, i.e. `m_r = (C+1)(2^r - 1)`. -/
def threshold (C : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => 2 * threshold C r + C + 1

theorem threshold_eq (C r : ℕ) : threshold C r + C + 1 = (C+1) * 2^r := by
  induction r with
  | zero => simp [threshold]
  | succ r ih => simp only [threshold, pow_succ]; nlinarith [ih]

theorem even_threshold (D b : ℤ) (hD : Odd D) (hD0 : 0 < D) (C L : ℕ) (hC : |b| + D ≤ 2^C)
    (avoid : ∀ t < L, (signedNumeratorStep D)^[t] b ≠ -D) :
    ∀ r, threshold C r ≤ L → r ≤ evenCount D b (threshold C r)
  | 0, _ => Nat.zero_le _
  | r+1, h => by
    have h' : 2 * threshold C r + C + 1 ≤ L := by simp only [threshold] at h; exact h
    have ih := even_threshold D b hD hD0 C L hC avoid r (by omega)
    have g := even_gain D b hD hD0 C L hC avoid (threshold C r) h'
    simp only [threshold]
    omega

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

theorem step_even (x : ℕ) (h : x % 2 = 0) : 2 * shortcutStep x = x := by
  rw [step_def, if_pos (Nat.even_iff.mpr h)]; omega

theorem step_odd (x : ℕ) (h : x % 2 = 1) : 2 * shortcutStep x = 3 * x + 1 := by
  rw [step_def, if_neg (by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact h)]; omega

theorem num_even (D z : ℤ) (h : Even z) : 2 * signedNumeratorStep D z = z := by
  unfold signedNumeratorStep
  rw [if_pos h]
  obtain ⟨k, hk⟩ := h
  omega

theorem num_odd (D z : ℤ) (hD : Odd D) (h : Odd z) :
    2 * signedNumeratorStep D z = 3 * z + D := by
  have := odd_step D z hD h
  linarith

/-- The actual arm follows the signed intercept word through clock `L`. -/
theorem correspondence (a D : ℕ) (b : ℤ) (hD : Odd D) (X L : ℕ)
    (hX : (D:ℤ) * X = a * 2^L + b) :
    ∀ t s, t + s = L → (D:ℤ) * (shortcutStep^[t] X : ℕ) =
      a * 2^s * 3^(oddCount D b t) + (signedNumeratorStep D)^[t] b
  | 0, s, h => by simp only [Nat.zero_add] at h; subst h; simp [oddCount, hX]
  | t+1, s, h => by
    have ih := correspondence a D b hD X L hX t (s+1) (by omega)
    have hDz : Odd (D:ℤ) := (Int.odd_coe_nat D).mpr hD
    set x := shortcutStep^[t] X with hx
    set z := (signedNumeratorStep (D:ℤ))^[t] b with hz
    have shape : (D:ℤ) * x = 2 * (a * 2^s * 3^(oddCount D b t)) + z := by rw [ih]; ring
    rw [iterate_succ_apply', iterate_succ_apply', ← hx, ← hz]
    by_cases hpar : Even z
    · have hDx : Even ((D:ℤ) * x) := by rw [shape]; exact (even_two_mul _).add hpar
      have hxe : Even (x:ℤ) := by
        rcases Int.even_mul.mp hDx with hd | hd
        · exact absurd hd (Int.not_even_iff_odd.mpr hDz)
        · exact hd
      have hx2 : x % 2 = 0 := Nat.even_iff.mp ((Int.even_coe_nat x).mp hxe)
      have s1 : ((2 * shortcutStep x : ℕ) : ℤ) = x := by rw [step_even x hx2]
      push_cast at s1
      have s2 := num_even (D:ℤ) z hpar
      have hc : oddCount D b (t+1) = oddCount D b t := by
        simp only [oddCount, ← hz, hpar, if_true] <;> omega
      rw [hc]
      have key : 2 * ((D:ℤ) * (shortcutStep x : ℕ)) =
          2 * (a * 2^s * 3^(oddCount D b t) + signedNumeratorStep D z) := by
        linear_combination (D:ℤ) * s1 + shape - s2
      exact mul_left_cancel₀ two_ne_zero key
    · have hpo : Odd z := Int.not_even_iff_odd.mp hpar
      have hDx : Odd ((D:ℤ) * x) := by rw [shape]; exact (even_two_mul _).add_odd hpo
      have hxo : Odd (x:ℤ) := (Int.odd_mul.mp hDx).2
      have hx2 : x % 2 = 1 := Nat.odd_iff.mp ((Int.odd_coe_nat x).mp hxo)
      have s1 : ((2 * shortcutStep x : ℕ) : ℤ) = ((3 * x + 1 : ℕ) : ℤ) := by
        rw [step_odd x hx2]
      push_cast at s1
      have s2 := num_odd (D:ℤ) z hDz hpo
      have hc : oddCount D b (t+1) = oddCount D b t + 1 := by
        simp only [oddCount, ← hz, hpar, if_false] <;> omega
      rw [hc, pow_succ]
      have key : 2 * ((D:ℤ) * (shortcutStep x : ℕ)) =
          2 * (a * 2^s * (3^(oddCount D b t) * 3) + signedNumeratorStep D z) := by
        linear_combination (D:ℤ) * s1 + 3 * shape - s2
      exact mul_left_cancel₀ two_ne_zero key

theorem lt_two_pow' (r : ℕ) : r < 2^r := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; omega

theorem two_three (r s : ℕ) (h : 3*r ≤ s) : 2^r * 2^s ≤ 3^s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← pow_add, show r + (3*r+m) = 4*r+m by ring, pow_add, pow_add, pow_mul, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) r) (Nat.pow_le_pow_left (by norm_num) m)

/-- The finite envelope through clock `L + r`. -/
theorem envelope (a D C L r : ℕ) (b : ℤ) (X : ℕ) (hD : Odd D) (ha : 0 < a)
    (hC : |b| + (D:ℤ) ≤ 2^C) (hX : (D:ℤ) * X = a * 2^L + b)
    (avoid : ∀ t < L, (signedNumeratorStep D)^[t] b ≠ -(D:ℤ)) (hL : (C+4) * 2^r ≤ L) :
    ∀ t ≤ L + r, D * (shortcutStep^[t] X + 1) * 2^r ≤ 3^L * (a + D) := by
  intro t ht
  have hDpos : 0 < D := hD.pos
  have hDz : Odd (D:ℤ) := (Int.odd_coe_nat D).mpr hD
  have hD0 : (0:ℤ) < D := by exact_mod_cast hDpos
  have hr := lt_two_pow' r
  have p1 : 1 ≤ 2^r := Nat.one_le_two_pow
  have hCr : C ≤ C * 2^r := Nat.le_mul_of_pos_right C p1
  have hexp : (C+4) * 2^r = C * 2^r + 4 * 2^r := by ring
  have hthr := threshold_eq C r
  have hthrL : threshold C r + 3*r ≤ L := by nlinarith
  have hCL : C + 2*r ≤ L := by nlinarith
  have er := even_threshold (D:ℤ) b hDz hD0 C L hC avoid r (by omega)
  have cs := count_sum (D:ℤ) b
  by_cases early : t ≤ L
  · obtain ⟨s, hs⟩ : ∃ s, t + s = L := ⟨L - t, by omega⟩
    have corr := correspondence a D b hD X L hX t s hs
    set o := oddCount D b t with ho_def
    set e := evenCount D b t with he_def
    have hoe : o + e = t := cs t
    -- Part A: 2^r 2^s 3^o ≤ 3^L
    have partA : 2^r * 2^s * 3^o ≤ 3^L := by
      by_cases he : r ≤ e
      · have q1 : 2^r ≤ 3^e := (Nat.pow_le_pow_left (by norm_num) r).trans
          (Nat.pow_le_pow_right (by norm_num) he)
        have q2 : 2^s ≤ 3^s := Nat.pow_le_pow_left (by norm_num) s
        calc 2^r * 2^s * 3^o ≤ 3^e * 3^s * 3^o := Nat.mul_le_mul (Nat.mul_le_mul q1 q2) le_rfl
          _ = 3^L := by rw [← hs, ← hoe]; ring
      · have tlt : t < threshold C r := by
          by_contra hge
          have m2 := evenCount_mono D b (threshold C r) (t - threshold C r)
          rw [show threshold C r + (t - threshold C r) = t by omega] at m2
          omega
        have q := two_three r s (by omega)
        calc 2^r * 2^s * 3^o ≤ 3^s * 3^o := Nat.mul_le_mul q le_rfl
          _ ≤ 3^s * 3^o * 3^e := Nat.le_mul_of_pos_right _ (by positivity)
          _ = 3^L := by rw [← hs, ← hoe]; ring
    -- Part B: 2^r (b_t + D) ≤ 3^L D
    have nb := numerator_bound (D:ℤ) b hD0 C hC t
    have keyN : 2^r * 2^C * 3^t ≤ 2^t * 3^L := by
      have q1 : 2^r * 2^C ≤ 2^t * 2^s := by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have q2 : 2^s ≤ 3^s := Nat.pow_le_pow_left (by norm_num) s
      calc 2^r * 2^C * 3^t ≤ 2^t * 2^s * 3^t := Nat.mul_le_mul q1 le_rfl
        _ ≤ 2^t * 3^s * 3^t := Nat.mul_le_mul (Nat.mul_le_mul le_rfl q2) le_rfl
        _ = 2^t * 3^L := by rw [← hs, pow_add]; ring
    have keyZ : (2:ℤ)^r * 2^C * 3^t ≤ 2^t * 3^L := by exact_mod_cast keyN
    have absb := le_abs_self ((signedNumeratorStep (D:ℤ))^[t] b)
    have partB : (2:ℤ)^r * ((signedNumeratorStep (D:ℤ))^[t] b + D) ≤ 3^L * D := by
      have h1 : (2:ℤ)^t * ((2:ℤ)^r * ((signedNumeratorStep (D:ℤ))^[t] b + D)) ≤
          (2:ℤ)^t * (3^L * D) := by
        have u1 : (2:ℤ)^t * ((2:ℤ)^r * ((signedNumeratorStep (D:ℤ))^[t] b + D)) ≤
            2^r * ((2:ℤ)^t * (|(signedNumeratorStep (D:ℤ))^[t] b| + D)) := by
          have : (2:ℤ)^t * 2^r * ((signedNumeratorStep (D:ℤ))^[t] b + D) ≤
              (2:ℤ)^t * 2^r * (|(signedNumeratorStep (D:ℤ))^[t] b| + D) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have u2 : (2:ℤ)^r * ((2:ℤ)^t * (|(signedNumeratorStep (D:ℤ))^[t] b| + D)) ≤
            2^r * (3^t * 2^C) := mul_le_mul_of_nonneg_left nb (by positivity)
        have u3 : (2:ℤ)^t * 3^L * 1 ≤ 2^t * 3^L * D :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    have partAZ : (2:ℤ)^r * 2^s * 3^o ≤ 3^L := by exact_mod_cast partA
    have partAa : (a:ℤ) * ((2:ℤ)^r * 2^s * 3^o) ≤ a * 3^L :=
      mul_le_mul_of_nonneg_left partAZ (by positivity)
    have goalZ : (D:ℤ) * ((shortcutStep^[t] X : ℕ) + 1) * 2^r ≤ 3^L * (a + D) := by
      have ex : (D:ℤ) * ((shortcutStep^[t] X : ℕ) + 1) * 2^r =
          a * (2^r * 2^s * 3^o) + 2^r * ((signedNumeratorStep (D:ℤ))^[t] b + D) := by
        rw [show (D:ℤ) * ((shortcutStep^[t] X : ℕ) + 1) * 2^r =
          ((D:ℤ) * (shortcutStep^[t] X : ℕ) + D) * 2^r by ring, corr]
        ring
      rw [ex]; linarith
    exact_mod_cast goalZ
  · -- late clocks: L < t ≤ L + r
    obtain ⟨j, rfl⟩ : ∃ j, t = j + L := ⟨t - L, by omega⟩
    have hj : j ≤ r := by omega
    have corr := correspondence a D b hD X L hX L 0 (by omega)
    have eL : r ≤ evenCount D b L := by
      have := evenCount_mono D b (threshold C r) (L - threshold C r)
      rw [show threshold C r + (L - threshold C r) = L by omega] at this
      omega
    have grow := iter_growth (shortcutStep^[L] X) j
    rw [← iterate_add_apply] at grow
    have hoe := cs L
    set o := oddCount D b L with ho_def
    set e := evenCount D b L with he_def
    set xL := shortcutStep^[L] X with hxL
    set xt := shortcutStep^[j + L] X
    -- bound: 3^j 2^r D (xL + 1) ≤ 2^j 3^L (a + D)
    have aN : 3^o * 3^j * 2^r ≤ 2^j * 3^L := by
      obtain ⟨q, hq⟩ : ∃ q, r = j + q := ⟨r - j, by omega⟩
      have q1 : 2^q ≤ 3^q := Nat.pow_le_pow_left (by norm_num) q
      have q2 : 3^r ≤ 3^e := Nat.pow_le_pow_right (by norm_num) eL
      calc 3^o * 3^j * 2^r = 3^o * 3^j * 2^j * 2^q := by rw [hq, pow_add]; ring
        _ ≤ 3^o * 3^j * 2^j * 3^q := Nat.mul_le_mul le_rfl q1
        _ = 2^j * (3^o * 3^r) := by rw [hq, pow_add]; ring
        _ ≤ 2^j * (3^o * 3^e) := Nat.mul_le_mul le_rfl (Nat.mul_le_mul le_rfl q2)
        _ = 2^j * 3^L := by rw [← pow_add, hoe]
    have bN : 2^C * 3^j * 2^r ≤ 2^L * 2^j := by
      have q1 : 3^j ≤ 2^j * 2^j := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) j
      have q2 : 2^C * 2^j * 2^j * 2^r ≤ 2^L * 2^j := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 2^C * 3^j * 2^r ≤ 2^C * (2^j * 2^j) * 2^r := Nat.mul_le_mul (Nat.mul_le_mul le_rfl q1) le_rfl
        _ = 2^C * 2^j * 2^j * 2^r := by ring
        _ ≤ 2^L * 2^j := q2
    have aZ : (3:ℤ)^o * 3^j * 2^r ≤ 2^j * 3^L := by exact_mod_cast aN
    have bZ : (2:ℤ)^C * 3^j * 2^r ≤ 2^L * 2^j := by exact_mod_cast bN
    have nb := numerator_bound (D:ℤ) b hD0 C hC L
    have absb := le_abs_self ((signedNumeratorStep (D:ℤ))^[L] b)
    -- b-part: 3^j 2^r (b_L + D) ≤ 2^j 3^L D
    have bpart : (3:ℤ)^j * 2^r * ((signedNumeratorStep (D:ℤ))^[L] b + D) ≤ 2^j * 3^L * D := by
      have h1 : (2:ℤ)^L * ((3:ℤ)^j * 2^r * ((signedNumeratorStep (D:ℤ))^[L] b + D)) ≤
          (2:ℤ)^L * (2^j * 3^L * D) := by
        have u1 : (2:ℤ)^L * ((3:ℤ)^j * 2^r * ((signedNumeratorStep (D:ℤ))^[L] b + D)) ≤
            (3:ℤ)^j * 2^r * ((2:ℤ)^L * (|(signedNumeratorStep (D:ℤ))^[L] b| + D)) := by
          have : (3:ℤ)^j * 2^r * 2^L * ((signedNumeratorStep (D:ℤ))^[L] b + D) ≤
              (3:ℤ)^j * 2^r * 2^L * (|(signedNumeratorStep (D:ℤ))^[L] b| + D) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
        have u2 : (3:ℤ)^j * 2^r * ((2:ℤ)^L * (|(signedNumeratorStep (D:ℤ))^[L] b| + D)) ≤
            (3:ℤ)^j * 2^r * (3^L * 2^C) := mul_le_mul_of_nonneg_left nb (by positivity)
        have u3 : (3:ℤ)^L * ((2:ℤ)^C * 3^j * 2^r) ≤ 3^L * (2^L * 2^j) :=
          mul_le_mul_of_nonneg_left bZ (by positivity)
        have u4 : (2:ℤ)^L * 2^j * 3^L * 1 ≤ 2^L * 2^j * 3^L * D :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      exact le_of_mul_le_mul_left h1 (by positivity)
    have apart : (a:ℤ) * ((3:ℤ)^o * 3^j * 2^r) ≤ a * (2^j * 3^L) :=
      mul_le_mul_of_nonneg_left aZ (by positivity)
    have corr' : (D:ℤ) * (xL : ℕ) = a * 3^o + (signedNumeratorStep (D:ℤ))^[L] b := by
      rw [corr]; ring
    have growZ : (2:ℤ)^j * ((xt : ℕ) + 1) ≤ 3^j * ((xL : ℕ) + 1) := by exact_mod_cast grow
    have main : (2:ℤ)^j * ((D:ℤ) * ((xt : ℕ) + 1) * 2^r) ≤ 2^j * (3^L * (a + D)) := by
      have g1 : (D:ℤ) * 2^r * ((2:ℤ)^j * ((xt : ℕ) + 1)) ≤ (D:ℤ) * 2^r * (3^j * ((xL : ℕ) + 1)) :=
        mul_le_mul_of_nonneg_left growZ (by positivity)
      have ex : (D:ℤ) * 2^r * (3^j * ((xL : ℕ) + 1)) =
          a * ((3:ℤ)^o * 3^j * 2^r) + (3:ℤ)^j * 2^r * ((signedNumeratorStep (D:ℤ))^[L] b + D) := by
        rw [show (D:ℤ) * 2^r * (3^j * ((xL : ℕ) + 1)) =
          ((D:ℤ) * (xL : ℕ) + D) * 3^j * 2^r by ring, corr']
        ring
      linarith
    have goalZ : (D:ℤ) * ((xt : ℕ) + 1) * 2^r ≤ 3^L * (a + D) :=
      le_of_mul_le_mul_left main (by positivity)
    exact_mod_cast goalZ

#print axioms correspondence
#print axioms even_threshold
#print axioms envelope

end CollatzConjecture.Row314AffineEnvelope
