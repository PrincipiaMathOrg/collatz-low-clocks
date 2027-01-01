import Mathlib
import Collatz.Community.Ledger.QuadraticMarkerEffective

/-!
# No integer follows a quadratic-clock drive forever

Infinite forms of `QuadraticMarkerEffective` (landed, check f68f079a).

* `no_orbit`: for `a, b ≥ 1` and `C` odd there is no integer sequence `W` with
  `9^(b+aj) (W j - C) = 8^(b+aj) W (j+1)` for all `j`. This is `abstract_bound`
  (u = 8, v = 9) with `j = n` and `n → ∞`.
* `no_square_marker`, `no_square_marker_suffix`: no integer (of any sign) follows
  Rossi's square-marker word, or any suffix of it, forever.
-/

namespace QuadraticClock

open QuadraticMarkerEffective

lemma S_two (a b m : ℕ) : 2 * S a b m + a * m = 2 * m * b + a * m * m := by
  induction m with
  | zero => simp [S]
  | succ m ih => simp only [S]; nlinarith [ih]

lemma Lx_nn (a b n : ℕ) : Lx a b n n + a * n = n * b + 2 * (a * n * n) := by
  have := Lx_closed a b n n
  nlinarith [this]

/-- **Infinite abstract exclusion.** No integer sequence satisfies the quadratic-clock
recursion `9^(b+aj) (W j - C) = 8^(b+aj) W (j+1)` for every `j`, when `a, b ≥ 1` and
`C` is odd. -/
theorem no_orbit {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℤ} (hC : Odd C) (W : ℕ → ℤ)
    (hW : ∀ j, (9 : ℤ) ^ (b + a * j) * (W j - C) = 8 ^ (b + a * j) * W (j + 1)) :
    False := by
  set M : ℤ := 1 + |W 0| + |C| with hMdef
  have hM1 : 1 ≤ M := by have := abs_nonneg (W 0); have := abs_nonneg C; linarith
  set n : ℕ := M.toNat + 2 with hn
  have hn2 : 2 ≤ n := by omega
  have hMn : M < 2 ^ n := by
    have h1 : M ≤ (M.toNat : ℤ) := Int.self_le_toNat M
    have h2 : (n : ℤ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (M.toNat : ℤ) < n := by rw [hn]; push_cast; linarith
    linarith
  have main := abstract_bound (u := 8) (v := 9) (a := a) (b := b) (W := W) C
    (by decide) (by norm_num) (by norm_num) (by decide)
    (by norm_num [Int.isCoprime_iff_gcd_eq_one]) hC ha hb (J := 3 * n + 1)
    (fun j _ => hW j) n n (by omega)
  rw [← hMdef] at main
  set E1 := Lx a b n n + S a b (n + n) with hE1
  set E2 := S a 0 n + S a b (n + n) with hE2
  have hs1 := S_two a b (n + n)
  have hs0 := S_two a 0 n
  have hl := Lx_nn a b n
  have han : n ≤ a * n := Nat.le_mul_of_pos_left n (by omega)
  have hann : 2 * (a * n) ≤ a * n * n := by nlinarith
  have hexp : 40 * n + 16 * (2 * E2) < 15 * (2 * E1) := by
    rw [hE1, hE2]
    nlinarith
  -- compare 10th powers
  have hL : (0 : ℤ) ≤ 8 ^ E1 := by positivity
  have h10 := pow_le_pow_left₀ hL main 10
  have hlhs : ((8 : ℤ) ^ E1) ^ 10 = 2 ^ (15 * (2 * E1)) := by
    rw [← pow_mul, show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul]; ring_nf
  have hM10 : M ^ 10 ≤ (2 ^ n) ^ 10 := pow_le_pow_left₀ (by linarith) hMn.le 10
  have h9 : ((9 : ℤ) ^ E2) ^ 10 ≤ 2 ^ (16 * (2 * E2)) := by
    calc ((9 : ℤ) ^ E2) ^ 10 = (9 ^ 5) ^ (2 * E2) := by
          rw [← pow_mul, ← pow_mul]; ring_nf
      _ ≤ (2 ^ 16) ^ (2 * E2) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (16 * (2 * E2)) := by rw [← pow_mul]
  have hrhs : (M * 2 ^ (n + 2 * n) * 9 ^ E2) ^ 10 ≤ 2 ^ (40 * n + 16 * (2 * E2)) := by
    rw [mul_pow, mul_pow]
    calc M ^ 10 * (2 ^ (n + 2 * n)) ^ 10 * (9 ^ E2) ^ 10
        ≤ (2 ^ n) ^ 10 * (2 ^ (n + 2 * n)) ^ 10 * 2 ^ (16 * (2 * E2)) := by
          apply mul_le_mul _ h9 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hM10 (by positivity)
      _ = 2 ^ (40 * n + 16 * (2 * E2)) := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hlt : (2 : ℤ) ^ (40 * n + 16 * (2 * E2)) < 2 ^ (15 * (2 * E1)) :=
    pow_lt_pow_right₀ (by norm_num) hexp
  rw [hlhs] at h10
  linarith

/-- The marker recursion `Wq_rec`, needing the block recursion only on `[P j, P (j+1))`. -/
lemma Wq_rec_local (v : ℕ → ℤ) (j : ℕ)
    (hrec : ∀ k, P j ≤ k → k < P (j + 1) → 8 * v (k + 1) = 9 * v k - alfred k) :
    (9 : ℤ) ^ (12 + 8 * j) * (Wq v j - 2465) = 8 ^ (12 + 8 * j) * Wq v (j + 1) := by
  have hPs := P_succ j
  have ystep : ∀ k, P j ≤ k → k < P (j + 1) →
      8 * Y v (k + 1) = 9 * Y v k - 2465 * ((alfred k : ℤ) - bg k) := by
    intro k h1 h2
    unfold Y
    linear_combination 2465 * hrec k h1 h2 - F4_step k
  have r : ∀ m ≤ 8 * j + 11, 8 ^ m * Y v (P j + 1 + m) = 9 ^ m * Y v (P j + 1) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have ih := ih (by omega)
      have hs := ystep (P j + 1 + m) (by omega) (by omega)
      rw [alfred_between j (P j + 1 + m) (by omega) (by omega), sub_self, mul_zero,
        sub_zero] at hs
      rw [show P j + 1 + (m + 1) = P j + 1 + m + 1 by ring, pow_succ, pow_succ]
      linear_combination 8 ^ m * hs + 9 * ih
  have r := r (8 * j + 11) le_rfl
  have s := ystep (P j) le_rfl (by omega)
  rw [(alfred_P j).1, (alfred_P j).2] at s
  unfold Wq
  rw [hPs, show 12 + 8 * j = (8 * j + 11) + 1 by ring, pow_succ, pow_succ]
  linear_combination (-(9 : ℤ) ^ (8 * j + 11) * 9) * s - 72 * r

lemma le_P (m : ℕ) : m ≤ P m := by unfold P; nlinarith

/-- **Block form, every suffix.** No integer sequence (of any sign) satisfies
`8 v(k+1) = 9 v k - alfred (k + k0)` for all `k`. -/
theorem no_square_marker_orbit (v : ℕ → ℤ) (k0 : ℕ)
    (hrec : ∀ k, 8 * v (k + 1) = 9 * v k - alfred (k + k0)) : False := by
  let V : ℕ → ℤ := fun k => v (k - k0)
  have hV : ∀ k, k0 ≤ k → 8 * V (k + 1) = 9 * V k - alfred k := by
    intro k hk
    have := hrec (k - k0)
    simp only [V]
    rw [show k + 1 - k0 = k - k0 + 1 by omega, this, show k - k0 + k0 = k by omega]
  refine no_orbit (a := 8) (b := 12 + 8 * k0) (by norm_num) (by omega) (C := 2465)
    (by decide) (fun j => Wq V (j + k0)) (fun j => ?_)
  have h := Wq_rec_local V (j + k0) (fun k h1 _ => hV k
    (le_trans (le_trans (by omega) (le_P (j + k0))) h1))
  rw [show j + k0 + 1 = j + 1 + k0 by ring, show 12 + 8 * (j + k0) = 12 + 8 * k0 + 8 * j by ring]
    at h
  exact h

/-- **Itinerary form, every suffix.** No integer sequence, odd at the even sites, follows
the square-marker word shifted by `k0` forever: with
`2^(2 - alfred (k+k0)) x(2k+1) = 3 x(2k) + 1` and
`2^(1 + alfred (k+k0)) x(2k+2) = 3 x(2k+1) + 1` for every `k`. No sign condition. -/
theorem no_square_marker_suffix (x : ℕ → ℤ) (k0 : ℕ) (hodd : ∀ k, Odd (x (2 * k)))
    (hstep : ∀ k, 2 ^ (2 - alfred (k + k0)) * x (2 * k + 1) = 3 * x (2 * k) + 1 ∧
      2 ^ (1 + alfred (k + k0)) * x (2 * k + 2) = 3 * x (2 * k + 1) + 1) : False := by
  refine no_square_marker_orbit (fun k => (x (2 * k) + 7) / 2) k0 (fun k => ?_)
  obtain ⟨a1, a2⟩ := hstep k
  obtain ⟨m, hm⟩ := hodd k
  obtain ⟨m', hm'⟩ := hodd (k + 1)
  show 8 * ((x (2 * (k + 1)) + 7) / 2) = 9 * ((x (2 * k) + 7) / 2) - alfred (k + k0)
  rw [show 2 * (k + 1) = 2 * k + 2 by ring] at hm' ⊢
  have hc := alfred_le_one (k + k0)
  rcases Nat.lt_or_ge (alfred (k + k0)) 1 with h | h
  · have h0 : alfred (k + k0) = 0 := by omega
    rw [h0] at a1 a2 ⊢
    norm_num at a1 a2 ⊢
    omega
  · have h1 : alfred (k + k0) = 1 := by omega
    rw [h1] at a1 a2 ⊢
    norm_num at a1 a2 ⊢
    omega

/-- **Statement 1 of part m-de7ee2e55bc2**, exactly as posed. -/
theorem no_square_marker (x : ℕ → ℤ) (_hx0 : 1 ≤ x 0) (hodd : ∀ k, Odd (x (2 * k)))
    (hstep : ∀ k, 2 ^ (2 - alfred k) * x (2 * k + 1) = 3 * x (2 * k) + 1 ∧
      2 ^ (1 + alfred k) * x (2 * k + 2) = 3 * x (2 * k + 1) + 1) : False :=
  no_square_marker_suffix x 0 hodd (by simpa using hstep)


/-! ## Statement 2: periodic background with a fixed change at quadratic dates -/

/-- **Infinite abstract exclusion, any nonzero `C`.** Common twos are removed first:
every late `W j` is divisible by the 2-part of `C`. -/
theorem no_orbit_ne {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {C : ℤ} (hC : C ≠ 0) (W : ℕ → ℤ)
    (hW : ∀ j, (9 : ℤ) ^ (b + a * j) * (W j - C) = 8 ^ (b + a * j) * W (j + 1)) :
    False := by
  obtain ⟨t, m, hm, hCm⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hC)
  obtain ⟨C', hC', hCC⟩ : ∃ C' : ℤ, Odd C' ∧ C = 2 ^ t * C' := by
    rcases Int.natAbs_eq C with h | h
    · refine ⟨m, by exact_mod_cast hm, ?_⟩
      rw [h, hCm]; push_cast; ring
    · refine ⟨-(m : ℤ), by rw [odd_neg]; exact_mod_cast hm, ?_⟩
      rw [h, hCm]; push_cast; ring
  have hcop : IsCoprime (8 : ℤ) 9 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
  have hdiv : ∀ j, t ≤ j → (2 : ℤ) ^ t ∣ W j := by
    intro j hj
    have h1 : (8 : ℤ) ^ (b + a * j) ∣ W j - C := by
      have : (8 : ℤ) ^ (b + a * j) ∣ (W j - C) * 9 ^ (b + a * j) :=
        ⟨W (j + 1), by rw [mul_comm]; exact hW j⟩
      exact (hcop.pow).dvd_of_dvd_mul_right this
    have h2 : (2 : ℤ) ^ t ∣ (8 : ℤ) ^ (b + a * j) := by
      rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_mul]
      exact pow_dvd_pow 2 (by nlinarith)
    have h3 : (2 : ℤ) ^ t ∣ C := ⟨C', hCC⟩
    have := dvd_add (h2.trans h1) h3
    simpa using this
  refine no_orbit (a := a) (b := b + a * t) ha (by omega) hC' (fun k => W (k + t) / 2 ^ t)
    (fun k => ?_)
  have e1 := Int.ediv_mul_cancel (hdiv (k + t) (by omega))
  have e2 := Int.ediv_mul_cancel (hdiv (k + 1 + t) (by omega))
  have h := hW (k + t)
  rw [show b + a * (k + t) = b + a * t + a * k by ring,
    show k + t + 1 = k + 1 + t by ring] at h
  have h2t : (2 : ℤ) ^ t ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ h2t
  have : (2 : ℤ) ^ t * (9 ^ (b + a * t + a * k) * (W (k + t) / 2 ^ t - C')) =
      9 ^ (b + a * t + a * k) * (W (k + t) / 2 ^ t * 2 ^ t - 2 ^ t * C') := by ring
  rw [this, e1, ← hCC, h]
  calc (8 : ℤ) ^ (b + a * t + a * k) * W (k + 1 + t)
      = 8 ^ (b + a * t + a * k) * (W (k + 1 + t) / 2 ^ t * 2 ^ t) := by rw [e2]
    _ = _ := by ring

/-- Weighted window sum `Fw e i k = Σ_{s<k} 8^s 9^(k-1-s) e(i+s)`, by recursion. -/
def Fw (e : ℕ → ℤ) : ℕ → ℕ → ℤ
  | _, 0 => 0
  | i, k + 1 => 9 ^ k * e i + 8 * Fw e (i + 1) k

lemma Fw_succ' (e : ℕ → ℤ) (k : ℕ) : ∀ i, Fw e i (k + 1) = 9 * Fw e i k + 8 ^ k * e (i + k) := by
  induction k with
  | zero => intro i; simp [Fw]
  | succ k ih =>
    intro i
    rw [Fw, ih (i + 1), Fw, show i + 1 + k = i + (k + 1) by ring]
    ring

lemma Fw_period (f : ℕ → ℤ) (p : ℕ) (hf : ∀ i, f (i + p) = f i) (i : ℕ) :
    8 * Fw f (i + 1) p = 9 * Fw f i p - (9 ^ p - 8 ^ p) * f i := by
  have h1 := Fw_succ' f p i
  rw [Fw, hf] at h1
  linear_combination h1

lemma Fw_iter (Y e : ℕ → ℤ) (s : ℕ) : ∀ k, (∀ t < k, 8 * Y (s + t + 1) = 9 * Y (s + t) - e (s + t)) →
    8 ^ k * Y (s + k) = 9 ^ k * Y s - Fw e s k := by
  intro k
  induction k with
  | zero => intro _; simp [Fw]
  | succ k ih =>
    intro h
    have ih := ih (fun t ht => h t (by omega))
    have hk := h k (by omega)
    rw [Fw_succ', show s + (k + 1) = s + k + 1 by ring, pow_succ, pow_succ]
    linear_combination 8 ^ k * hk + 9 * ih

lemma Fw_tail (e : ℕ → ℤ) (s l : ℕ) : ∀ r, (∀ t, l ≤ t → t < l + r → e (s + t) = 0) →
    Fw e s (l + r) = 9 ^ r * Fw e s l := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro h
    rw [show l + (r + 1) = (l + r) + 1 by ring, Fw_succ', ih (fun t h1 h2 => h t h1 (by omega)),
      h (l + r) (by omega) (by omega)]
    ring

lemma Fw_congr (e g : ℕ → ℤ) (s : ℕ) (c : ℤ) : ∀ k, (∀ t < k, e (s + t) = c * g t) →
    Fw e s k = c * Fw g 0 k := by
  intro k
  induction k with
  | zero => intro _; simp [Fw]
  | succ k ih =>
    intro h
    rw [Fw_succ', Fw_succ', ih (fun t ht => h t (by omega)), h k (by omega), zero_add]
    ring

lemma Fw_ne (g : ℕ → ℤ) : ∀ k i, (∀ t < k, g (i + t) = -1 ∨ g (i + t) = 0 ∨ g (i + t) = 1) →
    (∃ t < k, g (i + t) ≠ 0) → Fw g i k ≠ 0 := by
  intro k
  induction k with
  | zero => intro i _ ⟨t, ht, _⟩; omega
  | succ k ih =>
    intro i hval ⟨t, ht, hne⟩
    rw [Fw]
    have hodd : (9 : ℤ) ^ k % 2 = 1 := Int.odd_iff.mp (Odd.pow (by decide))
    rcases hval 0 (by omega) with h | h | h
    · rw [add_zero] at h; rw [h]; omega
    · rw [add_zero] at h
      rw [h, mul_zero, zero_add]
      have ht0 : t ≠ 0 := by rintro rfl; exact hne (by simpa using h)
      have := ih (i + 1) (fun s hs => by
        rw [show i + 1 + s = i + (s + 1) by ring]; exact hval (s + 1) (by omega))
        ⟨t - 1, by omega, by rw [show i + 1 + (t - 1) = i + t by omega]; exact hne⟩
      exact mul_ne_zero (by norm_num) this
    · rw [add_zero] at h; rw [h]; omega

/-- **Statement 2, general form.** Let `f` be a template of period `p ≥ 1`; let marker
positions satisfy `P (j+1) = P j + (b + a j)` with `a ≥ 1`, `l ≤ b`, `b ≥ 1`. Suppose that
from `P 0` on, the drive `d` equals `f` plus the fixed change `g` on `[P j, P j + l)` and
equals `f` on the rest of each gap, and that `F(g,0,l) ≠ 0`. Then no integer sequence
satisfies `8 X(i+1) = 9 X i - d i` for all `i ≥ P 0`. -/
theorem no_paired_core {a b p l : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hlb : l ≤ b) (hp : 1 ≤ p)
    (f d g : ℕ → ℤ) (hf : ∀ i, f (i + p) = f i) (P : ℕ → ℕ)
    (hP : ∀ j, P (j + 1) = P j + (b + a * j))
    (hg : ∀ j, ∀ t < l, d (P j + t) - f (P j + t) = g t)
    (hz : ∀ j, ∀ t, l ≤ t → t < b + a * j → d (P j + t) = f (P j + t))
    (hF : Fw g 0 l ≠ 0) (X : ℕ → ℤ) (hX : ∀ i, P 0 ≤ i → 8 * X (i + 1) = 9 * X i - d i) :
    False := by
  set c : ℤ := 9 ^ p - 8 ^ p with hc
  have hc0 : c ≠ 0 := by
    have : (8 : ℤ) ^ p < 9 ^ p := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    omega
  let Y : ℕ → ℤ := fun i => c * X i - Fw f i p
  have hY : ∀ i, P 0 ≤ i → 8 * Y (i + 1) = 9 * Y i - c * (d i - f i) := by
    intro i hi
    simp only [Y]
    linear_combination c * hX i hi - Fw_period f p hf i
  have hPm : ∀ j, P 0 ≤ P j := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [hP]; omega
  let W : ℕ → ℤ := fun j => 9 ^ l * Y (P j)
  refine no_orbit_ne (a := a) (b := b) ha hb (C := c * Fw g 0 l) (mul_ne_zero hc0 hF) W
    (fun j => ?_)
  obtain ⟨r, hr⟩ : ∃ r, b + a * j = l + r := ⟨b + a * j - l, by omega⟩
  let e : ℕ → ℤ := fun i => c * (d i - f i)
  have hit := Fw_iter Y e (P j) (b + a * j) (fun t _ => hY (P j + t) (le_trans (hPm j) (by omega)))
  have htail := Fw_tail e (P j) l r (fun t h1 h2 => by
    simp only [e]; rw [hz j t h1 (by omega)]; ring)
  have hcg := Fw_congr e g (P j) c l (fun t ht => by simp only [e]; rw [hg j t ht])
  rw [← hP, hr, htail, hcg] at hit
  simp only [W]
  rw [hr, pow_add, pow_add]
  linear_combination (-(9 : ℤ) ^ l) * hit

/-- **Statement 2 of part m-de7ee2e55bc2** (`QuadraticClock.no_paired`, anton n-3023bb8cb1
§2): binary template `f` of period `p ≥ 1`, binary drive `d`, a fixed nonzero change `g`
of length `l ≤ b` at positions with gaps `b + a j`, `a > 0`. No integer sequence with
`8 X(i+1) = 9 X i - d i` and `X 0 ≥ 1` exists. -/
theorem no_paired {a b p l : ℕ} (ha : 0 < a) (hlb : l ≤ b) (hp : 0 < p)
    (f d g : ℕ → ℤ) (hfb : ∀ i, f i = 0 ∨ f i = 1) (hdb : ∀ i, d i = 0 ∨ d i = 1)
    (hf : ∀ i, f (i + p) = f i) (P : ℕ → ℕ) (hP : ∀ j, P (j + 1) = P j + (b + a * j))
    (hg : ∀ j, ∀ t < l, d (P j + t) - f (P j + t) = g t)
    (hz : ∀ j, ∀ t, l ≤ t → t < b + a * j → d (P j + t) = f (P j + t))
    (hgnz : ∃ t < l, g t ≠ 0) (X : ℕ → ℤ) (_hX0 : 1 ≤ X 0)
    (hX : ∀ i, 8 * X (i + 1) = 9 * X i - d i) : False := by
  obtain ⟨t0, ht0, hne⟩ := hgnz
  refine no_paired_core (a := a) (b := b) (p := p) (l := l) ha (by omega) hlb hp f d g hf P hP
    hg hz ?_ X (fun i _ => hX i)
  refine Fw_ne g l 0 (fun t ht => ?_) ⟨t0, ht0, by simpa using hne⟩
  rw [zero_add, ← hg 0 t ht]
  rcases hdb (P 0 + t) with h1 | h1 <;> rcases hfb (P 0 + t) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

end QuadraticClock
