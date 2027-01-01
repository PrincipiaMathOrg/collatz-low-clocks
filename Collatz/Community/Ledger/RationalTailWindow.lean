import Mathlib

/-!
# Rational tail window: the signed opening and Theorem RS(a) (rat-tail.md, critic-461)

Generalised map `S p q z = z/2` (z even), `(p z + q)/2` (z odd) on `ℤ`, with `p, q` odd.
For `p = 3` this is the `3x+q` map; the rational map `T` on `ℤ₍₂₎ ∩ (1/q)ℤ` is conjugate to it
via `z ↦ z/q`, so a rational of odd denominator `q` with numerator `z` is tracked by `z`.

* `window`: **signed opening (Lemma W)**. For `k = 2^m u` (so `v₂(k) ≥ m`) and `n ≤ m`,
  `S^[n] (a - 2^m u) = S^[n] a - 2^(m-n) · u · p^(J n)`, `J n` = number of odd steps of `a`
  among the first `n`. In rational terms `-δ_n = T^n(-δ₀)` with `δ₀ = K - x`.
* `window_parity`: for `n < m` the parity words of `a` and `a - 2^m u` agree.
* `window_sharp`: if `u` is odd, at `n = m` the parities differ (window is exactly `v₂ K` bits).
* `exit_not_mem`, `exit_gap`: **Theorem RS(a), abstract form**. If every `c` of a set `C` has
  its orbit from `-c` reach `≥ -q` within `N ≤ m` steps, and the lower telescope `δ_n > 1`
  holds on the window (hypothesis), then `k - a ∉ C`; with `C` = residues in `(q, q 2^R)`
  prime to `q`, this gives `k - a ≥ q 2^R` (property P, scaled by `q`).
* `cert_q5_R6`: finite certificate (kernel `decide`): for `p = 3`, `q = 5`, every
  `c ∈ (5, 320)` prime to `5` exits within 73 steps; `rs_a_q5_R6` is the resulting P.
  Also `q₀ = 7, 13` at `R = 6` and `q₀ = 5` at `R = 8` (`rs_a_q5_R8`).
* `Tq`, `S_conj`, `S_iterate_conj`: the rational map `T` on `ℚ` (parity of an odd-denominator
  rational = parity of its numerator) is conjugate to `S 3 q` on numerators over a fixed odd `q`;
  `window_rat` is Lemma W in rational form.
-/

namespace RationalTailWindow

/-- The `p x + q` map on `ℤ`: `z/2` on even `z`, `(p z + q)/2` on odd `z`. -/
def S (p q z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (p * z + q) / 2

/-- Number of odd steps among the first `n` iterates of `a` under `S p q`. -/
def J (p q a : ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => J p q a n + if (S p q)^[n] a % 2 = 0 then 0 else 1

lemma emod_two_cases (z : ℤ) : z % 2 = 0 ∨ z % 2 = 1 := Int.emod_two_eq_zero_or_one z

/-- One step: subtracting an even number `2w` commutes with `S` up to the branch factor. -/
lemma step (p q : ℤ) (hp : Odd p) (hq : Odd q) (b w : ℤ) :
    S p q (b - 2 * w) = S p q b - w * (if b % 2 = 0 then 1 else p) ∧
      (b - 2 * w) % 2 = b % 2 := by
  have hpar : (b - 2 * w) % 2 = b % 2 := by omega
  refine ⟨?_, hpar⟩
  unfold S
  rw [hpar]
  rcases emod_two_cases b with hb | hb
  · simp only [hb, ite_true]
    omega
  · simp only [hb, show (1 : ℤ) ≠ 0 by norm_num, ite_false]
    have hs : (p * b + q) % 2 = 0 := by
      have hbo : Odd b := Int.odd_iff.mpr hb
      exact Int.even_iff.mp ((hp.mul hbo).add_odd hq)
    rw [show p * (b - 2 * w) + q = (p * b + q) - 2 * (w * p) by ring]
    generalize p * b + q = s at hs ⊢
    generalize w * p = t
    omega

/-- **Lemma W (signed opening).** For `n ≤ m`,
`S^[n] (a - 2^m u) = S^[n] a - 2^(m-n) u p^(J n)`. -/
theorem window (p q : ℤ) (hp : Odd p) (hq : Odd q) (a u : ℤ) (m : ℕ) :
    ∀ n, n ≤ m → (S p q)^[n] (a - 2 ^ m * u) =
      (S p q)^[n] a - 2 ^ (m - n) * u * p ^ (J p q a n) := by
  intro n
  induction n with
  | zero => intro _; simp [J]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih']
    set b := (S p q)^[n] a
    have hm : m - n = (m - (n + 1)) + 1 := by omega
    have h2 : 2 ^ (m - n) * u * p ^ (J p q a n) =
        2 * (2 ^ (m - (n + 1)) * u * p ^ (J p q a n)) := by rw [hm, pow_succ]; ring
    rw [h2, (step p q hp hq b _).1]
    simp only [J]
    rcases emod_two_cases b with hb | hb
    · simp only [b] at hb; simp only [b, hb, ite_true, add_zero]; ring
    · simp only [b] at hb
      simp only [b, hb, show (1 : ℤ) ≠ 0 by norm_num, ite_false, pow_succ]; ring

/-- Parity words agree on the window `n < m`. -/
theorem window_parity (p q : ℤ) (hp : Odd p) (hq : Odd q) (a u : ℤ) (m n : ℕ) (hn : n < m) :
    (S p q)^[n] (a - 2 ^ m * u) % 2 = (S p q)^[n] a % 2 := by
  rw [window p q hp hq a u m n hn.le]
  have : (2 : ℤ) ^ (m - n) = 2 * 2 ^ (m - n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this, show (2 : ℤ) * 2 ^ (m - n - 1) * u * p ^ (J p q a n) =
    2 * (2 ^ (m - n - 1) * u * p ^ (J p q a n)) by ring]
  omega

/-- Sharpness: if `u` is odd (so `v₂(2^m u) = m` exactly), the parities differ at `n = m`. -/
theorem window_sharp (p q : ℤ) (hp : Odd p) (hq : Odd q) (a u : ℤ) (m : ℕ) (hu : Odd u) :
    (S p q)^[m] (a - 2 ^ m * u) % 2 ≠ (S p q)^[m] a % 2 := by
  rw [window p q hp hq a u m m le_rfl, Nat.sub_self, pow_zero, one_mul]
  have ho : Odd (u * p ^ (J p q a m)) := hu.mul (hp.pow)
  obtain ⟨t, ht⟩ := ho
  rw [ht]
  omega

/-- **Exit implication (abstract RS(a)).** Scaled variables: visitor numerator `a`, price
numerator `k = 2^m u`; `hTel` is the lower telescope `δ_n > 1` on the window
(`q δ_n = 2^(m-n) u p^(J n) - S^[n] a`), assumed, not proved here. If every `c ∈ C` exits
(`-q ≤ S^[n] (-c)` for some `n ≤ N`) and `N ≤ m`, then `k - a ∉ C`. -/
theorem exit_not_mem (p q : ℤ) (hp : Odd p) (hq : Odd q) (a u : ℤ) (m N : ℕ) (hN : N ≤ m)
    (hTel : ∀ n, n ≤ m → q < 2 ^ (m - n) * u * p ^ (J p q a n) - (S p q)^[n] a)
    (C : Set ℤ) (hC : ∀ c ∈ C, ∃ n, n ≤ N ∧ -q ≤ (S p q)^[n] (-c)) :
    2 ^ m * u - a ∉ C := by
  intro hmem
  obtain ⟨n, hnN, hex⟩ := hC _ hmem
  rw [neg_sub, window p q hp hq a u m n (hnN.trans hN)] at hex
  have := hTel n (hnN.trans hN)
  linarith

/-- **Property P (Theorem RS(a), abstract).** If every `c ∈ (q, q 2^R)` prime to `q` exits
within `N ≤ m` steps, the lower telescope holds on the window, and `k - a` is prime to `q`,
then `k - a ≥ q 2^R` (i.e. `K - x ≥ 2^R`). -/
theorem exit_gap (p q : ℤ) (hp : Odd p) (hq : Odd q) (a u : ℤ) (m N R : ℕ) (hN : N ≤ m)
    (hTel : ∀ n, n ≤ m → q < 2 ^ (m - n) * u * p ^ (J p q a n) - (S p q)^[n] a)
    (hC : ∀ c : ℤ, q < c → c < q * 2 ^ R → Int.gcd c q = 1 →
      ∃ n, n ≤ N ∧ -q ≤ (S p q)^[n] (-c))
    (hcop : Int.gcd (2 ^ m * u - a) q = 1) :
    q * 2 ^ R ≤ 2 ^ m * u - a := by
  have h0 := hTel 0 (Nat.zero_le _)
  simp only [Nat.sub_zero, J, pow_zero, mul_one, Function.iterate_zero, id] at h0
  by_contra hlt
  push Not at hlt
  exact exit_not_mem p q hp hq a u m N hN hTel {c | q < c ∧ c < q * 2 ^ R ∧ Int.gcd c q = 1}
    (fun c ⟨h1, h2, h3⟩ => hC c h1 h2 h3) ⟨h0, hlt, hcop⟩

/-! ### Conjugation with the rational map `T` -/

/-- The map `T` on rationals: `x/2` if the numerator of `x` is even, `(3x+1)/2` otherwise.
On rationals with odd denominator this is the 2-adic parity. -/
def Tq (x : ℚ) : ℚ := if x.num % 2 = 0 then x / 2 else (3 * x + 1) / 2

lemma ne_zero_of_odd {q : ℤ} (hq : Odd q) : q ≠ 0 := by
  rintro rfl; obtain ⟨a, ha⟩ := hq; omega

lemma num_parity (z q : ℤ) (hq : Odd q) : ((z : ℚ) / q).num % 2 = z % 2 := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast ne_zero_of_odd hq
  set x : ℚ := (z : ℚ) / q
  have hx : (x.num : ℚ) * q = z * x.den := by
    have h1 : (x.num : ℚ) = x * x.den := (Rat.mul_den_eq_num x).symm
    rw [h1]; simp only [x]; field_simp
  have hx' : x.num * q = z * (x.den : ℤ) := by exact_mod_cast hx
  have hden : (x.den : ℤ) ∣ q := by
    have := Rat.den_dvd z q
    rwa [Rat.divInt_eq_div] at this
  have hdo : Odd (x.den : ℤ) := by
    rcases Int.even_or_odd (x.den : ℤ) with h | h
    · have h2 : (2 : ℤ) ∣ q := (even_iff_two_dvd.mp h).trans hden
      obtain ⟨a, ha⟩ := hq; omega
    · exact h
  obtain ⟨a, ha⟩ := hq
  obtain ⟨b, hb⟩ := hdo
  rw [ha, hb] at hx'
  have : (x.num * (2 * a + 1)) % 2 = (z * (2 * b + 1)) % 2 := by rw [hx']
  rw [Int.mul_emod, Int.mul_emod z] at this
  have e1 : (2 * a + 1) % 2 = 1 := by omega
  have e2 : (2 * b + 1) % 2 = 1 := by omega
  rw [e1, e2, mul_one, mul_one, Int.emod_emod_of_dvd _ (dvd_refl 2),
    Int.emod_emod_of_dvd _ (dvd_refl 2)] at this
  exact this

/-- `T (z/q) = S 3 q z / q` for odd `q`. -/
theorem S_conj (q : ℤ) (hq : Odd q) (z : ℤ) : Tq ((z : ℚ) / q) = (S 3 q z : ℚ) / q := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast ne_zero_of_odd hq
  unfold Tq S
  rw [num_parity z q hq]
  rcases emod_two_cases z with hz | hz
  · simp only [hz, ite_true]
    have : ((z / 2 : ℤ) : ℚ) = (z : ℚ) / 2 := by
      rw [Int.cast_div (Int.dvd_of_emod_eq_zero hz) (by norm_num)]; norm_num
    rw [this]; ring
  · simp only [hz, show (1 : ℤ) ≠ 0 by norm_num, ite_false]
    have hs : (2 : ℤ) ∣ 3 * z + q := by
      have hzo : Odd z := Int.odd_iff.mpr hz
      exact even_iff_two_dvd.mp (Odd.mul (⟨1, by norm_num⟩ : Odd (3 : ℤ)) hzo
        |>.add_odd hq)
    rw [Int.cast_div hs (by norm_num)]
    push_cast
    field_simp

/-- Iterated conjugation: `T^n (z/q) = S^[n] z / q`. -/
theorem S_iterate_conj (q : ℤ) (hq : Odd q) (z : ℤ) (n : ℕ) :
    Tq^[n] ((z : ℚ) / q) = ((S 3 q)^[n] z : ℚ) / q := by
  induction n generalizing z with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, S_conj q hq, ih]

/-- **Lemma W in rational form** (denominator `q` odd): with `x = a/q` and `K = 2^m u / q`,
`T^n (x - K) = (S^[n] a - 2^(m-n) u 3^(J n)) / q = x_n - ξ_n = -δ_n` for `n ≤ m`. -/
theorem window_rat (q : ℤ) (hq : Odd q) (a u : ℤ) (m n : ℕ) (hn : n ≤ m) :
    Tq^[n] (((a - 2 ^ m * u : ℤ) : ℚ) / q) =
      (((S 3 q)^[n] a - 2 ^ (m - n) * u * 3 ^ (J 3 q a n) : ℤ) : ℚ) / q := by
  rw [S_iterate_conj q hq, window 3 q ⟨1, by norm_num⟩ hq a u m n hn]

/-! ### Finite certificate -/

/-- `exitsBy p q N z`: the orbit of `z` reaches `≥ -q` within `N` steps. -/
def exitsBy (p q : ℤ) : ℕ → ℤ → Bool
  | 0, z => decide (-q ≤ z)
  | f + 1, z => decide (-q ≤ z) || exitsBy p q f (S p q z)

lemma exitsBy_sound (p q : ℤ) : ∀ (N : ℕ) (z : ℤ), exitsBy p q N z = true →
    ∃ n, n ≤ N ∧ -q ≤ (S p q)^[n] z
  | 0, z, h => ⟨0, le_rfl, by simpa [exitsBy] using h⟩
  | f + 1, z, h => by
    simp only [exitsBy, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_le _, h⟩
    · obtain ⟨n, hn, hz⟩ := exitsBy_sound p q f _ h
      exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

/-- Checker: every `c ∈ (q, q 2^R)` with `gcd(c, q) = 1` exits within `N` steps. -/
def certOK (p q : ℤ) (N R : ℕ) : Bool :=
  (List.range (q.toNat * 2 ^ R)).all fun c =>
    !(decide (q < (c : ℤ)) && Int.gcd (c : ℤ) q == 1) || exitsBy p q N (-(c : ℤ))

lemma certOK_sound (p q : ℤ) (N R : ℕ) (hq : 0 ≤ q) (h : certOK p q N R = true) :
    ∀ c : ℤ, q < c → c < q * 2 ^ R → Int.gcd c q = 1 →
      ∃ n, n ≤ N ∧ -q ≤ (S p q)^[n] (-c) := by
  intro c h1 h2 h3
  unfold certOK at h
  rw [List.all_eq_true] at h
  have hc0 : 0 ≤ c := by linarith
  have hmem : c.toNat ∈ List.range (q.toNat * 2 ^ R) := by
    rw [List.mem_range]
    have : (c.toNat : ℤ) < (q.toNat : ℤ) * 2 ^ R := by
      rw [Int.toNat_of_nonneg hc0, Int.toNat_of_nonneg hq]; exact h2
    exact_mod_cast this
  have := h _ hmem
  rw [Int.toNat_of_nonneg hc0] at this
  simp only [h1, h3, decide_true, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or] at this
  exact exitsBy_sound p q N _ this

/-- **Certificate**: `q₀ = 5`, `R = 6`: every `c ∈ (5, 320)` prime to `5` has its `3x+5`
orbit from `-c` reach `≥ -5` within 73 steps (73 is the exact maximum). -/
theorem cert_q5_R6 : certOK 3 5 73 6 = true := by decide +kernel

/-- **Theorem RS(a) at `q₀ = 5`, `R = 6`.** If `m ≥ 73`, the lower telescope holds on the
window, and `k - a` is prime to 5, then `k - a ≥ 5 · 2^6`, i.e. `K - x ≥ 2^6`. -/
theorem rs_a_q5_R6 (a u : ℤ) (m : ℕ) (hm : 73 ≤ m)
    (hTel : ∀ n, n ≤ m → (5 : ℤ) < 2 ^ (m - n) * u * 3 ^ (J 3 5 a n) - (S 3 5)^[n] a)
    (hcop : Int.gcd (2 ^ m * u - a) 5 = 1) :
    5 * 2 ^ 6 ≤ 2 ^ m * u - a :=
  exit_gap 3 5 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ a u m 73 6 hm hTel
    (certOK_sound 3 5 73 6 (by norm_num) cert_q5_R6) hcop

/-- Further certificates (same checker): `q₀ = 7` and `q₀ = 13` at `R = 6` (exact maxima 94
and 77), and `q₀ = 5` at `R = 8` (exact maximum 91). -/
theorem cert_q7_R6 : certOK 3 7 94 6 = true := by decide +kernel

theorem cert_q13_R6 : certOK 3 13 77 6 = true := by decide +kernel

theorem cert_q5_R8 : certOK 3 5 91 8 = true := by decide +kernel

/-- **Theorem RS(a) at `q₀ = 5`, `R = 8`**: `K - x ≥ 2^8` once `m ≥ 91`. -/
theorem rs_a_q5_R8 (a u : ℤ) (m : ℕ) (hm : 91 ≤ m)
    (hTel : ∀ n, n ≤ m → (5 : ℤ) < 2 ^ (m - n) * u * 3 ^ (J 3 5 a n) - (S 3 5)^[n] a)
    (hcop : Int.gcd (2 ^ m * u - a) 5 = 1) :
    5 * 2 ^ 8 ≤ 2 ^ m * u - a :=
  exit_gap 3 5 ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ a u m 91 8 hm hTel
    (certOK_sound 3 5 91 8 (by norm_num) cert_q5_R8) hcop

end RationalTailWindow
