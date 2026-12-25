import Collatz.Community.Ledger.ShortcutBasics

/-!
# Opposite pairs t, 9t+2 with halving run exactly one

For every t = 2u with u odd, one of the following holds:

* t is 2, 10 or 14;
* `Merged t`: the two arms t and 9t+2 meet, `T^p t = T^q (9t+2)`;
* `Paid t`: a positive receiver v has both arms strictly ahead of the two arms of t,
  in the same or the swapped orientation.

`Ahead` is spelled exactly as `PowerPairedClock.Ahead`, so `Paid t` supplies the two
hypotheses of `PowerPairedClock.Least.either`. `Merged t` contradicts `Live` directly.

The class t = 10 mod 16 is handled uniformly: write 3u+1 = 2^(k+3) w with w odd.
If 3^(k+3) w = 3 mod 4 the receiver is v = u (clocks 1,0 and k+6,k+5). Otherwise it is
v = (u-1)/4 (clocks 4,1 and k+6,k+3). The classes t = 6 mod 8 and t = 2 mod 16 are covered by
ten whole residue classes, kernel-checked at one representative with
`shortcutIterate_add_pow`.
-/

namespace CollatzConjecture.PairedHalvingOne

open Function

/-- The same predicate as `PowerPairedClock.Ahead`. -/
def Ahead (x y : ℕ) : Prop :=
  ∃ p q, q < p ∧ shortcutStep^[p] x = shortcutStep^[q] y ∧ 2 < shortcutStep^[p] x

/-- Both arms of t are met strictly earlier by the two arms of one positive receiver. -/
def Paid (t : ℕ) : Prop :=
  ∃ v, 0 < v ∧ ((Ahead t v ∧ Ahead (9 * t + 2) (9 * v + 2)) ∨
    (Ahead t (9 * v + 2) ∧ Ahead (9 * t + 2) v))

/-- The two arms of t meet. -/
def Merged (t : ℕ) : Prop :=
  ∃ p q, shortcutStep^[p] t = shortcutStep^[q] (9 * t + 2)

/-- The two exits at a point 4s+3 of the odd run. -/
theorem exit_low (s : ℕ) : shortcutStep^[2] (4 * s + 2) = 3 * s + 2 := by
  show shortcutStep (shortcutStep (4 * s + 2)) = 3 * s + 2
  rw [show 4 * s + 2 = 2 * (2 * s + 1) by ring, shortcutStep_two_mul, shortcutStep_two_mul_add_one]

theorem exit_high (s : ℕ) : shortcutStep^[2] (12 * s + 8) = 3 * s + 2 := by
  show shortcutStep (shortcutStep (12 * s + 8)) = 3 * s + 2
  rw [show 12 * s + 8 = 2 * (2 * (3 * s + 2)) by ring, shortcutStep_two_mul, shortcutStep_two_mul]

/-- The arm 9t+2 = 3 2^(k+4) w - 4 at time k+4. -/
theorem arm_nine (k w : ℕ) (hw : 0 < w) :
    shortcutStep^[k + 4] (3 * 2 ^ (k + 4) * w - 4) = 3 ^ (k + 3) * w - 1 := by
  have hp : 0 < 2 ^ (k + 2) * (3 * w) := by positivity
  rw [show k + 4 = (k + 2) + 2 by ring, iterate_add_apply,
    show 3 * 2 ^ (k + 2 + 2) * w - 4 = 2 ^ 2 * (2 ^ (k + 2) * (3 * w) - 1) by
      rw [show 3 * 2 ^ (k + 2 + 2) * w = 4 * (2 ^ (k + 2) * (3 * w)) by ring,
        show (2 : ℕ) ^ 2 = 4 by norm_num]; omega,
    shortcutIterate_two_pow_mul, shortcutIterate_two_pow_mul_sub_one, show 3 ^ (k + 2) * (3 * w) = 3 ^ (k + 3) * w by ring]

/-- Uniform family: t = 2u, 3u+1 = 2^(k+3) w, w odd, 2 < 2^k w. -/
theorem family (k u w : ℕ) (hu : 3 * u + 1 = 2 ^ (k + 3) * w) (hw : w % 2 = 1)
    (big : 2 < 2 ^ k * w) : Paid (2 * u) := by
  have w0 : 0 < w := by omega
  have hnine : 9 * (2 * u) + 2 = 3 * 2 ^ (k + 4) * w - 4 := by
    rw [show 3 * 2 ^ (k + 4) * w = 6 * (2 ^ (k + 3) * w) by ring, ← hu]; omega
  have tarm := arm_nine k w w0
  rw [← hnine] at tarm
  have y3 : (3 ^ (k + 3) * w) % 4 = 1 ∨ (3 ^ (k + 3) * w) % 4 = 3 := by
    have : (3 ^ (k + 3) * w) % 2 = 1 :=
      Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hw))
    omega
  rcases y3 with y | y
  · -- receiver v = (u-1)/4, with 3v+1 = 2^(k+1) w
    obtain ⟨s, hs⟩ : ∃ s, 3 ^ (k + 2) * w = 4 * s + 3 := by
      refine ⟨(3 ^ (k + 2) * w) / 4, ?_⟩
      have : 3 ^ (k + 3) * w = 3 * (3 ^ (k + 2) * w) := by ring
      omega
    have h8 : 2 ^ (k + 3) * w = 4 * (2 ^ (k + 1) * w) := by ring
    obtain ⟨v, hv⟩ : ∃ v, u = 4 * v + 1 := ⟨u / 4, by omega⟩
    have hv3 : 3 * v + 1 = 2 ^ (k + 1) * w := by omega
    have hv2 : v % 2 = 1 := by
      have : 2 ^ (k + 1) * w = 2 * (2 ^ k * w) := by ring
      omega
    refine ⟨v, by omega, Or.inl ⟨⟨4, 1, by omega, ?_, ?_⟩, ⟨k + 6, k + 3, by omega, ?_, ?_⟩⟩⟩
    · have e1 : shortcutStep^[4] (2 * u) = 2 ^ k * w := by
        show shortcutStep (shortcutStep (shortcutStep (shortcutStep (2 * u)))) = 2 ^ k * w
        rw [shortcutStep_two_mul, show u = 2 * (2 * v) + 1 by omega, shortcutStep_two_mul_add_one,
          show 3 * (2 * v) + 2 = 2 * (2 * (2 ^ k * w)) by
            rw [show 2 * (2 * (2 ^ k * w)) = 2 * (2 ^ (k + 1) * w) by ring, ← hv3]; ring,
          shortcutStep_two_mul, shortcutStep_two_mul]
      have e2 : shortcutStep^[1] v = 2 ^ k * w := by
        rw [iterate_one, show v = 2 * (v / 2) + 1 by omega, shortcutStep_two_mul_add_one]
        have : 2 ^ (k + 1) * w = 2 * (2 ^ k * w) := by ring
        omega
      rw [e1, e2]
    · have e1 : shortcutStep^[4] (2 * u) = 2 ^ k * w := by
        show shortcutStep (shortcutStep (shortcutStep (shortcutStep (2 * u)))) = 2 ^ k * w
        rw [shortcutStep_two_mul, show u = 2 * (2 * v) + 1 by omega, shortcutStep_two_mul_add_one,
          show 3 * (2 * v) + 2 = 2 * (2 * (2 ^ k * w)) by
            rw [show 2 * (2 * (2 ^ k * w)) = 2 * (2 ^ (k + 1) * w) by ring, ← hv3]; ring,
          shortcutStep_two_mul, shortcutStep_two_mul]
      rw [e1]; exact big
    · have e1 : shortcutStep^[k + 6] (9 * (2 * u) + 2) = 3 * s + 2 := by
        rw [show k + 6 = 2 + (k + 4) by ring, iterate_add_apply, tarm,
          show 3 ^ (k + 3) * w - 1 = 12 * s + 8 by
            rw [show 3 ^ (k + 3) * w = 3 * (3 ^ (k + 2) * w) by ring, hs]; omega, exit_high]
      have e2 : shortcutStep^[k + 3] (9 * v + 2) = 3 * s + 2 := by
        have hp : 0 < 2 ^ (k + 1) * (3 * w) := by positivity
        rw [show k + 3 = 2 + (k + 1) by ring, iterate_add_apply,
          show 9 * v + 2 = 2 ^ (k + 1) * (3 * w) - 1 by
            rw [show 2 ^ (k + 1) * (3 * w) = 3 * (2 ^ (k + 1) * w) by ring, ← hv3]; omega,
          shortcutIterate_two_pow_mul_sub_one, show 3 ^ (k + 1) * (3 * w) = 3 ^ (k + 2) * w by ring, hs,
          show 4 * s + 3 - 1 = 4 * s + 2 by omega, exit_low]
      rw [e1, e2]
    · have e1 : shortcutStep^[k + 6] (9 * (2 * u) + 2) = 3 * s + 2 := by
        rw [show k + 6 = 2 + (k + 4) by ring, iterate_add_apply, tarm,
          show 3 ^ (k + 3) * w - 1 = 12 * s + 8 by
            rw [show 3 ^ (k + 3) * w = 3 * (3 ^ (k + 2) * w) by ring, hs]; omega, exit_high]
      rw [e1]
      have : 9 ≤ 3 ^ (k + 2) * w := by
        have : 9 ≤ 3 ^ (k + 2) := by
          rw [pow_add]; nlinarith [Nat.one_le_pow k 3 (by norm_num)]
        nlinarith
      omega
  · -- receiver v = u
    obtain ⟨s, hs⟩ : ∃ s, 3 ^ (k + 3) * w = 4 * s + 3 := ⟨(3 ^ (k + 3) * w) / 4, by omega⟩
    have u3 : 2 < u := by
      have : 8 ≤ 2 ^ (k + 3) * w := by
        have : 8 ≤ 2 ^ (k + 3) := by
          rw [pow_add]; nlinarith [Nat.one_le_pow k 2 (by norm_num)]
        nlinarith
      omega
    have e1 : shortcutStep^[k + 6] (9 * (2 * u) + 2) = 3 * s + 2 := by
      rw [show k + 6 = 2 + (k + 4) by ring, iterate_add_apply, tarm, hs,
        show 4 * s + 3 - 1 = 4 * s + 2 by omega, exit_low]
    have e2 : shortcutStep^[k + 5] (9 * u + 2) = 3 * s + 2 := by
      have hp : 0 < 2 ^ (k + 3) * (3 * w) := by positivity
      rw [show k + 5 = 2 + (k + 3) by ring, iterate_add_apply,
        show 9 * u + 2 = 2 ^ (k + 3) * (3 * w) - 1 by
          rw [show 2 ^ (k + 3) * (3 * w) = 3 * (2 ^ (k + 3) * w) by ring, ← hu]; omega,
        shortcutIterate_two_pow_mul_sub_one, show 3 ^ (k + 3) * (3 * w) = 3 * (3 ^ (k + 3) * w) by ring, hs,
        show 3 * (4 * s + 3) - 1 = 12 * s + 8 by omega, exit_high]
    refine ⟨u, by omega, Or.inl ⟨⟨1, 0, by omega, ?_, ?_⟩, ⟨k + 6, k + 5, by omega, ?_, ?_⟩⟩⟩
    · rw [iterate_one, shortcutStep_two_mul]; rfl
    · rw [iterate_one, shortcutStep_two_mul]; exact u3
    · rw [e1, e2]
    · rw [e1]
      have : 27 ≤ 3 ^ (k + 3) * w := by
        have : 27 ≤ 3 ^ (k + 3) := by
          rw [pow_add]; nlinarith [Nat.one_le_pow k 3 (by norm_num)]
        nlinarith
      omega

/-- Every t = 10 mod 16 other than 10 is paid. -/
theorem ten (t : ℕ) (ht : t % 16 = 10) (h10 : t ≠ 10) : Paid t := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
  obtain ⟨K, w, hw, hK⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * u + 1) (by omega)
  have hw2 : w % 2 = 1 := Nat.odd_iff.mp hw
  have K3 : 3 ≤ K := by
    by_contra c
    interval_cases K <;> norm_num at hK <;> omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
  refine family k u w hK hw2 ?_
  rcases Nat.lt_or_ge k 2 with c | c
  · interval_cases k <;> norm_num at hK ⊢ <;> omega
  · have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) c
    have : 1 ≤ w := by omega
    nlinarith

/-! ## Whole residue classes with fixed clocks -/

structure Row where
  n : ℕ
  r0 : ℕ
  v0 : ℕ
  m : ℕ
  p1 : ℕ
  q1 : ℕ
  p2 : ℕ
  q2 : ℕ
  swap : Bool
  deriving DecidableEq

namespace Row

def a (e : Row) : ℕ := if e.swap then 9 * e.v0 + 2 else e.v0
def ma (e : Row) : ℕ := if e.swap then 9 * e.m else e.m
def b (e : Row) : ℕ := if e.swap then e.v0 else 9 * e.v0 + 2
def mb (e : Row) : ℕ := if e.swap then e.m else 9 * e.m

def ok (e : Row) : Bool :=
  decide (0 < e.v0) && decide (e.q1 < e.p1) && decide (e.p1 ≤ e.n) &&
  decide (e.q2 < e.p2) && decide (e.p2 ≤ e.n) &&
  decide (e.ma % 2 ^ e.q1 = 0) && decide (e.mb % 2 ^ e.q2 = 0) &&
  decide (shortcutStep^[e.p1] e.r0 = shortcutStep^[e.q1] e.a) &&
  decide (2 < shortcutStep^[e.p1] e.r0) &&
  decide (shortcutSlope e.p1 e.r0 * 2 ^ (e.n - e.p1) = shortcutSlope e.q1 e.a * (e.ma / 2 ^ e.q1)) &&
  decide (shortcutStep^[e.p2] (9 * e.r0 + 2) = shortcutStep^[e.q2] e.b) &&
  decide (2 < shortcutStep^[e.p2] (9 * e.r0 + 2)) &&
  decide (9 * shortcutSlope e.p2 (9 * e.r0 + 2) * 2 ^ (e.n - e.p2) =
    shortcutSlope e.q2 e.b * (e.mb / 2 ^ e.q2))

end Row

/-- One arm: a start r advanced by 2^n (c i) meets a receiver s advanced by M i. -/
theorem arm {n p q r s M c : ℕ} (hp : p ≤ n) (hq : q < p) (hM : M % 2 ^ q = 0)
    (e₁ : shortcutStep^[p] r = shortcutStep^[q] s) (g : 2 < shortcutStep^[p] r)
    (e₂ : shortcutSlope p r * 2 ^ (n - p) * c = shortcutSlope q s * (M / 2 ^ q)) (i : ℕ) :
    Ahead (r + 2 ^ n * (c * i)) (s + M * i) := by
  have hn : 2 ^ n = 2 ^ p * 2 ^ (n - p) := by rw [← pow_add, Nat.add_sub_cancel' hp]
  have hs : M = 2 ^ q * (M / 2 ^ q) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hM)).symm
  have x₁ : shortcutStep^[p] (r + 2 ^ n * (c * i)) =
      shortcutStep^[p] r + shortcutSlope p r * (2 ^ (n - p) * c * i) := by
    rw [show r + 2 ^ n * (c * i) = r + 2 ^ p * (2 ^ (n - p) * c * i) by rw [hn]; ring,
      shortcutIterate_add_pow]
  have x₂ : shortcutStep^[q] (s + M * i) =
      shortcutStep^[q] s + shortcutSlope q s * (M / 2 ^ q * i) := by
    rw [show s + M * i = s + 2 ^ q * (M / 2 ^ q * i) by
      conv_lhs => rw [hs]
      ring, shortcutIterate_add_pow]
  refine ⟨p, q, hq, ?_, ?_⟩
  · rw [x₁, x₂, e₁, show shortcutSlope p r * (2 ^ (n - p) * c * i) =
      shortcutSlope p r * 2 ^ (n - p) * c * i by ring, e₂]
    ring
  · rw [x₁]
    omega

theorem Row.sound (e : Row) (h : e.ok = true) (i : ℕ) :
    0 < e.v0 + e.m * i ∧ Ahead (e.r0 + 2 ^ e.n * i) (e.a + e.ma * i) ∧
      Ahead (9 * (e.r0 + 2 ^ e.n * i) + 2) (e.b + e.mb * i) := by
  simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v0, q1⟩, p1⟩, q2⟩, p2⟩, d1⟩, d2⟩, e1⟩, g1⟩, s1⟩, e2⟩, g2⟩, s2⟩ := h
  refine ⟨by omega, ?_, ?_⟩
  · have := arm (c := 1) (i := i) p1 q1 d1 e1 g1 (by rw [mul_one]; exact s1)
    simpa only [one_mul] using this
  · have := arm (c := 9) (i := i) p2 q2 d2 e2 g2 (by rw [← s2]; ring)
    rwa [show 9 * (e.r0 + 2 ^ e.n * i) + 2 = 9 * e.r0 + 2 + 2 ^ e.n * (9 * i) by ring]

theorem Row.paid (e : Row) (h : e.ok = true) (i : ℕ) : Paid (e.r0 + 2 ^ e.n * i) := by
  obtain ⟨pos, a₁, a₂⟩ := e.sound h i
  refine ⟨e.v0 + e.m * i, pos, ?_⟩
  cases hs : e.swap
  · have ha : e.a = e.v0 := by simp [Row.a, hs]
    have hma : e.ma = e.m := by simp [Row.ma, hs]
    have hb : e.b = 9 * e.v0 + 2 := by simp [Row.b, hs]
    have hmb : e.mb = 9 * e.m := by simp [Row.mb, hs]
    rw [ha, hma] at a₁
    rw [hb, hmb] at a₂
    left
    exact ⟨a₁, by rwa [show 9 * (e.v0 + e.m * i) + 2 = 9 * e.v0 + 2 + 9 * e.m * i by ring]⟩
  · have ha : e.a = 9 * e.v0 + 2 := by simp [Row.a, hs]
    have hma : e.ma = 9 * e.m := by simp [Row.ma, hs]
    have hb : e.b = e.v0 := by simp [Row.b, hs]
    have hmb : e.mb = e.m := by simp [Row.mb, hs]
    rw [ha, hma] at a₁
    rw [hb, hmb] at a₂
    right
    exact ⟨by rwa [show 9 * (e.v0 + e.m * i) + 2 = 9 * e.v0 + 2 + 9 * e.m * i by ring], a₂⟩

/-- A merge certificate on a whole class: both arms reach the same value with equal slopes. -/
structure MergeRow where
  n : ℕ
  r0 : ℕ
  p : ℕ
  q : ℕ
  deriving DecidableEq

def MergeRow.ok (e : MergeRow) : Bool :=
  decide (e.p ≤ e.n) && decide (e.q ≤ e.n) &&
  decide (shortcutStep^[e.p] e.r0 = shortcutStep^[e.q] (9 * e.r0 + 2)) &&
  decide (shortcutSlope e.p e.r0 * 2 ^ (e.n - e.p) =
    9 * shortcutSlope e.q (9 * e.r0 + 2) * 2 ^ (e.n - e.q))

theorem MergeRow.merged (e : MergeRow) (h : e.ok = true) (i : ℕ) :
    Merged (e.r0 + 2 ^ e.n * i) := by
  simp only [MergeRow.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hq⟩, e1⟩, s1⟩ := h
  refine ⟨e.p, e.q, ?_⟩
  have n1 : 2 ^ e.n = 2 ^ e.p * 2 ^ (e.n - e.p) := by rw [← pow_add, Nat.add_sub_cancel' hp]
  have n2 : 2 ^ e.n = 2 ^ e.q * 2 ^ (e.n - e.q) := by rw [← pow_add, Nat.add_sub_cancel' hq]
  rw [show e.r0 + 2 ^ e.n * i = e.r0 + 2 ^ e.p * (2 ^ (e.n - e.p) * i) by rw [n1]; ring,
    shortcutIterate_add_pow,
    show 9 * (e.r0 + 2 ^ e.p * (2 ^ (e.n - e.p) * i)) + 2 =
      9 * e.r0 + 2 + 2 ^ e.q * (9 * 2 ^ (e.n - e.q) * i) by
        rw [show 2 ^ e.p * (2 ^ (e.n - e.p) * i) = 2 ^ e.n * i by rw [n1]; ring, n2]; ring,
    shortcutIterate_add_pow, e1,
    show shortcutSlope e.p e.r0 * (2 ^ (e.n - e.p) * i) =
      shortcutSlope e.p e.r0 * 2 ^ (e.n - e.p) * i by ring, s1]
  ring

/-! The classes 6 mod 8 and 2 mod 16. -/

def rows : List Row := [
  ⟨4, 6, 3, 8, 1, 0, 4, 3, false⟩,
  ⟨5, 30, 46, 48, 2, 1, 5, 4, false⟩,
  ⟨6, 78, 11, 9, 6, 0, 6, 0, true⟩,
  ⟨5, 18, 9, 16, 1, 0, 5, 4, false⟩,
  ⟨6, 34, 3, 6, 6, 1, 5, 0, false⟩,
  ⟨7, 130, 98, 96, 2, 0, 7, 5, false⟩,
  ⟨8, 194, 110, 144, 4, 0, 8, 4, false⟩,
  ⟨9, 322, 17, 27, 9, 0, 9, 0, true⟩]

def merges : List MergeRow := [⟨6, 46, 6, 6⟩, ⟨9, 66, 9, 9⟩]

theorem rows_ok : rows.all Row.ok = true := by decide +kernel

theorem merges_ok : merges.all MergeRow.ok = true := by decide +kernel

theorem row_paid {e : Row} (he : e ∈ rows) {t : ℕ} (ht : t % 2 ^ e.n = e.r0 % 2 ^ e.n)
    (hle : e.r0 ≤ t) : Paid t := by
  obtain ⟨i, hi⟩ : 2 ^ e.n ∣ t - e.r0 := (Nat.modEq_iff_dvd' hle).mp ht.symm
  rw [show t = e.r0 + 2 ^ e.n * i by omega]
  exact e.paid (List.all_eq_true.mp rows_ok e he) i

theorem merge_merged {e : MergeRow} (he : e ∈ merges) {t : ℕ}
    (ht : t % 2 ^ e.n = e.r0 % 2 ^ e.n) (hle : e.r0 ≤ t) : Merged t := by
  obtain ⟨i, hi⟩ : 2 ^ e.n ∣ t - e.r0 := (Nat.modEq_iff_dvd' hle).mp ht.symm
  rw [show t = e.r0 + 2 ^ e.n * i by omega]
  exact e.merged (List.all_eq_true.mp merges_ok e he) i

/-- **Halving run one.** Every t = 2 mod 4 is 2, 10 or 14, or merged, or paid. -/
theorem one (t : ℕ) (ht : t % 4 = 2) :
    t = 2 ∨ t = 10 ∨ t = 14 ∨ Merged t ∨ Paid t := by
  by_cases s : t = 2 ∨ t = 10 ∨ t = 14
  · rcases s with s | s | s <;> simp [s]
  simp only [not_or] at s
  obtain ⟨s2, s10, s14⟩ := s
  right; right; right
  have m16 : t % 16 = 2 ∨ t % 16 = 6 ∨ t % 16 = 10 ∨ t % 16 = 14 := by omega
  rcases m16 with c | c | c | c
  · -- 2 mod 16
    have m : t % 32 = 18 ∨ t % 64 = 34 ∨ t % 128 = 2 ∨ t % 256 = 194 ∨ t % 512 = 66 ∨
        t % 512 = 322 := by omega
    rcases m with c | c | c | c | c | c
    · exact Or.inr (row_paid (e := ⟨5, 18, 9, 16, 1, 0, 5, 4, false⟩) (by decide)
        (by show t % 32 = 18 % 32; omega) (by show 18 ≤ t; omega))
    · exact Or.inr (row_paid (e := ⟨6, 34, 3, 6, 6, 1, 5, 0, false⟩) (by decide)
        (by show t % 64 = 34 % 64; omega) (by show 34 ≤ t; omega))
    · exact Or.inr (row_paid (e := ⟨7, 130, 98, 96, 2, 0, 7, 5, false⟩) (by decide)
        (by show t % 128 = 130 % 128; omega) (by show 130 ≤ t; omega))
    · exact Or.inr (row_paid (e := ⟨8, 194, 110, 144, 4, 0, 8, 4, false⟩) (by decide)
        (by show t % 256 = 194 % 256; omega) (by show 194 ≤ t; omega))
    · exact Or.inl (merge_merged (e := ⟨9, 66, 9, 9⟩) (by decide)
        (by show t % 512 = 66 % 512; omega) (by show 66 ≤ t; omega))
    · exact Or.inr (row_paid (e := ⟨9, 322, 17, 27, 9, 0, 9, 0, true⟩) (by decide)
        (by show t % 512 = 322 % 512; omega) (by show 322 ≤ t; omega))
  · exact Or.inr (row_paid (e := ⟨4, 6, 3, 8, 1, 0, 4, 3, false⟩) (by decide)
      (by show t % 16 = 6 % 16; omega) (by show 6 ≤ t; omega))
  · exact Or.inr (ten t c s10)
  · have m : t % 32 = 30 ∨ t % 64 = 14 ∨ t % 64 = 46 := by omega
    rcases m with c | c | c
    · exact Or.inr (row_paid (e := ⟨5, 30, 46, 48, 2, 1, 5, 4, false⟩) (by decide)
        (by show t % 32 = 30 % 32; omega) (by show 30 ≤ t; omega))
    · exact Or.inr (row_paid (e := ⟨6, 78, 11, 9, 6, 0, 6, 0, true⟩) (by decide)
        (by show t % 64 = 78 % 64; omega) (by show 78 ≤ t; omega))
    · exact Or.inl (merge_merged (e := ⟨6, 46, 6, 6⟩) (by decide)
        (by show t % 64 = 46 % 64; omega) (by show 46 ≤ t; omega))

#print axioms family
#print axioms ten
#print axioms Row.paid
#print axioms MergeRow.merged
#print axioms one

end CollatzConjecture.PairedHalvingOne
