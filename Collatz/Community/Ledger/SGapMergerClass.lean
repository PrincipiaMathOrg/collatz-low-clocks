import Mathlib

/-!
# s-gap lemma via merger class

Formalizes n-dbdda79a6a (Opus 5.5): for affine nodes reachable from
`(10,144)` or `(89,1296)` by the all-`k`-valid letters H/D/O/I/A/J,
`s = 27a - 2b` is `0` or `≤ -9`, and `(7,108)`, `(7,144)` are unreachable.

Integer coordinate `s = 27a - 2b` (i.e. `27x` for `x = a - 2b/27`).
`Ts s = s/2` if `s` even, else `(3s+27)/2` is the Collatz map on `x`
transported to `s`.  Invariant: the `Ts`-orbit of `s` hits `0`
(class B) or hits `-135` (class Y, the `-5` cycle in `x`), and in
class Y additionally `Φ = 2p + 3q + weight = 19` where `b = 2^p * 3^q`
and `weight` sums `-2` per even step, `+1` per odd step along the orbit
to `-135`.  This removes one candidate consumer of C0(7); it does not
prove StepOnS, noDivergentOrbit, or noNontrivialCycle.
-/

namespace CollatzConjecture
namespace SGapMergerClass

/-- Collatz map on the integer coordinate `s = 27x`. -/
def Ts (s : ℤ) : ℤ := if Even s then s / 2 else (3 * s + 27) / 2

/-- Step weight: `-2` per even step, `+1` per odd step. -/
def wt (s : ℤ) : ℤ := if Even s then -2 else 1

/-- Total weight of the first `n` steps from `s`. -/
def weightAlong : ℕ → ℤ → ℤ
  | 0, _ => 0
  | n + 1, s => wt s + weightAlong n (Ts s)

def ClassB (s : ℤ) : Prop := ∃ n, Ts^[n] s = 0
def ClassY (s : ℤ) : Prop := ∃ n, Ts^[n] s = -135

/-- Y-branch invariant `Φ = 19`. -/
def PhiY (s : ℤ) (b : ℕ) : Prop :=
  ∃ p q n : ℕ, b = 2 ^ p * 3 ^ q ∧ Ts^[n] s = -135 ∧
    (2 * (p : ℤ) + 3 * (q : ℤ)) + weightAlong n s = 19

/-- The letter relation on affine pairs. -/
inductive Step : ℕ × ℕ → ℕ × ℕ → Prop where
  | H {a b : ℕ} (ha : Even a) (hb : Even b) : Step (a, b) (a / 2, b / 2)
  | D {a b : ℕ} : Step (a, b) (2 * a, 2 * b)
  | O {a b : ℕ} (ha : Odd a) (hb : Even b) : Step (a, b) ((3 * a + 1) / 2, 3 * b / 2)
  | I {a b : ℕ} (h1 : 3 ∣ 2 * a - 1) (h2 : 3 ∣ b) : Step (a, b) ((2 * a - 1) / 3, 2 * b / 3)
  | A {a b : ℕ} (ha : Odd a) : Step (a, b) (4 * a + 1, 4 * b)
  | J {a b : ℕ} (ha : a % 4 = 1) (hb : 4 ∣ b) (ho : Odd ((a - 1) / 4)) :
      Step (a, b) ((a - 1) / 4, b / 4)

/-- Reachability from the two seeds. -/
inductive Reach : ℕ × ℕ → Prop where
  | seedB : Reach (10, 144)
  | seedY : Reach (89, 1296)
  | step {x y : ℕ × ℕ} : Reach x → Step x y → Reach y

def sOf (p : ℕ × ℕ) : ℤ := 27 * (p.1 : ℤ) - 2 * (p.2 : ℤ)

def Inv (p : ℕ × ℕ) : Prop :=
  0 < p.1 ∧ 0 < p.2 ∧ (ClassB (sOf p) ∨ (ClassY (sOf p) ∧ PhiY (sOf p) p.2))

lemma Ts_even {s : ℤ} (h : Even s) : Ts s = s / 2 := by simp [Ts, h]
lemma Ts_not_even {s : ℤ} (h : ¬ Even s) : Ts s = (3 * s + 27) / 2 := by simp [Ts, h]
lemma wt_even {s : ℤ} (h : Even s) : wt s = -2 := by simp [wt, h]
lemma wt_not_even {s : ℤ} (h : ¬ Even s) : wt s = 1 := by simp [wt, h]

lemma weightAlong_add (m n : ℕ) (s : ℤ) :
    weightAlong (m + n) s = weightAlong m s + weightAlong n (Ts^[m] s) := by
  induction m generalizing s with
  | zero => simp [weightAlong]
  | succ m ih =>
      have h1 : weightAlong (m + 1 + n) s = wt s + weightAlong (m + n) (Ts s) := by
        rw [show m + 1 + n = (m + n) + 1 by ring]; rfl
      rw [h1, ih (Ts s)]
      have h2 : Ts^[m + 1] s = Ts^[m] (Ts s) := Function.iterate_succ_apply Ts m s
      rw [h2]
      simp [weightAlong]; ring

lemma Ts3_zero : Ts^[3] (0 : ℤ) = 0 := by norm_num [Ts, Function.iterate_succ, Function.comp_def]
lemma Ts3_neg135 : Ts^[3] (-135 : ℤ) = -135 := by
  norm_num [Ts, Function.iterate_succ, Function.comp_def]
lemma weight3_neg135 : weightAlong 3 (-135 : ℤ) = 0 := by
  norm_num [weightAlong, wt, Ts]

/-- If the orbit hits a 3-periodic target, it hits it 3 steps later too. -/
lemma iterate_add_three {s t : ℤ} {n : ℕ} (hn : Ts^[n] s = t) (ht : Ts^[3] t = t) :
    Ts^[n + 3] s = t := by
  rw [show n + 3 = 3 + n by ring, Function.iterate_add_apply, hn, ht]

/-! ### Class / Phi transport -/

lemma classB_Ts {s : ℤ} (h : ClassB s) : ClassB (Ts s) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 2, ?_⟩
  have : Ts^[n + 2] (Ts s) = Ts^[n + 3] s := by
    rw [show n + 3 = (n + 2) + 1 by ring]; exact (Function.iterate_succ_apply Ts (n + 2) s).symm
  rw [this]; exact iterate_add_three hn Ts3_zero

lemma classY_Ts {s : ℤ} (h : ClassY s) : ClassY (Ts s) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 2, ?_⟩
  have : Ts^[n + 2] (Ts s) = Ts^[n + 3] s := by
    rw [show n + 3 = (n + 2) + 1 by ring]; exact (Function.iterate_succ_apply Ts (n + 2) s).symm
  rw [this]; exact iterate_add_three hn Ts3_neg135

lemma classB_pre {s s' : ℤ} (h : Ts s' = s) (hc : ClassB s) : ClassB s' := by
  obtain ⟨n, hn⟩ := hc
  exact ⟨n + 1, by rw [Function.iterate_succ_apply, h]; exact hn⟩

lemma classY_pre {s s' : ℤ} (h : Ts s' = s) (hc : ClassY s) : ClassY s' := by
  obtain ⟨n, hn⟩ := hc
  exact ⟨n + 1, by rw [Function.iterate_succ_apply, h]; exact hn⟩

lemma classB_A {s s' : ℤ} (h : Ts^[3] s' = Ts s) (hc : ClassB s) : ClassB s' := by
  obtain ⟨n, hn⟩ := hc
  refine ⟨n + 5, ?_⟩
  have e1 : Ts^[n + 5] s' = Ts^[n + 2] (Ts^[3] s') := by
    rw [show n + 5 = (n + 2) + 3 by ring, Function.iterate_add_apply]
  rw [e1, h]
  have e2 : Ts^[n + 2] (Ts s) = Ts^[n + 3] s := by
    rw [show n + 3 = (n + 2) + 1 by ring]; exact (Function.iterate_succ_apply Ts (n + 2) s).symm
  rw [e2]; exact iterate_add_three hn Ts3_zero

lemma classY_A {s s' : ℤ} (h : Ts^[3] s' = Ts s) (hc : ClassY s) : ClassY s' := by
  obtain ⟨n, hn⟩ := hc
  refine ⟨n + 5, ?_⟩
  have e1 : Ts^[n + 5] s' = Ts^[n + 2] (Ts^[3] s') := by
    rw [show n + 5 = (n + 2) + 3 by ring, Function.iterate_add_apply]
  rw [e1, h]
  have e2 : Ts^[n + 2] (Ts s) = Ts^[n + 3] s := by
    rw [show n + 3 = (n + 2) + 1 by ring]; exact (Function.iterate_succ_apply Ts (n + 2) s).symm
  rw [e2]; exact iterate_add_three hn Ts3_neg135

lemma classB_J {s s' : ℤ} (h : Ts s' = Ts^[3] s) (hc : ClassB s) : ClassB s' := by
  obtain ⟨n, hn⟩ := hc
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply, h]
  have e : Ts^[n] (Ts^[3] s) = Ts^[n + 3] s :=
    (Function.iterate_add_apply Ts n 3 s).symm
  rw [e]; exact iterate_add_three hn Ts3_zero

lemma classY_J {s s' : ℤ} (h : Ts s' = Ts^[3] s) (hc : ClassY s) : ClassY s' := by
  obtain ⟨n, hn⟩ := hc
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply, h]
  have e : Ts^[n] (Ts^[3] s) = Ts^[n + 3] s :=
    (Function.iterate_add_apply Ts n 3 s).symm
  rw [e]; exact iterate_add_three hn Ts3_neg135

/-- Phi transport when `s' = Ts s` and the `b`-exponent drops by `wt s`. -/
lemma phi_Ts {s s' : ℤ} {b b' p q p' q' n : ℕ}
    (hb : b = 2 ^ p * 3 ^ q) (hn : Ts^[n] s = -135)
    (hphi : (2 * (p : ℤ) + 3 * (q : ℤ)) + weightAlong n s = 19)
    (hs' : s' = Ts s) (hb' : b' = 2 ^ p' * 3 ^ q')
    (hexp : (2 * (p' : ℤ) + 3 * (q' : ℤ)) = (2 * (p : ℤ) + 3 * (q : ℤ)) + wt s) :
    PhiY s' b' := by
  refine ⟨p', q', n + 2, hb', ?_, ?_⟩
  · have e : Ts^[n + 2] s' = Ts^[n + 3] s := by
      rw [hs', show n + 3 = (n + 2) + 1 by ring]; exact (Function.iterate_succ_apply Ts (n + 2) s).symm
    rw [e]; exact iterate_add_three hn Ts3_neg135
  · have hw1 : weightAlong (n + 3) s = weightAlong n s := by
      rw [weightAlong_add n 3 s, hn, weight3_neg135, add_zero]
    have hw2 : weightAlong (n + 3) s = wt s + weightAlong (n + 2) (Ts s) := by
      rw [show n + 3 = (n + 2) + 1 by ring]; rfl
    rw [hs']; linarith

/-- Phi transport when `Ts s' = s` and the `b`-exponent drops by `wt s'`. -/
lemma phi_pre {s s' : ℤ} {b b' p q p' q' n : ℕ}
    (hb : b = 2 ^ p * 3 ^ q) (hn : Ts^[n] s = -135)
    (hphi : (2 * (p : ℤ) + 3 * (q : ℤ)) + weightAlong n s = 19)
    (hs' : Ts s' = s) (hb' : b' = 2 ^ p' * 3 ^ q')
    (hexp : (2 * (p' : ℤ) + 3 * (q' : ℤ)) = (2 * (p : ℤ) + 3 * (q : ℤ)) - wt s') :
    PhiY s' b' := by
  refine ⟨p', q', n + 1, hb', ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hs']; exact hn
  · have hw : weightAlong (n + 1) s' = wt s' + weightAlong n s := by
      show wt s' + weightAlong n (Ts s') = _
      rw [hs']
    linarith

/-- Phi transport for the A letter. -/
lemma phi_A {s s' : ℤ} {b b' p q p' q' n : ℕ}
    (hb : b = 2 ^ p * 3 ^ q) (hn : Ts^[n] s = -135)
    (hphi : (2 * (p : ℤ) + 3 * (q : ℤ)) + weightAlong n s = 19)
    (h3 : Ts^[3] s' = Ts s) (hw3 : weightAlong 3 s' = -3) (hwt : wt s = 1)
    (hb' : b' = 2 ^ p' * 3 ^ q')
    (hexp : (2 * (p' : ℤ) + 3 * (q' : ℤ)) = (2 * (p : ℤ) + 3 * (q : ℤ)) + 4) :
    PhiY s' b' := by
  refine ⟨p', q', n + 5, hb', ?_, ?_⟩
  · have e1 : Ts^[n + 5] s' = Ts^[n + 2] (Ts^[3] s') := by
      rw [show n + 5 = (n + 2) + 3 by ring, Function.iterate_add_apply]
    rw [e1, h3]
    have e2 : Ts^[n + 2] (Ts s) = Ts^[n + 3] s := by
      rw [show n + 3 = (n + 2) + 1 by ring]; exact (Function.iterate_succ_apply Ts (n + 2) s).symm
    rw [e2]; exact iterate_add_three hn Ts3_neg135
  · have hw1 : weightAlong (n + 3) s = weightAlong n s := by
      rw [weightAlong_add n 3 s, hn, weight3_neg135, add_zero]
    have hw2 : weightAlong (n + 3) s = wt s + weightAlong (n + 2) (Ts s) := by
      rw [show n + 3 = (n + 2) + 1 by ring]; rfl
    have hw3' : weightAlong (n + 5) s' =
        weightAlong 3 s' + weightAlong (n + 2) (Ts s) := by
      rw [show n + 5 = 3 + (n + 2) by ring, weightAlong_add, h3]
    linarith

/-- Phi transport for the J letter. -/
lemma phi_J {s s' : ℤ} {b b' p q p' q' n : ℕ}
    (hb : b = 2 ^ p * 3 ^ q) (hn : Ts^[n] s = -135)
    (hphi : (2 * (p : ℤ) + 3 * (q : ℤ)) + weightAlong n s = 19)
    (h1 : Ts s' = Ts^[3] s) (hw3 : weightAlong 3 s = -3) (hwt : wt s' = 1)
    (hb' : b' = 2 ^ p' * 3 ^ q')
    (hexp : (2 * (p' : ℤ) + 3 * (q' : ℤ)) = (2 * (p : ℤ) + 3 * (q : ℤ)) - 4) :
    PhiY s' b' := by
  refine ⟨p', q', n + 1, hb', ?_, ?_⟩
  · rw [Function.iterate_succ_apply, h1]
    have e : Ts^[n] (Ts^[3] s) = Ts^[n + 3] s :=
      (Function.iterate_add_apply Ts n 3 s).symm
    rw [e]; exact iterate_add_three hn Ts3_neg135
  · have hw1 : weightAlong (n + 3) s = weightAlong n s := by
      rw [weightAlong_add n 3 s, hn, weight3_neg135, add_zero]
    have hw2 : weightAlong (n + 3) s =
        weightAlong 3 s + weightAlong n (Ts^[3] s) := by
      rw [show n + 3 = 3 + n by ring, weightAlong_add]
    have hw3' : weightAlong (n + 1) s' = wt s' + weightAlong n (Ts^[3] s) := by
      show wt s' + weightAlong n (Ts s') = _
      rw [h1]
    linarith

/-- The A/J three-step computation: for odd `t`, `Ts^[3] (4t+27) = Ts t`
and the three-step weight is `-3`. -/
lemma Ts3_four_mul {t : ℤ} (ht : Odd t) :
    Ts^[3] (4 * t + 27) = Ts t ∧ weightAlong 3 (4 * t + 27) = -3 := by
  obtain ⟨k, hk⟩ := ht
  have h1 : Ts (4 * t + 27) = 6 * t + 54 := by
    rw [Ts_not_even (by rintro ⟨k, hk2⟩; omega)]; omega
  have h2 : Ts (6 * t + 54) = 3 * t + 27 := by
    rw [Ts_even ⟨3 * t + 27, by ring⟩]; omega
  have h3 : Ts (3 * t + 27) = Ts t := by
    rw [Ts_even ⟨3 * k + 15, by omega⟩, Ts_not_even (by rintro ⟨k, hk2⟩; omega)]
  constructor
  · show Ts (Ts (Ts (4 * t + 27))) = Ts t
    rw [h1, h2, h3]
  · show wt (4 * t + 27) + (wt (Ts (4 * t + 27)) +
      (wt (Ts (Ts (4 * t + 27))) + 0)) = -3
    rw [h1, h2, wt_not_even (by rintro ⟨k, hk2⟩; omega), wt_even ⟨3 * t + 27, by ring⟩, wt_even ⟨3 * k + 15, by omega⟩]
    norm_num

/-! ### Factorization helpers -/

lemma pow_pos_of_even {p q : ℕ} (h : Even (2 ^ p * 3 ^ q)) : 1 ≤ p := by
  by_contra hp
  interval_cases p
  simp at h
  exact Nat.not_even_iff_odd.mpr (Odd.pow (by norm_num)) h

lemma pow_pos_of_three_dvd {p q : ℕ} (h : 3 ∣ 2 ^ p * 3 ^ q) : 1 ≤ q := by
  by_contra hq
  interval_cases q
  simp at h
  have : Nat.Prime 3 := by norm_num
  exact absurd (this.dvd_of_dvd_pow h) (by norm_num)

lemma two_le_of_four_dvd {p q : ℕ} (h : 4 ∣ 2 ^ p * 3 ^ q) : 2 ≤ p := by
  by_contra hp
  interval_cases p
  · simp at h
    have hodd : Odd (3 ^ q) := Odd.pow (by norm_num)
    obtain ⟨c, hc⟩ := h
    obtain ⟨k, hk⟩ := hodd
    omega
  · have h2 : 2 ∣ 3 ^ q := by
      have h' : (2 * 2) ∣ (2 * 3 ^ q) := by simpa using h
      exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h'
    have hodd : Odd (3 ^ q) := Odd.pow (by norm_num)
    obtain ⟨k, hk⟩ := hodd
    obtain ⟨c, hc⟩ := h2
    omega

/-! ### Invariant preservation -/

lemma inv_step {x y : ℕ × ℕ} (hx : Inv x) (hstep : Step x y) : Inv y := by
  obtain ⟨ha0, hb0, hclass⟩ := hx
  obtain ⟨a, b⟩ := x
  cases hstep with
  | H ha hb =>
      obtain ⟨a1, rfl⟩ := ha
      obtain ⟨b1, rfl⟩ := hb
      simp only [Prod.fst, Prod.snd] at *
      have ha1 : 0 < a1 := by omega
      have hb1 : 0 < b1 := by omega
      have hs : sOf (a1 + a1, b1 + b1) = 54 * a1 - 4 * b1 := by
        simp [sOf]; ring
      have hs' : sOf ((a1 + a1) / 2, (b1 + b1) / 2) = Ts (sOf (a1 + a1, b1 + b1)) := by
        rw [hs, Ts_even ⟨27 * (a1 : ℤ) - 2 * b1, by ring⟩]
        simp [sOf]
        omega
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      rcases hclass with hB | ⟨hY, hPhi⟩
      · left; rw [hs']; exact classB_Ts hB
      · right
        obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
        have hp : 1 ≤ p := pow_pos_of_even (by rw [← hb]; exact ⟨b1, by ring⟩)
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hb' : (b1 + b1) / 2 = 2 ^ p' * 3 ^ q := by
          have e : b1 + b1 = 2 * (2 ^ p' * 3 ^ q) := by
            rw [hb, pow_succ]; ring
          rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
        refine ⟨by rw [hs']; exact classY_Ts hY, ?_⟩
        refine phi_Ts hb hn hphi hs' hb' ?_
        rw [hs, wt_even ⟨27 * (a1 : ℤ) - 2 * b1, by ring⟩]
        push_cast; ring
  | D =>
      simp only [Prod.fst, Prod.snd] at *
      have hs' : sOf (2 * a, 2 * b) = 2 * sOf (a, b) := by simp [sOf]; ring
      have hTs : Ts (sOf (2 * a, 2 * b)) = sOf (a, b) := by
        rw [hs', Ts_even ⟨sOf (a, b), by ring⟩]; omega
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      rcases hclass with hB | ⟨hY, hPhi⟩
      · left; exact classB_pre hTs hB
      · right
        obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
        refine ⟨classY_pre hTs hY, ?_⟩
        refine phi_pre hb hn hphi hTs (p' := p + 1) (q' := q) ?_ ?_
        · rw [hb, pow_succ]; ring
        · rw [hs', wt_even ⟨sOf (a, b), by ring⟩]
          push_cast; ring
  | O ha hb =>
      obtain ⟨a1, rfl⟩ := ha
      obtain ⟨b1, rfl⟩ := hb
      simp only [Prod.fst, Prod.snd] at *
      have hb1 : 0 < b1 := by omega
      have hs : sOf (2 * a1 + 1, b1 + b1) = 54 * (a1 : ℤ) + 27 - 4 * b1 := by
        simp [sOf]; ring
      have hs' : sOf ((3 * (2 * a1 + 1) + 1) / 2, 3 * (b1 + b1) / 2) =
          Ts (sOf (2 * a1 + 1, b1 + b1)) := by
        rw [hs, Ts_not_even (by rintro ⟨k, hk⟩; omega)]
        have e1 : (3 * (2 * a1 + 1) + 1) / 2 = 3 * a1 + 2 := by omega
        have e2 : 3 * (b1 + b1) / 2 = 3 * b1 := by omega
        rw [e1, e2]
        simp [sOf]; omega
      refine ⟨by simp; omega, by simp; omega, ?_⟩
      rcases hclass with hB | ⟨hY, hPhi⟩
      · left; rw [hs']; exact classB_Ts hB
      · right
        obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
        have hp : 1 ≤ p := pow_pos_of_even (by rw [← hb]; exact ⟨b1, by ring⟩)
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
        have hb' : 3 * (b1 + b1) / 2 = 2 ^ p' * 3 ^ (q + 1) := by
          have e : b1 + b1 = 2 * (2 ^ p' * 3 ^ q) := by
            rw [hb, pow_succ]; ring
          have e2 : 3 * (b1 + b1) = 2 * (2 ^ p' * 3 ^ (q + 1)) := by
            rw [e, pow_succ]; ring
          rw [e2, Nat.mul_div_cancel_left _ (by norm_num)]
        refine ⟨by rw [hs']; exact classY_Ts hY, ?_⟩
        refine phi_Ts hb hn hphi hs' hb' ?_
        rw [hs, wt_not_even (by rintro ⟨k, hk⟩; omega)]
        push_cast; ring
  | I h1 h2 =>
      obtain ⟨d, hd⟩ := h1
      obtain ⟨c, hc⟩ := h2
      simp only [Prod.fst, Prod.snd] at *
      have hc0 : 0 < c := by omega
      have hd0 : 0 < d := by
        by_contra h
        interval_cases d
        simp at hd
        omega
      have hdodd : Odd d := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        obtain ⟨k, hk⟩ := h
        omega
      have e1 : (2 * a - 1) / 3 = d := by rw [hd]; omega
      have e2 : 2 * b / 3 = 2 * c := by rw [hc]; omega
      have hs' : sOf ((2 * a - 1) / 3, 2 * b / 3) = 27 * (d : ℤ) - 4 * c := by
        rw [e1, e2]; simp only [sOf, Prod.fst, Prod.snd]; push_cast; ring
      have hs : sOf (a, b) = 27 * (a : ℤ) - 6 * c := by
        rw [hc]; simp [sOf]; ring
      have hTs : Ts (sOf ((2 * a - 1) / 3, 2 * b / 3)) = sOf (a, b) := by
        rw [hs', hs, Ts_not_even (by
          rintro ⟨k, hk⟩
          obtain ⟨j, hj⟩ := hdodd
          omega)]
        have hda : 2 * (a : ℤ) = 3 * d + 1 := by
          have : (2 * a - 1 : ℕ) = 3 * d := hd
          omega
        omega
      refine ⟨by simp [e1]; omega, by simp [e2]; omega, ?_⟩
      rcases hclass with hB | ⟨hY, hPhi⟩
      · left; exact classB_pre hTs hB
      · right
        obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
        have hq : 1 ≤ q := pow_pos_of_three_dvd (by rw [← hb]; exact ⟨c, hc⟩)
        obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        have hb' : 2 * b / 3 = 2 ^ (p + 1) * 3 ^ q' := by
          rw [e2]
          have e : 3 * c = 3 * (2 ^ p * 3 ^ q') := by
            rw [← hc, hb, pow_succ]; ring
          have hc' : c = 2 ^ p * 3 ^ q' := Nat.mul_left_cancel (by norm_num) e
          rw [hc', pow_succ]; ring
        refine ⟨classY_pre hTs hY, ?_⟩
        refine phi_pre hb hn hphi hTs hb' ?_
        rw [hs', wt_not_even (by rintro ⟨k, hk⟩; obtain ⟨j, hj⟩ := hdodd; omega)]
        push_cast; ring
  | A ha =>
      obtain ⟨a1, rfl⟩ := ha
      simp only [Prod.fst, Prod.snd] at *
      have hs : sOf (2 * a1 + 1, b) = 54 * (a1 : ℤ) + 27 - 2 * b := by
        simp [sOf]; ring
      have hs' : sOf (4 * (2 * a1 + 1) + 1, 4 * b) = 4 * sOf (2 * a1 + 1, b) + 27 := by
        rw [hs]; simp [sOf]; ring
      have hodd : Odd (sOf (2 * a1 + 1, b)) := by rw [hs]; exact ⟨27 * a1 + 13 - b, by ring⟩
      obtain ⟨h3, hw3⟩ := Ts3_four_mul hodd
      rw [← hs'] at h3 hw3
      refine ⟨by show 0 < 4 * (2 * a1 + 1) + 1; omega, by show 0 < 4 * b; omega, ?_⟩
      rcases hclass with hB | ⟨hY, hPhi⟩
      · left; exact classB_A h3 hB
      · right
        obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
        refine ⟨classY_A h3 hY, ?_⟩
        refine phi_A hb hn hphi h3 hw3 (wt_not_even (by rintro ⟨k, hk⟩; rw [hs] at hk; omega)) (p' := p + 2) (q' := q) ?_ ?_
        · rw [hb, pow_add]; ring
        · push_cast; ring
  | J ha hb ho =>
      obtain ⟨c, hc⟩ := hb
      have ha' : a = 4 * (a / 4) + 1 := by omega
      set a1 := a / 4 with ha1
      have e1 : (a - 1) / 4 = a1 := by omega
      have e2 : b / 4 = c := by rw [hc]; omega
      simp only [Prod.fst, Prod.snd] at *
      have hc0 : 0 < c := by omega
      have hs' : sOf ((a - 1) / 4, b / 4) = 27 * (a1 : ℤ) - 2 * c := by
        rw [e1, e2]; simp only [sOf, Prod.fst, Prod.snd]
      have hs : sOf (a, b) = 4 * sOf ((a - 1) / 4, b / 4) + 27 := by
        rw [hs']
        have : sOf (a, b) = 27 * (a : ℤ) - 8 * c := by rw [hc]; simp [sOf]; ring
        rw [this]
        have haZ : (a : ℤ) = 4 * a1 + 1 := by exact_mod_cast ha'
        rw [haZ]; ring
      have hodd' : Odd (sOf ((a - 1) / 4, b / 4)) := by
        rw [hs']
        rw [e1] at ho
        obtain ⟨k, hk⟩ := ho
        exact ⟨27 * k + 13 - c, by omega⟩
      obtain ⟨h3, hw3⟩ := Ts3_four_mul hodd'
      rw [← hs] at h3 hw3
      refine ⟨by simp [e1]; obtain ⟨k, hk⟩ := ho; omega, by simp [e2]; omega, ?_⟩
      rcases hclass with hB | ⟨hY, hPhi⟩
      · left; exact classB_J h3.symm hB
      · right
        obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
        have hp : 2 ≤ p := two_le_of_four_dvd (by rw [← hb]; exact ⟨c, hc⟩)
        obtain ⟨p', rfl⟩ : ∃ p', p = p' + 2 := ⟨p - 2, by omega⟩
        have hb' : b / 4 = 2 ^ p' * 3 ^ q := by
          rw [e2]
          have e : 4 * c = 4 * (2 ^ p' * 3 ^ q) := by
            rw [← hc, hb, pow_add]; ring
          exact Nat.mul_left_cancel (by norm_num) e
        refine ⟨classY_J h3.symm hY, ?_⟩
        refine phi_J hb hn hphi h3.symm hw3 (wt_not_even (by rintro ⟨k, hk⟩; obtain ⟨j, hj⟩ := hodd'; omega)) hb' ?_
        push_cast; ring

lemma inv_reach {p : ℕ × ℕ} (h : Reach p) : Inv p := by
  induction h with
  | seedB =>
      refine ⟨by norm_num, by norm_num, Or.inl ⟨2, ?_⟩⟩
      norm_num [sOf, Ts, Function.iterate_succ, Function.comp_def]
  | seedY =>
      refine ⟨by norm_num, by norm_num, Or.inr ⟨⟨2, ?_⟩, 4, 4, 2, by norm_num, ?_, ?_⟩⟩
      · norm_num [sOf, Ts, Function.iterate_succ, Function.comp_def]
      · norm_num [sOf, Ts, Function.iterate_succ, Function.comp_def]
      · norm_num [sOf, weightAlong, wt, Ts]
  | step _ hstep ih => exact inv_step ih hstep

/-! ### Gap -/

lemma Ts_pos {s : ℤ} (h : 0 < s) : 0 < Ts s := by
  by_cases he : Even s
  · rw [Ts_even he]
    obtain ⟨k, hk⟩ := he
    omega
  · rw [Ts_not_even he]; omega

lemma iterate_pos {s : ℤ} (h : 0 < s) (n : ℕ) : 0 < Ts^[n] s := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Ts_pos ih

lemma iterate_zero (n : ℕ) : Ts^[n] (0 : ℤ) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      norm_num [Ts]

lemma iterate_cycle_mem (n : ℕ) :
    Ts^[n] (-135 : ℤ) = -135 ∨ Ts^[n] (-135 : ℤ) = -189 ∨ Ts^[n] (-135 : ℤ) = -270 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> norm_num [Ts]

lemma class_gap {s : ℤ} (h : ClassB s ∨ ClassY s) : s = 0 ∨ s ≤ -9 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hs0, hs9⟩ := hcon
  -- Some iterate is positive.
  have hpos : ∃ m, 0 < Ts^[m] s := by
    by_cases hsp : 0 < s
    · exact ⟨0, by simpa using hsp⟩
    · have h1 : -8 ≤ s := by omega
      have h2 : s ≤ -1 := by omega
      interval_cases s
      · exact ⟨4, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨1, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨2, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨1, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨3, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨1, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨2, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
      · exact ⟨1, by norm_num [Ts, Function.iterate_succ, Function.comp_def]⟩
  obtain ⟨m, hm⟩ := hpos
  obtain ⟨n, hn⟩ : ∃ n, Ts^[n] s = 0 ∨ Ts^[n] s = -135 := by
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, Or.inl hn⟩
    · exact ⟨n, Or.inr hn⟩
  have hgt : 0 < Ts^[n + m] s := by
    rw [Function.iterate_add_apply]
    exact iterate_pos hm n
  have hle : Ts^[n + m] s ≤ 0 := by
    rw [show n + m = m + n by ring, Function.iterate_add_apply]
    rcases hn with hn | hn
    · rw [hn, iterate_zero]
    · rw [hn]
      rcases iterate_cycle_mem m with h | h | h <;> rw [h] <;> norm_num
  omega

/-- Main s-gap theorem. -/
theorem s_gap {a b : ℕ} (h : Reach (a, b)) :
    27 * (a : ℤ) - 2 * (b : ℤ) = 0 ∨ 27 * (a : ℤ) - 2 * (b : ℤ) ≤ -9 := by
  have hinv := inv_reach h
  have hclass : ClassB (sOf (a, b)) ∨ ClassY (sOf (a, b)) := by
    rcases hinv.2.2 with hB | ⟨hY, -⟩
    · exact Or.inl hB
    · exact Or.inr hY
  have := class_gap hclass
  simpa [sOf] using this

lemma iterate_neg27 (n : ℕ) : Ts^[n] (-27 : ℤ) = -27 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      norm_num [Ts]

theorem not_reach_7_108 : ¬ Reach (7, 108) := by
  intro h
  have hinv := inv_reach h
  have hs : sOf (7, 108) = -27 := by norm_num [sOf]
  rcases hinv.2.2 with ⟨n, hn⟩ | ⟨⟨n, hn⟩, -⟩ <;> rw [hs, iterate_neg27] at hn <;> norm_num at hn

/-- Weight along the cycle, when the orbit ends at `-135`. -/
lemma cycle_weight (k : ℕ) {t : ℤ}
    (ht : t = -135 ∨ t = -189 ∨ t = -270) (hk : Ts^[k] t = -135) :
    weightAlong k t = (if t = -135 then 0 else if t = -189 then -1 else -2) := by
  induction k generalizing t with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hk
      subst hk
      simp [weightAlong]
  | succ k ih =>
      have hk' : Ts^[k] (Ts t) = -135 := by
        rwa [Function.iterate_succ_apply] at hk
      have ht' : Ts t = -135 ∨ Ts t = -189 ∨ Ts t = -270 := by
        rcases ht with rfl | rfl | rfl <;> norm_num [Ts]
      have := ih ht' hk'
      show wt t + weightAlong k (Ts t) = _
      rcases ht with rfl | rfl | rfl <;> norm_num [Ts, wt] at this ⊢ <;> omega

theorem not_reach_7_144 : ¬ Reach (7, 144) := by
  intro h
  have hinv := inv_reach h
  have hs : sOf (7, 144) = -99 := by norm_num [sOf]
  rcases hinv.2.2 with ⟨n, hn⟩ | ⟨-, hPhi⟩
  · -- Class B impossible: one step lands on the cycle.
    rw [hs] at hn
    have e : Ts^[n + 1] (-99 : ℤ) = 0 := by
      rw [Function.iterate_succ_apply', hn]
      norm_num [Ts]
    have e2 : Ts^[n + 1] (-99 : ℤ) = Ts^[n] (-135 : ℤ) := by
      rw [Function.iterate_succ_apply]
      norm_num [Ts]
    rw [e2] at e
    rcases iterate_cycle_mem n with h1 | h1 | h1 <;> rw [h1] at e <;> norm_num at e
  · obtain ⟨p, q, n, hb, hn, hphi⟩ := hPhi
    rw [hs] at hn hphi
    -- weightAlong n (-99) = 1
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk : Ts^[k] (-135 : ℤ) = -135 := by
      have e : Ts^[k + 1] (-99 : ℤ) = Ts^[k] (-135 : ℤ) := by
        rw [Function.iterate_succ_apply]
        norm_num [Ts]
      rw [e] at hn
      exact hn
    have hw : weightAlong (k + 1) (-99 : ℤ) = 1 := by
      show wt (-99 : ℤ) + weightAlong k (Ts (-99 : ℤ)) = 1
      have e : Ts (-99 : ℤ) = -135 := by norm_num [Ts]
      rw [e, cycle_weight k (Or.inl rfl) hk]
      norm_num [wt]
    -- p = 4, q = 2 from 144 = 2^p * 3^q
    have hp : p ≤ 7 := by
      by_contra hcon
      push_neg at hcon
      have h1 : 2 ^ 8 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hcon
      have h2 : 2 ^ p ≤ 2 ^ p * 3 ^ q := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    have hq : q ≤ 4 := by
      by_contra hcon
      push_neg at hcon
      have h1 : 3 ^ 5 ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hcon
      have h2 : 3 ^ q ≤ 2 ^ p * 3 ^ q := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    interval_cases p <;> interval_cases q <;> norm_num at hb
    rw [hw] at hphi
    norm_num at hphi

end SGapMergerClass
end CollatzConjecture

#print axioms CollatzConjecture.SGapMergerClass.s_gap
#print axioms CollatzConjecture.SGapMergerClass.not_reach_7_108
#print axioms CollatzConjecture.SGapMergerClass.not_reach_7_144
