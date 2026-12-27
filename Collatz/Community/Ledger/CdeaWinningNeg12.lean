
import Mathlib
import Collatz.Community.Ledger.CdeaFiniteExceptionBox

/-!
# CDEA strict-winning c-set for delta = -1, -2

Formalizes note n-a860162302 exactly, with order values from
`CdeaFiniteExceptionBox`.  For `c` below the first component there is
nothing to prove in the forward direction; otherwise the weighted
identity `X*DA/(1-X) + DD/(1-Y) = (c+2)(1-X*Y*U*V)` and the DM tail
reduce a strict win to a finite box (`s+a <= 8/9`, `d-a <= 4/3`),
whose tuples are discharged by exact affine partner windows.
Cover is by exact chain windows plus the `s=4, a=1, d>=6` family.
Abstract exact algebra only; no census/instantiation claimed.
-/

namespace CdeaWinningNeg12

open CdeaFiniteExceptionBox

/-- CDEA(s) strictly exceeds ACDE/DEAC/EACD at every partner
`t in [m, min (s+a) (s+d)]`, where `delta = -m`. -/
def Wins (m s a d : ℕ) (c : ℝ) : Prop :=
  ∀ t : ℕ, m ≤ t → t ≤ min (s + a) (s + d) →
    cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - m)) ((3 / 2 : ℝ) ^ d)
        ((3 / 2 : ℝ) ^ s) c
      > acde ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - m))
          ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - m)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > deac ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - m))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c
    ∧ cdea ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s - m)) ((3 / 2 : ℝ) ^ d)
          ((3 / 2 : ℝ) ^ s) c
        > eacd ((1 / 2 : ℝ) ^ (s + a - t)) ((1 / 2 : ℝ) ^ (t - m))
            ((3 / 2 : ℝ) ^ (s + d - t)) ((3 / 2 : ℝ) ^ t) c

/-- Winning components for delta = -1. -/
def CompOne (c : ℝ) : Prop :=
  (0 < c ∧ c < 608 / 1755) ∨ (648 / 1735 < c ∧ c < 10646 / 27621)
    ∨ (216 / 557 < c ∧ c < 2162 / 4239) ∨ (36 / 47 < c ∧ c < 8 / 9)

/-- Winning components for delta = -2. -/
def CompTwo (c : ℝ) : Prop :=
  (0 < c ∧ c < 16 / 27) ∨ (324 / 503 < c ∧ c < 152 / 135)
    ∨ (27 / 19 < c ∧ c < 50 / 27)

private theorem da_eq (X Y U V c : ℝ) :
    acde X Y U V c - cdea X Y U V c
      = (1 - X) * (-U * V * Y * (c + 2) + 2 * U * V * c - V * (c + 2) + 4) := by
  unfold acde cdea; ring

private theorem dd_eq (X Y U V c : ℝ) :
    deac X Y U V c - cdea X Y U V c
      = (1 - Y) * ((c + 2) * (1 + V * X) - 2 * X * (2 + c * U * V)) := by
  unfold deac cdea; ring

/-- Own-partner consequences: `a >= 1`, `s > m`, and `X*Y*U*V > 1`. -/
private theorem own_consequences {m s a d : ℕ} {c : ℝ}
    (hs : m ≤ s) (hc0 : 0 < c) (hw : Wins m s a d c) :
    1 ≤ a ∧ m + 1 ≤ s ∧
      1 < (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - m) * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s - m) with hYdef
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  have hXpos : 0 < X := by positivity
  have hYpos : 0 < Y := by positivity
  have hUpos : 0 < U := by positivity
  have hVpos : 0 < V := by positivity
  have hX1 : X ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hY1 : Y ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hown := hw s hs (by simp)
  simp only [Nat.add_sub_cancel_left] at hown
  rw [← hXdef, ← hYdef, ← hUdef, ← hVdef] at hown
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha1
    · exfalso
      have hXeq : X = 1 := by simp [hXdef, ha0]
      have h1 := hown.1
      rw [hXeq] at h1
      have hda := da_eq X Y U V c
      rw [hXeq] at hda
      simp at hda
      linarith
    · exact ha1
  have hs1 : m + 1 ≤ s := by
    rcases eq_or_lt_of_le hs with hsm | hsm
    · exfalso
      have hYeq : Y = 1 := by
        rw [hYdef, ← hsm]; simp
      have h2 := hown.2.1
      rw [hYeq] at h2
      have hdd := dd_eq X Y U V c
      rw [hYeq] at hdd
      simp at hdd
      linarith
    · omega
  have hXlt : X < 1 := by
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ < 1 := by norm_num
  have hYlt : Y < 1 := by
    rw [hYdef]
    calc (1 / 2 : ℝ) ^ (s - m) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ < 1 := by norm_num
  -- DA' < 0 and DD' < 0
  have hDA : -U * V * Y * (c + 2) + 2 * U * V * c - V * (c + 2) + 4 < 0 := by
    by_contra h
    push_neg at h
    have hda := da_eq X Y U V c
    have hnonneg : 0 ≤ acde X Y U V c - cdea X Y U V c := by
      rw [hda]
      exact mul_nonneg (by linarith) h
    linarith [hown.1]
  have hDD : (c + 2) * (1 + V * X) - 2 * X * (2 + c * U * V) < 0 := by
    by_contra h
    push_neg at h
    have hdd := dd_eq X Y U V c
    have hnonneg : 0 ≤ deac X Y U V c - cdea X Y U V c := by
      rw [hdd]
      exact mul_nonneg (by linarith) h
    linarith [hown.2.1]
  have hid : X * (-U * V * Y * (c + 2) + 2 * U * V * c - V * (c + 2) + 4)
      + ((c + 2) * (1 + V * X) - 2 * X * (2 + c * U * V))
      = (c + 2) * (1 - X * Y * U * V) := by ring
  have hlt : (c + 2) * (1 - X * Y * U * V) < 0 := by
    rw [← hid]
    have h1 : X * (-U * V * Y * (c + 2) + 2 * U * V * c - V * (c + 2) + 4) < 0 :=
      mul_neg_of_pos_of_neg hXpos hDA
    linarith
  have hprod : 1 < X * Y * U * V := by
    by_contra h
    push_neg at h
    have : 0 ≤ (c + 2) * (1 - X * Y * U * V) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  exact ⟨ha, hs1, hprod⟩

/-- `(1/2)^(s-m) * (3/2)^s = 2^m * (3/4)^s` for `m <= s`. -/
private theorem factor_s {m s : ℕ} (hs : m ≤ s) :
    (1 / 2 : ℝ) ^ (s - m) * (3 / 2 : ℝ) ^ s = 2 ^ m * (3 / 4 : ℝ) ^ s := by
  have h1 : (3 / 2 : ℝ) ^ s = (3 / 2 : ℝ) ^ (s - m) * (3 / 2 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  have h2 : (3 / 4 : ℝ) ^ s = (3 / 4 : ℝ) ^ (s - m) * (3 / 4 : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hs]
  rw [h1, h2]
  have h3 : (1 / 2 : ℝ) ^ (s - m) * (3 / 2 : ℝ) ^ (s - m) = (3 / 4 : ℝ) ^ (s - m) := by
    rw [← mul_pow]; norm_num
  have h4 : (3 / 2 : ℝ) ^ m = 2 ^ m * (3 / 4 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (s - m) * ((3 / 2 : ℝ) ^ (s - m) * (3 / 2 : ℝ) ^ m)
      = ((1 / 2 : ℝ) ^ (s - m) * (3 / 2 : ℝ) ^ (s - m)) * (3 / 2 : ℝ) ^ m := by ring
    _ = (3 / 4 : ℝ) ^ (s - m) * (2 ^ m * (3 / 4 : ℝ) ^ m) := by rw [h3, h4]
    _ = 2 ^ m * ((3 / 4 : ℝ) ^ (s - m) * (3 / 4 : ℝ) ^ m) := by ring

/-- `(1/2)^a * (3/2)^d = (3/4)^a * (3/2)^(d-a)` for `a <= d`. -/
private theorem factor_d {a d : ℕ} (had : a ≤ d) :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d = (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a) := by
  have h1 : (3 / 2 : ℝ) ^ d = (3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a) := by
    rw [← pow_add, Nat.add_sub_cancel' had]
  rw [h1]
  have h3 : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a = (3 / 4 : ℝ) ^ a := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ a * ((3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a))
      = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) * (3 / 2 : ℝ) ^ (d - a) := by ring
    _ = (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a) := by rw [h3]

/-- `(1/2)^a * (3/2)^d = (3/4)^d * (1/2)^(a-d)` for `d <= a`. -/
private theorem factor_d' {a d : ℕ} (hda : d ≤ a) :
    (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d = (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by
  have h1 : (1 / 2 : ℝ) ^ a = (1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by
    rw [← pow_add, Nat.add_sub_cancel' hda]
  rw [h1]
  have h3 : (1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d = (3 / 4 : ℝ) ^ d := by
    rw [← mul_pow]; norm_num
  calc ((1 / 2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) * (3 / 2 : ℝ) ^ d
      = ((1 / 2 : ℝ) ^ d * (3 / 2 : ℝ) ^ d) * (1 / 2 : ℝ) ^ (a - d) := by ring
    _ = (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) := by rw [h3]

/-- DM tail: if `d - a` is large and `c` is above the first-component
threshold, the ACDE partner at `t = s + a` already beats CDEA. -/
private theorem tail_bound {m s a d : ℕ} {c clo T0 : ℝ}
    (hs : m ≤ s) (ha : 1 ≤ a) (had : a ≤ d) (hc0 : 0 < c)
    (hclo : clo ≤ c) (hT : T0 ≤ (3 / 2 : ℝ) ^ (d - a))
    (hcore : 0 < clo * (T0 - 1) - 2) (hT0 : 1 < T0) (hw : Wins m s a d c) : False := by
  set X : ℝ := (1 / 2 : ℝ) ^ a with hXdef
  set Y : ℝ := (1 / 2 : ℝ) ^ (s - m) with hYdef
  set P : ℝ := (3 / 2 : ℝ) ^ a with hPdef
  set T : ℝ := (3 / 2 : ℝ) ^ (d - a) with hTdef
  set V : ℝ := (3 / 2 : ℝ) ^ s with hVdef
  have hXpos : 0 < X := by positivity
  have hVpos : 0 < V := by positivity
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hXle : X ≤ 1 / 2 := by
    rw [hXdef]
    calc (1 / 2 : ℝ) ^ a ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 1 / 2 := by norm_num
  have hpart := (hw (s + a) (by omega) (by simp; omega)).1
  -- simplify partner parameters
  have e1 : s + a - (s + a) = 0 := by omega
  have e2 : s + a - m = a + (s - m) := by omega
  have e3 : s + d - (s + a) = d - a := by omega
  rw [e1, e2, e3, pow_add, pow_add] at hpart
  -- own U = P * T
  have hU : (3 / 2 : ℝ) ^ d = P * T := by
    rw [hPdef, hTdef, ← pow_add, Nat.add_sub_cancel' had]
  rw [hU, ← hXdef, ← hYdef, ← hVdef, ← hPdef, ← hTdef] at hpart
  simp only [pow_zero] at hpart
  -- partner Y = X * Y, partner V = V * P (pow_add order)
  have hDM : acde 1 (X * Y) T (V * P) c - cdea X Y (P * T) V c
      = V * P * (2 * c * (1 - X) * T - (c + 2)) + V * X * (c + 2)
        + 4 * (1 - X) := by
    unfold acde cdea; ring
  have hcore2 : 0 ≤ 2 * c * (1 - X) * T - (c + 2) := by
    have hTpos : 0 < T := by positivity
    have h1 : c * T ≤ 2 * c * (1 - X) * T := by
      have h2 : (1 : ℝ) ≤ 2 * (1 - X) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h2 (mul_pos hc0 hTpos).le]
    have h3 : clo * (T0 - 1) ≤ c * (T - 1) := by
      apply mul_le_mul hclo _ _ hc0.le
      · linarith [hT]
      · linarith [hT0]
    nlinarith
  have hnonneg : 0 ≤ acde 1 (X * Y) T (V * P) c - cdea X Y (P * T) V c := by
    rw [hDM]
    have h1 : 0 ≤ V * P * (2 * c * (1 - X) * T - (c + 2)) :=
      mul_nonneg (mul_nonneg hVpos.le (by linarith)) hcore2
    have h2 : 0 ≤ V * X * (c + 2) := by positivity
    linarith
  -- hpart : cdea X Y (P*T) V c > acde 1 (X*Y) T (V*P) c  (up to factor order)
  have hpart' : cdea X Y (P * T) V c > acde 1 (X * Y) T (V * P) c := by
    convert hpart using 2 <;> ring
  linarith

/-- Finite box for delta = -1 above the first component. -/
private theorem box_one {s a d : ℕ} {c : ℝ}
    (hs : 1 ≤ s) (hc0 : 0 < c) (hclo : 608 / 1755 ≤ c)
    (hw : Wins 1 s a d c) :
    2 ≤ s ∧ 1 ≤ a ∧ a ≤ d ∧ d - a ≤ 4 ∧ s + a ≤ 8 := by
  obtain ⟨ha, hs1, hprod⟩ := own_consequences hs hc0 hw
  have had : a ≤ d := by
    by_contra h
    push_neg at h
    -- prod = (2*(3/4)^s) * ((3/4)^d * (1/2)^(a-d)) <= (9/8)*(1/2)
    have hfact : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s
        = (2 * (3 / 4 : ℝ) ^ s) * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) := by
      have h1 := factor_s (m := 1) hs
      have h2 := factor_d' (le_of_lt h)
      calc (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) ^ d
            * (3 / 2 : ℝ) ^ s
          = ((1 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) ^ s)
            * ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d) := by ring
        _ = (2 ^ 1 * (3 / 4 : ℝ) ^ s)
            * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) := by rw [h1, h2]
        _ = (2 * (3 / 4 : ℝ) ^ s)
            * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) := by norm_num
    have hb1 : 2 * (3 / 4 : ℝ) ^ s ≤ 9 / 8 := by
      have : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
      nlinarith
    have hb2 : (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
      have h3 : (3 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h4 : (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (a - d) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      calc (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)
          ≤ 1 * (1 / 2) := mul_le_mul h3 h4 (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    rw [hfact] at hprod
    have : (2 * (3 / 4 : ℝ) ^ s) * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d))
        ≤ (9 / 8) * (1 / 2) :=
      mul_le_mul hb1 hb2 (by positivity) (by norm_num)
    nlinarith
  have ht : d - a ≤ 4 := by
    by_contra h
    push_neg at h
    exact tail_bound hs ha had hc0 hclo
      (clo := 608 / 1755) (T0 := 243 / 32)
      (by
        calc (243 / 32 : ℝ) = (3 / 2 : ℝ) ^ 5 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (d - a) :=
              pow_le_pow_right₀ (by norm_num) h)
      (by norm_num) (by norm_num) hw
  have hsa : s + a ≤ 8 := by
    by_contra h
    push_neg at h
    have hfact : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s
        = 2 * (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a) := by
      have h1 := factor_s (m := 1) hs
      have h2 := factor_d had
      calc (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) ^ d
            * (3 / 2 : ℝ) ^ s
          = ((1 / 2 : ℝ) ^ (s - 1) * (3 / 2 : ℝ) ^ s)
            * ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d) := by ring
        _ = (2 ^ 1 * (3 / 4 : ℝ) ^ s)
            * ((3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a)) := by rw [h1, h2]
        _ = 2 * (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a) := by
            rw [pow_add]; ring
    have hb1 : (3 / 4 : ℝ) ^ (s + a) ≤ (3 / 4 : ℝ) ^ 9 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    have hb2 : (3 / 2 : ℝ) ^ (d - a) ≤ (3 / 2 : ℝ) ^ 4 :=
      pow_le_pow_right₀ (by norm_num) ht
    rw [hfact] at hprod
    have hle : 2 * (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a)
        ≤ 2 * (3 / 4 : ℝ) ^ 9 * (3 / 2 : ℝ) ^ 4 := by
      apply mul_le_mul _ hb2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hb1 (by norm_num)
    norm_num at hle
    nlinarith
  exact ⟨hs1, ha, had, ht, hsa⟩

/-- Finite box for delta = -2 above the first component. -/
private theorem box_two {s a d : ℕ} {c : ℝ}
    (hs : 2 ≤ s) (hc0 : 0 < c) (hclo : 16 / 27 ≤ c)
    (hw : Wins 2 s a d c) :
    3 ≤ s ∧ 1 ≤ a ∧ a ≤ d ∧ d - a ≤ 3 ∧ s + a ≤ 9 := by
  obtain ⟨ha, hs1, hprod⟩ := own_consequences hs hc0 hw
  have had : a ≤ d := by
    by_contra h
    push_neg at h
    have hfact : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 2) * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s
        = (4 * (3 / 4 : ℝ) ^ s) * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) := by
      have h1 := factor_s (m := 2) hs
      have h2 := factor_d' (le_of_lt h)
      calc (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 2) * (3 / 2 : ℝ) ^ d
            * (3 / 2 : ℝ) ^ s
          = ((1 / 2 : ℝ) ^ (s - 2) * (3 / 2 : ℝ) ^ s)
            * ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d) := by ring
        _ = (2 ^ 2 * (3 / 4 : ℝ) ^ s)
            * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) := by rw [h1, h2]
        _ = (4 * (3 / 4 : ℝ) ^ s)
            * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)) := by norm_num
    have hb1 : 4 * (3 / 4 : ℝ) ^ s ≤ 27 / 16 := by
      have : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hs1
      nlinarith
    have hb2 : (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
      have h3 : (3 / 4 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h4 : (1 / 2 : ℝ) ^ (a - d) ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ (a - d) ≤ (1 / 2 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 2 := by norm_num
      calc (3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d)
          ≤ 1 * (1 / 2) := mul_le_mul h3 h4 (by positivity) (by norm_num)
        _ = 1 / 2 := by norm_num
    rw [hfact] at hprod
    have : (4 * (3 / 4 : ℝ) ^ s) * ((3 / 4 : ℝ) ^ d * (1 / 2 : ℝ) ^ (a - d))
        ≤ (27 / 16) * (1 / 2) :=
      mul_le_mul hb1 hb2 (by positivity) (by norm_num)
    nlinarith
  have ht : d - a ≤ 3 := by
    by_contra h
    push_neg at h
    exact tail_bound hs ha had hc0 hclo
      (clo := 16 / 27) (T0 := 81 / 16)
      (by
        calc (81 / 16 : ℝ) = (3 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ (d - a) :=
              pow_le_pow_right₀ (by norm_num) h)
      (by norm_num) (by norm_num) hw
  have hsa : s + a ≤ 9 := by
    by_contra h
    push_neg at h
    have hfact : (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 2) * (3 / 2 : ℝ) ^ d
        * (3 / 2 : ℝ) ^ s
        = 4 * (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a) := by
      have h1 := factor_s (m := 2) hs
      have h2 := factor_d had
      calc (1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (s - 2) * (3 / 2 : ℝ) ^ d
            * (3 / 2 : ℝ) ^ s
          = ((1 / 2 : ℝ) ^ (s - 2) * (3 / 2 : ℝ) ^ s)
            * ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ d) := by ring
        _ = (2 ^ 2 * (3 / 4 : ℝ) ^ s)
            * ((3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ (d - a)) := by rw [h1, h2]
        _ = 4 * (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a) := by
            rw [pow_add]; ring
    have hb1 : (3 / 4 : ℝ) ^ (s + a) ≤ (3 / 4 : ℝ) ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    have hb2 : (3 / 2 : ℝ) ^ (d - a) ≤ (3 / 2 : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) ht
    rw [hfact] at hprod
    have hle : 4 * (3 / 4 : ℝ) ^ (s + a) * (3 / 2 : ℝ) ^ (d - a)
        ≤ 4 * (3 / 4 : ℝ) ^ 10 * (3 / 2 : ℝ) ^ 3 := by
      apply mul_le_mul _ hb2 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hb1 (by norm_num)
    norm_num at hle
    nlinarith
  exact ⟨hs1, ha, had, ht, hsa⟩


set_option maxHeartbeats 6400000 in
private theorem comp_of_box_one {s a d : ℕ} {c : ℝ}
    (hs : 2 ≤ s) (ha : 1 ≤ a) (had : a ≤ d) (ht : d - a ≤ 4)
    (hsa : s + a ≤ 8) (hc0 : 0 < c) (hc2 : c < 2)
    (hw : Wins 1 s a d c) : CompOne c := by
  have hs' : s ≤ 7 := by omega
  interval_cases s
  · have ha' : a ≤ 6 := by omega
    interval_cases a
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (2,1,1)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 2 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,1,2)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inr (Or.inr (Or.inr (⟨by linarith, by linarith⟩)))
      · -- (2,1,3)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · -- (2,1,4)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (2,1,5)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (2,2,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,2,4)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,2,5)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,2,6)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (2,3,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,3,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,3,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,3,6)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,3,7)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 8 := by omega
      interval_cases d
      · -- (2,4,4)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,4,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,4,6)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,4,7)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,4,8)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 9 := by omega
      interval_cases d
      · -- (2,5,5)
        have hlo := (hw 1 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,5,6)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,5,7)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,5,8)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,5,9)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 10 := by omega
      interval_cases d
      · -- (2,6,6)
        have hlo := (hw 1 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,6,7)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,6,8)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,6,9)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (2,6,10)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 5 := by omega
    interval_cases a
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (3,1,1)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,1,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,1,3)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
      · -- (3,1,4)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (3,1,5)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (3,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,2,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,2,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (3,2,6)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (3,3,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,6)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,7)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 8 := by omega
      interval_cases d
      · -- (3,4,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,5)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,6)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,7)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,8)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 9 := by omega
      interval_cases d
      · -- (3,5,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,6)
        have hlo := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,7)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,8)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,9)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 4 := by omega
    interval_cases a
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (4,1,1)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,1,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,1,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · -- (4,1,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (4,1,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (4,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,2,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,2,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (4,2,6)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (4,3,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,6)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,7)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 8 := by omega
      interval_cases d
      · -- (4,4,4)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,5)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,6)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,7)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,8)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 3 := by omega
    interval_cases a
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (5,1,1)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,1,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,1,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,1,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (5,1,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (5,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,2,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,2,5)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,2,6)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (5,3,3)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,6)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,7)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 2 := by omega
    interval_cases a
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (6,1,1)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,5)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (6,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,5)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,6)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompOne
        exact Or.inl ⟨by linarith, by linarith⟩
  · have ha' : a ≤ 1 := by omega
    interval_cases a
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (7,1,1)
        have hlo := (hw 2 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,5)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith

set_option maxHeartbeats 6400000 in
private theorem comp_of_box_two {s a d : ℕ} {c : ℝ}
    (hs : 3 ≤ s) (ha : 1 ≤ a) (had : a ≤ d) (ht : d - a ≤ 3)
    (hsa : s + a ≤ 9) (hc0 : 0 < c) (hc2 : c < 2)
    (hw : Wins 2 s a d c) : CompTwo c := by
  have hs' : s ≤ 8 := by omega
  interval_cases s
  · have ha' : a ≤ 6 := by omega
    interval_cases a
    · have hd2 : d ≤ 4 := by omega
      interval_cases d
      · -- (3,1,1)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inr (Or.inr (⟨by linarith, by linarith⟩))
      · -- (3,1,2)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · -- (3,1,3)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (3,1,4)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (3,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 3 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,2,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (3,2,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (3,3,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,3,6)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (3,4,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,5)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,6)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,4,7)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 8 := by omega
      interval_cases d
      · -- (3,5,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 7 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,6)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,7)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,5,8)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 9 := by omega
      interval_cases d
      · -- (3,6,6)
        have hlo := (hw 3 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 9 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,6,7)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,6,8)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 9 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (3,6,9)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 9 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 5 := by omega
    interval_cases a
    · have hd2 : d ≤ 4 := by omega
      interval_cases d
      · -- (4,1,1)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,1,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
      · -- (4,1,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (4,1,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (4,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,2,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (4,2,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (4,2,5)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (4,3,3)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,5)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,3,6)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (4,4,4)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,5)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,6)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,4,7)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 8 := by omega
      interval_cases d
      · -- (4,5,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,5,6)
        have hlo := (hw 9 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,5,7)
        have hlo := (hw 9 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (4,5,8)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 8 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 4 := by omega
    interval_cases a
    · have hd2 : d ≤ 4 := by omega
      interval_cases d
      · -- (5,1,1)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,1,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,1,3)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (5,1,4)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (5,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,2,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,2,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
      · -- (5,2,5)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (5,3,3)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,3,6)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 7 := by omega
      interval_cases d
      · -- (5,4,4)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,4,5)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,4,6)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (5,4,7)
        have hlo := (hw 7 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 3 := by omega
    interval_cases a
    · have hd2 : d ≤ 4 := by omega
      interval_cases d
      · -- (6,1,1)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 4 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,1,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (6,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,2,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
    · have hd2 : d ≤ 6 := by omega
      interval_cases d
      · -- (6,3,3)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,3,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,3,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hhi; norm_num at hhi
        exfalso; linarith
      · -- (6,3,6)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        unfold CompTwo
        exact Or.inl ⟨by linarith, by linarith⟩
  · have ha' : a ≤ 2 := by omega
    interval_cases a
    · have hd2 : d ≤ 4 := by omega
      interval_cases d
      · -- (7,1,1)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,1,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.1
        unfold cdea deac at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
    · have hd2 : d ≤ 5 := by omega
      interval_cases d
      · -- (7,2,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,2,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,2,4)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (7,2,5)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
  · have ha' : a ≤ 1 := by omega
    interval_cases a
    · have hd2 : d ≤ 4 := by omega
      interval_cases d
      · -- (8,1,1)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (8,1,2)
        have hlo := (hw 4 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 5 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (8,1,3)
        have hlo := (hw 5 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith
      · -- (8,1,4)
        have hlo := (hw 6 (by norm_num) (by norm_num)).2.2
        unfold cdea eacd at hlo; norm_num at hlo
        have hhi := (hw 6 (by norm_num) (by norm_num)).1
        unfold cdea acde at hhi; norm_num at hhi
        exfalso; linarith

private theorem wins_chain_1_3_1_4 {c : ℝ}
    (hlo : 432/1843 < c) (hhi : c < 608/1755) : Wins 1 3 1 4 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 4 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_1_4_1_5 {c : ℝ}
    (hlo : 2592/17875 < c) (hhi : c < 64454/274509) : Wins 1 4 1 5 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 5 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_1_4_1_3 {c : ℝ}
    (hlo : 648/1735 < c) (hhi : c < 10646/27621) : Wins 1 4 1 3 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 5 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_1_3_1_3 {c : ℝ}
    (hlo : 216/557 < c) (hhi : c < 2162/4239) : Wins 1 3 1 3 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 4 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_1_2_1_2 {c : ℝ}
    (hlo : 36/47 < c) (hhi : c < 8/9) : Wins 1 2 1 2 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 3 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_2_3_1_3 {c : ℝ}
    (hlo : 216/557 < c) (hhi : c < 16/27) : Wins 2 3 1 3 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 4 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_2_4_1_4 {c : ℝ}
    (hlo : 1296/5657 < c) (hhi : c < 32/81) : Wins 2 4 1 4 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 5 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_2_4_1_5 {c : ℝ}
    (hlo : 2592/17875 < c) (hhi : c < 4160/17091) : Wins 2 4 1 5 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 5 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_2_4_1_2 {c : ℝ}
    (hlo : 324/503 < c) (hhi : c < 3026/3807) : Wins 2 4 1 2 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 5 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_2_3_1_2 {c : ℝ}
    (hlo : 108/157 < c) (hhi : c < 152/135) : Wins 2 3 1 2 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 4 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith

private theorem wins_chain_2_3_1_1 {c : ℝ}
    (hlo : 27/19 < c) (hhi : c < 50/27) : Wins 2 3 1 1 c := by
  intro t ht1 ht2
  have ht2' : t ≤ 4 := by simpa using ht2
  interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
    unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> linarith


/-- The `s=4, a=1, d>=6` family wins on `(lo_d, hi_d)`. -/
private theorem wins_family {m d : ℕ} {c : ℝ}
    (hm : m = 1 ∨ m = 2) (hd : 6 ≤ d) (hc0 : 0 < c)
    (hlo : 162 / (162 * (3 / 2 : ℝ) ^ d - 113) < c)
    (hhi : c < 130 / (81 * ((3 / 2 : ℝ) ^ d - 1))) :
    Wins m 4 1 d c := by
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  have hU : 729 / 64 ≤ U := by
    rw [hUdef]
    calc (729 / 64 : ℝ) = (3 / 2 : ℝ) ^ 6 := by norm_num
      _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hUpos : 0 < U := by linarith
  have hA : 162 + 113 * c < 162 * (c * U) := by
    have hden : (0 : ℝ) < 162 * U - 113 := by linarith
    have h := (div_lt_iff₀ hden).mp hlo
    nlinarith [h]
  have hB : 81 * (c * U) - 81 * c < 130 := by
    have hden : (0 : ℝ) < 81 * (U - 1) := by linarith
    have h := (lt_div_iff₀ hden).mp hhi
    nlinarith [h]
  have hWge : 729 / 64 * c ≤ c * U := by
    have h := mul_le_mul_of_nonneg_left hU hc0.le
    nlinarith [h]
  have hUm1 : (3 / 2 : ℝ) ^ (d - 1) = (2 / 3) * U := by
    have h1 : (3 / 2 : ℝ) ^ d = (3 / 2 : ℝ) ^ (d - 1) * (3 / 2) := by
      calc (3 / 2 : ℝ) ^ d = (3 / 2 : ℝ) ^ ((d - 1) + 1) := by
            congr 1; omega
        _ = (3 / 2 : ℝ) ^ (d - 1) * (3 / 2) := by rw [pow_succ']; ring
    rw [← hUdef] at h1
    linarith [h1]
  intro t ht1 ht2
  have ht2' : t ≤ 5 := by
    have : t ≤ min (4 + 1) (4 + d) := ht2
    omega
  rcases hm with rfl | rfl
  · interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
      (first
        | rw [show 4 + d - 1 = d + 3 by omega, pow_add, ← hUdef]
        | rw [show 4 + d - 2 = d + 2 by omega, pow_add, ← hUdef]
        | rw [show 4 + d - 3 = d + 1 by omega, pow_add, ← hUdef]
        | rw [show 4 + d - 4 = d by omega, ← hUdef]
        | rw [show 4 + d - 5 = d - 1 by omega, hUm1]) <;>
      unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> ring_nf <;> linarith [hA, hB, hU, hc0, hWge]
  · interval_cases t <;> refine ⟨?_, ?_, ?_⟩ <;>
      (first
        | rw [show 4 + d - 2 = d + 2 by omega, pow_add, ← hUdef]
        | rw [show 4 + d - 3 = d + 1 by omega, pow_add, ← hUdef]
        | rw [show 4 + d - 4 = d by omega, ← hUdef]
        | rw [show 4 + d - 5 = d - 1 by omega, hUm1]) <;>
      unfold cdea <;> (try unfold acde) <;> (try unfold deac) <;> (try unfold eacd) <;> norm_num <;> ring_nf <;> linarith [hA, hB, hU, hc0, hWge]

/-- Some family member wins for every small `c > 0`. -/
private theorem exists_family {m : ℕ} {c : ℝ}
    (hm : m = 1 ∨ m = 2) (hc0 : 0 < c) (hc : c < 1664 / 10773) :
    ∃ d : ℕ, 6 ≤ d ∧ Wins m 4 1 d c := by
  have hex : ∃ d : ℕ, 6 ≤ d ∧ 1 / c + 113 / 162 < (3 / 2 : ℝ) ^ d := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / c + 113 / 162)
      (show (1 : ℝ) < 3 / 2 by norm_num)
    refine ⟨max n 6, le_max_right _ _, ?_⟩
    calc 1 / c + 113 / 162 < (3 / 2 : ℝ) ^ n := hn
      _ ≤ (3 / 2 : ℝ) ^ (max n 6) :=
          pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  set d := Nat.find hex with hddef
  obtain ⟨hd6, hdU⟩ := Nat.find_spec hex
  set U : ℝ := (3 / 2 : ℝ) ^ d with hUdef
  have hUpos : 0 < U := by positivity
  have hcU : 1 + 113 * c / 162 < c * U := by
    have h := mul_lt_mul_of_pos_left hdU hc0
    have h2 : c * (1 / c + 113 / 162) = 1 + 113 * c / 162 := by
      field_simp
    rw [h2] at h
    exact h
  have hlo : 162 / (162 * U - 113) < c := by
    have hden : (0 : ℝ) < 162 * U - 113 := by
      have hU6 : (729 / 64 : ℝ) ≤ U := by
        rw [hUdef]
        calc (729 / 64 : ℝ) = (3 / 2 : ℝ) ^ 6 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd6
      linarith
    rw [div_lt_iff₀ hden]
    nlinarith [hcU]
  have hhi : c < 130 / (81 * (U - 1)) := by
    have hU6 : (729 / 64 : ℝ) ≤ U := by
      rw [hUdef]
      calc (729 / 64 : ℝ) = (3 / 2 : ℝ) ^ 6 := by norm_num
        _ ≤ (3 / 2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd6
    have hden : (0 : ℝ) < 81 * (U - 1) := by linarith
    rw [lt_div_iff₀ hden]
    by_cases hd_eq : d = 6
    · have hUeq : U = 729 / 64 := by
        rw [hUdef, hd_eq]; norm_num
      rw [hUeq]
      nlinarith [hc]
    · have hd7 : 7 ≤ d := by omega
      have hmin : ¬ (1 / c + 113 / 162 < (3 / 2 : ℝ) ^ (d - 1)) := by
        intro hlt
        exact Nat.find_min hex (show d - 1 < d by omega) ⟨by omega, hlt⟩
      push_neg at hmin
      have hUeq : U = (3 / 2) * (3 / 2 : ℝ) ^ (d - 1) := by
        rw [hUdef, ← pow_succ']
        congr 1
        omega
      have hcU2 : c * U ≤ 3 / 2 + 113 * c / 108 := by
        have h1 : c * U ≤ c * ((3 / 2) * (1 / c + 113 / 162)) := by
          rw [hUeq]
          apply mul_le_mul_of_nonneg_left _ hc0.le
          nlinarith [hmin]
        have h2 : c * ((3 / 2) * (1 / c + 113 / 162)) = 3 / 2 + 113 * c / 108 := by
          field_simp
          ring_nf
        linarith [h1, h2.le]
      nlinarith [hcU2, hc, hc0]
  exact ⟨d, hd6, wins_family hm hd6 hc0 hlo hhi⟩



/-- Delta = -1 classification. -/
theorem exists_wins_one_iff {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    (∃ s a d : ℕ, 1 ≤ s ∧ Wins 1 s a d c) ↔ CompOne c := by
  constructor
  · rintro ⟨s, a, d, hs, hw⟩
    by_cases hsmall : c < 608 / 1755
    · exact Or.inl ⟨hc0, hsmall⟩
    · push_neg at hsmall
      obtain ⟨hs1, ha, had, ht, hsa⟩ := box_one hs hc0 hsmall hw
      exact comp_of_box_one hs1 ha had ht hsa hc0 hc2 hw
  · intro hcomp
    rcases hcomp with ⟨-, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · by_cases hfam : c < 1664 / 10773
      · obtain ⟨d, hd6, hw⟩ := exists_family (Or.inl rfl) hc0 hfam
        exact ⟨4, 1, d, by norm_num, hw⟩
      · push_neg at hfam
        by_cases hmid : c < 64454 / 274509
        · exact ⟨4, 1, 5, by norm_num,
            wins_chain_1_4_1_5 (by linarith) hmid⟩
        · push_neg at hmid
          exact ⟨3, 1, 4, by norm_num,
            wins_chain_1_3_1_4 (by linarith) hhi⟩
    · exact ⟨4, 1, 3, by norm_num, wins_chain_1_4_1_3 hlo hhi⟩
    · exact ⟨3, 1, 3, by norm_num, wins_chain_1_3_1_3 hlo hhi⟩
    · exact ⟨2, 1, 2, by norm_num, wins_chain_1_2_1_2 hlo hhi⟩

/-- Delta = -2 classification. -/
theorem exists_wins_two_iff {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    (∃ s a d : ℕ, 2 ≤ s ∧ Wins 2 s a d c) ↔ CompTwo c := by
  constructor
  · rintro ⟨s, a, d, hs, hw⟩
    by_cases hsmall : c < 16 / 27
    · exact Or.inl ⟨hc0, hsmall⟩
    · push_neg at hsmall
      obtain ⟨hs1, ha, had, ht, hsa⟩ := box_two hs hc0 hsmall hw
      exact comp_of_box_two hs1 ha had ht hsa hc0 hc2 hw
  · intro hcomp
    rcases hcomp with ⟨-, hhi⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · by_cases hfam : c < 1664 / 10773
      · obtain ⟨d, hd6, hw⟩ := exists_family (Or.inr rfl) hc0 hfam
        exact ⟨4, 1, d, by norm_num, hw⟩
      · push_neg at hfam
        by_cases hmid : c < 4160 / 17091
        · exact ⟨4, 1, 5, by norm_num,
            wins_chain_2_4_1_5 (by linarith) hmid⟩
        · push_neg at hmid
          by_cases hmid2 : c < 32 / 81
          · exact ⟨4, 1, 4, by norm_num,
              wins_chain_2_4_1_4 (by linarith) hmid2⟩
          · push_neg at hmid2
            exact ⟨3, 1, 3, by norm_num,
              wins_chain_2_3_1_3 (by linarith) hhi⟩
    · by_cases hmid : c < 3026 / 3807
      · exact ⟨4, 1, 2, by norm_num, wins_chain_2_4_1_2 hlo hmid⟩
      · push_neg at hmid
        exact ⟨3, 1, 2, by norm_num,
          wins_chain_2_3_1_2 (by linarith) hhi⟩
    · exact ⟨3, 1, 1, by norm_num, wins_chain_2_3_1_1 hlo hhi⟩

end CdeaWinningNeg12
