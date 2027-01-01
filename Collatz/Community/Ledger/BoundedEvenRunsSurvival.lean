import Collatz.Community.Ledger.ShortcutBasics

/-!
# Bounded even runs on S: survival of the third source (n-0aa4d8554e)

Part lean-11fb2192e4e6, survival half. With `a = h / 3`, `b = 2 * h / 15`, `n = 3 (a + b)`,
`s = 3 a`, the prefix `(001)^a` of `X = 3 ^ (h + 2) * w - 1` is the congruence
`5 X = 4 + 8 ^ a y`. Then `Z = 3 ^ (h - 2) * w - 1` satisfies `45 Z + 44 = 2 ^ s y'`, so `Z`
follows the rational orbit of `-44/45` through `s` steps: the preperiod `0010111101`
(`T^10 (1024 t + 932) = 729 t + 668`) and then the cycle `19/5 → 31/5 → 49/5 → 76/5 → 38/5`
(`11100`). In integers, `5 T^(10+5j) Z = 81 * 27 ^ j * 2 ^ (s - 10 - 5 j) * y' + 19`.
With `J = (s - 10) / 5`, one budget inequality (induction on `h` in steps of 60) gives
`2 ^ (m - 10 - 5 J) * 2 ^ (h - 2) * w < T^(10 + 5 J) Z`, and halving bounds cover every clock up
to the bit length. Only the prefix and `n + 4 ≤ m ≤ n + h / 12` are used, where
`m = Nat.log2 w + 1`.
-/

namespace CollatzConjecture.BoundedEvenRunsSurvival

open Function

/-- The ten-step preperiod of `-44/45`, in integer form. -/
theorem ten (t : ℕ) : shortcutStep^[10] (1024 * t + 932) = 729 * t + 668 := by
  have s1 : shortcutStep (1024 * t + 932) = 512 * t + 466 := by
    rw [show 1024 * t + 932 = 2 * (512 * t + 466) by ring, shortcutStep_two_mul]
  have s2 : shortcutStep (512 * t + 466) = 256 * t + 233 := by
    rw [show 512 * t + 466 = 2 * (256 * t + 233) by ring, shortcutStep_two_mul]
  have s3 : shortcutStep (256 * t + 233) = 384 * t + 350 := by
    rw [show 256 * t + 233 = 2 * (128 * t + 116) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s4 : shortcutStep (384 * t + 350) = 192 * t + 175 := by
    rw [show 384 * t + 350 = 2 * (192 * t + 175) by ring, shortcutStep_two_mul]
  have s5 : shortcutStep (192 * t + 175) = 288 * t + 263 := by
    rw [show 192 * t + 175 = 2 * (96 * t + 87) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s6 : shortcutStep (288 * t + 263) = 432 * t + 395 := by
    rw [show 288 * t + 263 = 2 * (144 * t + 131) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s7 : shortcutStep (432 * t + 395) = 648 * t + 593 := by
    rw [show 432 * t + 395 = 2 * (216 * t + 197) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s8 : shortcutStep (648 * t + 593) = 972 * t + 890 := by
    rw [show 648 * t + 593 = 2 * (324 * t + 296) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s9 : shortcutStep (972 * t + 890) = 486 * t + 445 := by
    rw [show 972 * t + 890 = 2 * (486 * t + 445) by ring, shortcutStep_two_mul]
  have s10 : shortcutStep (486 * t + 445) = 729 * t + 668 := by
    rw [show 486 * t + 445 = 2 * (243 * t + 222) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  simp only [iterate_succ_apply, iterate_zero_apply, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]

/-- From `45 Z + 44 = 2 ^ s y` with `s ≥ 10`: `5 T^10 Z = 81 * 2 ^ (s - 10) * y + 19`. -/
theorem ten_of {Z y s : ℕ} (hs : 10 ≤ s) (hZ : 45 * Z + 44 = 2 ^ s * y) :
    5 * shortcutStep^[10] Z = 81 * 2 ^ (s - 10) * y + 19 := by
  have e : 2 ^ s * y = 1024 * (2 ^ (s - 10) * y) := by
    rw [← mul_assoc, show (1024 : ℕ) = 2 ^ 10 by norm_num, ← pow_add,
      show 10 + (s - 10) = s by omega]
  rw [e] at hZ
  have hz : Z = 1024 * (Z / 1024) + 932 := by omega
  have hU : 2 ^ (s - 10) * y = 45 * (Z / 1024) + 41 := by omega
  rw [hz, ten, mul_assoc, hU]; ring

/-- One turn of the cycle `11100`: from `5 V = 32 K + 19` to `5 T^5 V = 27 K + 19`, with
`T^5 V < V`. -/
theorem turn {V K : ℕ} (hV : 5 * V = 32 * K + 19) :
    5 * shortcutStep^[5] V = 27 * K + 19 ∧ shortcutStep^[5] V < V := by
  have hq : V = 32 * (V / 32) + 23 := by omega
  set q := V / 32
  have t5 : shortcutStep^[5] V = 27 * q + 20 := by
    rw [hq]
    have a1 : shortcutStep (32 * q + 23) = 48 * q + 35 := by
      rw [show 32 * q + 23 = 2 * (16 * q + 11) + 1 by ring, shortcutStep_two_mul_add_one]; ring
    have a2 : shortcutStep (48 * q + 35) = 72 * q + 53 := by
      rw [show 48 * q + 35 = 2 * (24 * q + 17) + 1 by ring, shortcutStep_two_mul_add_one]; ring
    have a3 : shortcutStep (72 * q + 53) = 108 * q + 80 := by
      rw [show 72 * q + 53 = 2 * (36 * q + 26) + 1 by ring, shortcutStep_two_mul_add_one]; ring
    have a4 : shortcutStep (108 * q + 80) = 54 * q + 40 := by
      rw [show 108 * q + 80 = 2 * (54 * q + 40) by ring, shortcutStep_two_mul]
    have a5 : shortcutStep (54 * q + 40) = 27 * q + 20 := by
      rw [show 54 * q + 40 = 2 * (27 * q + 20) by ring, shortcutStep_two_mul]
    simp only [iterate_succ_apply, iterate_zero_apply, a1, a2, a3, a4, a5]
  rw [t5]; constructor <;> omega

/-- The cycle up to the clock `s`: `5 T^(10+5j) Z = 81 * 27 ^ j * 2 ^ (s - 10 - 5 j) * y + 19`,
and the block values decrease. -/
theorem blocks {Z y s : ℕ} (hs : 10 ≤ s) (hZ : 45 * Z + 44 = 2 ^ s * y) :
    ∀ j, 10 + 5 * j ≤ s →
      5 * shortcutStep^[10 + 5 * j] Z = 81 * 27 ^ j * 2 ^ (s - 10 - 5 * j) * y + 19 := by
  intro j
  induction j with
  | zero => intro _; simpa using ten_of hs hZ
  | succ j ih =>
    intro hj
    have p := ih (by omega)
    set K := 81 * 27 ^ j * 2 ^ (s - 10 - 5 * (j + 1)) * y
    have e : 81 * 27 ^ j * 2 ^ (s - 10 - 5 * j) * y = 32 * K := by
      simp only [K]
      rw [show s - 10 - 5 * j = (s - 10 - 5 * (j + 1)) + 5 by omega, pow_add]; ring
    rw [e] at p
    rw [show 10 + 5 * (j + 1) = 5 + (10 + 5 * j) by ring, iterate_add_apply, (turn p).1]
    simp only [K]; ring

/-- Block values decrease: `T^(10+5J) Z ≤ T^(10+5j) Z` for `j ≤ J`, `10 + 5 J ≤ s`. -/
theorem blocks_anti {Z y s : ℕ} (hs : 10 ≤ s) (hZ : 45 * Z + 44 = 2 ^ s * y) {J : ℕ}
    (hJ : 10 + 5 * J ≤ s) : ∀ j, j ≤ J →
      shortcutStep^[10 + 5 * J] Z ≤ shortcutStep^[10 + 5 * j] Z := by
  intro j hj
  induction J generalizing j with
  | zero => have : j = 0 := by omega
            subst this; exact le_rfl
  | succ J ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · have p := blocks hs hZ J (by omega)
      set K := 81 * 27 ^ J * 2 ^ (s - 10 - 5 * (J + 1)) * y
      have e : 81 * 27 ^ J * 2 ^ (s - 10 - 5 * J) * y = 32 * K := by
        simp only [K]
        rw [show s - 10 - 5 * J = (s - 10 - 5 * (J + 1)) + 5 by omega, pow_add]; ring
      rw [e] at p
      have dec := (turn p).2
      rw [← iterate_add_apply, show 5 + (10 + 5 * J) = 10 + 5 * (J + 1) by ring] at dec
      exact dec.le.trans (ih (by omega) j (by omega))

/-- One step of the survival budget: `h ↦ h + 60`. -/
theorem budget_step (H : ℕ)
    (p : 5 * 2 ^ (3 * (H / 3 + 2 * H / 15) + H / 12 + H - 2)
      ≤ 3564 * 27 ^ ((3 * (H / 3) - 10) / 5) * 3 ^ (H - 2)) (hH : 400 ≤ H) :
    5 * 2 ^ (3 * ((H + 60) / 3 + 2 * (H + 60) / 15) + (H + 60) / 12 + (H + 60) - 2)
      ≤ 3564 * 27 ^ ((3 * ((H + 60) / 3) - 10) / 5) * 3 ^ (H + 60 - 2) := by
  have i1 : (H + 60) / 3 = H / 3 + 20 := by omega
  have i2 : 2 * (H + 60) / 15 = 2 * H / 15 + 8 := by omega
  have i3 : (H + 60) / 12 = H / 12 + 5 := by omega
  have i4 : (3 * (H / 3 + 20) - 10) / 5 = (3 * (H / 3) - 10) / 5 + 12 := by omega
  rw [i1, i2, i3, i4]
  have e1 : 3 * (H / 3 + 20 + (2 * H / 15 + 8)) + (H / 12 + 5) + (H + 60) - 2
      = (3 * (H / 3 + 2 * H / 15) + H / 12 + H - 2) + 149 := by omega
  have e2 : H + 60 - 2 = (H - 2) + 60 := by omega
  rw [e1, e2]
  generalize 3 * (H / 3 + 2 * H / 15) + H / 12 + H - 2 = A at p ⊢
  generalize (3 * (H / 3) - 10) / 5 = B at p ⊢
  generalize H - 2 = C at p ⊢
  have c : (2 : ℕ) ^ 149 ≤ 27 ^ 12 * 3 ^ 60 := by norm_num
  calc 5 * 2 ^ (A + 149) = (5 * 2 ^ A) * 2 ^ 149 := by rw [pow_add]; ring
    _ ≤ (3564 * 27 ^ B * 3 ^ C) * (27 ^ 12 * 3 ^ 60) := Nat.mul_le_mul p c
    _ = 3564 * 27 ^ (B + 12) * 3 ^ (C + 60) := by rw [pow_add, pow_add]; ring

set_option exponentiation.threshold 2000 in
/-- The survival budget at the sixty base heights `400 ≤ h < 460`. -/
theorem budget_base {h : ℕ} (h1 : 400 ≤ h) (h2 : h < 460) :
    5 * 2 ^ (3 * (h / 3 + 2 * h / 15) + h / 12 + h - 2)
      ≤ 3564 * 27 ^ ((3 * (h / 3) - 10) / 5) * 3 ^ (h - 2) := by
  interval_cases h <;> norm_num

/-- The survival budget, for every `h ≥ 400`. -/
theorem budget {h : ℕ} (hh : 400 ≤ h) :
    5 * 2 ^ (3 * (h / 3 + 2 * h / 15) + h / 12 + h - 2)
      ≤ 3564 * 27 ^ ((3 * (h / 3) - 10) / 5) * 3 ^ (h - 2) := by
  have step : ∀ q, ∀ h0, 400 ≤ h0 → h0 < 460 →
      5 * 2 ^ (3 * ((h0 + 60 * q) / 3 + 2 * (h0 + 60 * q) / 15) + (h0 + 60 * q) / 12
        + (h0 + 60 * q) - 2)
      ≤ 3564 * 27 ^ ((3 * ((h0 + 60 * q) / 3) - 10) / 5) * 3 ^ (h0 + 60 * q - 2) := by
    intro q
    induction q with
    | zero => intro h0 h1 h2; simpa using budget_base h1 h2
    | succ q ih =>
      intro h0 h1 h2
      have := budget_step (h0 + 60 * q) (ih h0 h1 h2) (by omega)
      rwa [show h0 + 60 * q + 60 = h0 + 60 * (q + 1) by ring] at this
  have := step ((h - 400) / 60) (400 + (h - 400) % 60) (by omega) (by omega)
  rwa [show 400 + (h - 400) % 60 + 60 * ((h - 400) / 60) = h by omega] at this

/-- Survival of `Z = 3 ^ (h - 2) * w - 1` above `2 ^ (h - 2) * w` for `m` steps. -/
theorem tail {h w y m : ℕ} (hh : 400 ≤ h)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (hwlo : 2 ^ (m - 1) ≤ w)
    (mlo : 3 * (h / 3 + 2 * h / 15) + 4 ≤ m) (mhi : m ≤ 3 * (h / 3 + 2 * h / 15) + h / 12) :
    ∀ i, i ≤ m → 2 ^ (h - 2) * w ≤ shortcutStep^[i] (3 ^ (h - 2) * w - 1) := by
  intro i hi
  have wpos : 0 < w := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hwlo
  set s := 3 * (h / 3) with hs
  set Z := 3 ^ (h - 2) * w - 1 with hZdef
  have zpos : 1 ≤ 3 ^ (h - 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have p81 : 3 ^ (h + 2) = 81 * 3 ^ (h - 2) := by
    rw [show h + 2 = (h - 2) + 4 by omega, pow_add]; ring
  have e8 : 8 ^ (h / 3) = 2 ^ s := by rw [hs, pow_mul]; norm_num
  have h405 : 9 * (45 * Z + 44) = 2 ^ s * y := by
    rw [← e8]
    have : 5 * (3 ^ (h + 2) * w - 1) = 405 * (3 ^ (h - 2) * w) - 5 := by
      rw [p81]; have : 81 * 3 ^ (h - 2) * w = 81 * (3 ^ (h - 2) * w) := by ring
      omega
    omega
  have d9 : 9 ∣ y := by
    have cop : Nat.Coprime 9 (2 ^ s) := Nat.Coprime.pow_right _ (by norm_num)
    exact cop.dvd_of_dvd_mul_left ⟨45 * Z + 44, h405.symm⟩
  obtain ⟨y', rfl⟩ := d9
  have hZ : 45 * Z + 44 = 2 ^ s * y' := by
    have : 9 * (45 * Z + 44) = 9 * (2 ^ s * y') := by rw [h405]; ring
    omega
  have hs10 : 10 ≤ s := by omega
  set J := (s - 10) / 5 with hJ
  have hJs : 10 + 5 * J ≤ s := by omega
  -- the key inequality
  have B := budget hh
  have hsJ : (3 * (h / 3) - 10) / 5 = J := by rw [hJ, hs]
  rw [hsJ] at B
  have bl := blocks hs10 hZ J hJs
  set VJ := shortcutStep^[10 + 5 * J] Z
  have key : 2 ^ (m - 10 - 5 * J) * (2 ^ (h - 2) * w) < VJ := by
    -- 2^(10+5J) * (5 VJ) ≥ 81 * 27^J * (45 * 3^(h-2) w - 1)
    have m2 : 2 ^ (10 + 5 * J) * (81 * 27 ^ J * 2 ^ (s - 10 - 5 * J) * y')
        = 81 * 27 ^ J * (2 ^ s * y') := by
      rw [show 81 * 27 ^ J * (2 ^ s * y') = 81 * 27 ^ J * (2 ^ (10 + 5 * J + (s - 10 - 5 * J))
        * y') by rw [show 10 + 5 * J + (s - 10 - 5 * J) = s by omega], pow_add]; ring
    have zz : 2 ^ s * y' + 1 = 45 * (3 ^ (h - 2) * w) := by omega
    -- budget times w
    have Bw : 5 * 2 ^ (m + (h - 2)) * w ≤ 3564 * 27 ^ J * 3 ^ (h - 2) * w := by
      apply Nat.mul_le_mul_right
      refine le_trans ?_ B
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have small : 81 * 27 ^ J ≤ 81 * 27 ^ J * (3 ^ (h - 2) * w) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have big : 2 ^ (10 + 5 * J) * (5 * (2 ^ (m - 10 - 5 * J) * (2 ^ (h - 2) * w)))
        = 5 * 2 ^ (m + (h - 2)) * w := by
      rw [show m + (h - 2) = (10 + 5 * J) + (m - 10 - 5 * J) + (h - 2) by omega, pow_add,
        pow_add]; ring
    have lhsVJ : 2 ^ (10 + 5 * J) * (5 * VJ) = 81 * 27 ^ J * (2 ^ s * y') + 2 ^ (10 + 5 * J) * 19 := by
      rw [bl, mul_add, m2]
    have : 2 ^ (10 + 5 * J) * (5 * (2 ^ (m - 10 - 5 * J) * (2 ^ (h - 2) * w)))
        < 2 ^ (10 + 5 * J) * (5 * VJ) := by
      rw [big, lhsVJ]
      have e45 : 81 * 27 ^ J * (2 ^ s * y') + 81 * 27 ^ J = 3645 * 27 ^ J * (3 ^ (h - 2) * w) := by
        have : 81 * 27 ^ J * (2 ^ s * y' + 1) = 81 * 27 ^ J * (45 * (3 ^ (h - 2) * w)) := by
          rw [zz]
        nlinarith
      have e3564 : 3564 * 27 ^ J * 3 ^ (h - 2) * w + 81 * 27 ^ J * (3 ^ (h - 2) * w)
          = 3645 * 27 ^ J * (3 ^ (h - 2) * w) := by ring
      have pos : 0 < 2 ^ (10 + 5 * J) * 19 := by positivity
      omega
    have := Nat.lt_of_mul_lt_mul_left this
    omega
  have mJ : 20 + 5 * J ≤ m := by omega
  rcases le_or_gt i 10 with h10 | h10
  · -- before the cycle
    have up := shortcutIterate_le_two_pow_mul (10 - i) (shortcutStep^[i] Z)
    rw [← iterate_add_apply, show 10 - i + i = 10 by omega] at up
    have anti := blocks_anti hs10 hZ hJs 0 (Nat.zero_le _)
    simp only [Nat.mul_zero, Nat.add_zero] at anti
    have pw : 2 ^ (10 - i) ≤ 2 ^ (m - 10 - 5 * J) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have c1 : 2 ^ (10 - i) * (2 ^ (h - 2) * w) ≤ 2 ^ (m - 10 - 5 * J) * (2 ^ (h - 2) * w) :=
      Nat.mul_le_mul_right _ pw
    have : 2 ^ (10 - i) * (2 ^ (h - 2) * w) < 2 ^ (10 - i) * shortcutStep^[i] Z := by omega
    exact (Nat.lt_of_mul_lt_mul_left this).le
  rcases lt_or_ge i (10 + 5 * J) with hiJ | hiJ
  · -- inside the cycle, block j < J
    set j := (i - 10) / 5
    have hjJ : j < J := by omega
    have L := le_two_pow_mul_shortcutIterate (i - (10 + 5 * j)) (shortcutStep^[10 + 5 * j] Z)
    rw [← iterate_add_apply, show i - (10 + 5 * j) + (10 + 5 * j) = i by omega] at L
    have anti := blocks_anti hs10 hZ hJs j hjJ.le
    have pw : 2 ^ (i - (10 + 5 * j)) ≤ 2 ^ (m - 10 - 5 * J) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have c1 : 2 ^ (i - (10 + 5 * j)) * (2 ^ (h - 2) * w)
        ≤ 2 ^ (m - 10 - 5 * J) * (2 ^ (h - 2) * w) := Nat.mul_le_mul_right _ pw
    have : 2 ^ (i - (10 + 5 * j)) * (2 ^ (h - 2) * w)
        < 2 ^ (i - (10 + 5 * j)) * shortcutStep^[i] Z := by omega
    exact (Nat.lt_of_mul_lt_mul_left this).le
  · -- the free tail
    have L := le_two_pow_mul_shortcutIterate (i - (10 + 5 * J)) VJ
    rw [← iterate_add_apply, show i - (10 + 5 * J) + (10 + 5 * J) = i by omega] at L
    have pw : 2 ^ (i - (10 + 5 * J)) ≤ 2 ^ (m - 10 - 5 * J) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have c1 : 2 ^ (i - (10 + 5 * J)) * (2 ^ (h - 2) * w)
        ≤ 2 ^ (m - 10 - 5 * J) * (2 ^ (h - 2) * w) := Nat.mul_le_mul_right _ pw
    have : 2 ^ (i - (10 + 5 * J)) * (2 ^ (h - 2) * w)
        < 2 ^ (i - (10 + 5 * J)) * shortcutStep^[i] Z := by omega
    exact (Nat.lt_of_mul_lt_mul_left this).le

/-- **Survival.** Under the prefix `(001)^a` and `n + 4 ≤ Nat.log2 w + 1 ≤ n + h / 12`, the
source `2 ^ (h - 2) * w - 1` stays strictly above itself at every clock
`1 ≤ i ≤ h - 2 + (Nat.log2 w + 1)`. -/
theorem survives {h w y : ℕ} (hh : 400 ≤ h)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (mlo : 3 * (h / 3 + 2 * h / 15) + 4 ≤ Nat.log2 w + 1)
    (mhi : Nat.log2 w + 1 ≤ 3 * (h / 3 + 2 * h / 15) + h / 12) :
    ∀ i, 1 ≤ i → i ≤ h - 2 + (Nat.log2 w + 1) →
      2 ^ (h - 2) * w - 1 < shortcutStep^[i] (2 ^ (h - 2) * w - 1) := by
  intro i hi1 hi
  have wne : w ≠ 0 := by
    rintro rfl; simp at mlo
  have hwlo : 2 ^ (Nat.log2 w + 1 - 1) ≤ w := by
    rw [Nat.add_sub_cancel]; exact Nat.log2_self_le wne
  have wpos : 0 < w := Nat.pos_of_ne_zero wne
  rcases le_or_gt i (h - 2) with hih | hih
  · have e : 2 ^ (h - 2) * w = 2 ^ i * (2 ^ (h - 2 - i) * w) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [e, shortcutIterate_two_pow_mul_sub_one, ← e]
    have g : 2 ^ i < 3 ^ i := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have g2 : 2 ^ i * (2 ^ (h - 2 - i) * w) < 3 ^ i * (2 ^ (h - 2 - i) * w) :=
      Nat.mul_lt_mul_of_pos_right g (by positivity)
    rw [← e] at g2
    have : 0 < 2 ^ (h - 2) * w := by positivity
    omega
  · have z : shortcutStep^[h - 2] (2 ^ (h - 2) * w - 1) = 3 ^ (h - 2) * w - 1 :=
      shortcutIterate_two_pow_mul_sub_one _ _
    rw [show i = (i - (h - 2)) + (h - 2) by omega, iterate_add_apply, z]
    have := tail hh pre hwlo mlo mhi (i - (h - 2)) (by omega)
    exact lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) this

/-- The same in the part's spelling: with `v = 2 ^ h * w`, every clock up to
`Nat.log2 (v / 4 - 1) + 1` keeps `v / 4 - 1 ≤ T^i (v / 4 - 1)`. -/
theorem survives_part {h w y : ℕ} (hh : 400 ≤ h)
    (pre : 5 * (3 ^ (h + 2) * w - 1) = 4 + 8 ^ (h / 3) * y)
    (mlo : 3 * (h / 3 + 2 * h / 15) + 4 ≤ Nat.log2 w + 1)
    (mhi : Nat.log2 w + 1 ≤ 3 * (h / 3 + 2 * h / 15) + h / 12) :
    ∀ i, i ≤ Nat.log2 (2 ^ h * w / 4 - 1) + 1 →
      2 ^ h * w / 4 - 1 ≤ shortcutStep^[i] (2 ^ h * w / 4 - 1) := by
  have wne : w ≠ 0 := by
    rintro rfl; simp at mlo
  have q : 2 ^ h * w / 4 = 2 ^ (h - 2) * w := by
    have e : 2 ^ h = 2 ^ (h - 2) * 4 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [e, show 2 ^ (h - 2) * 4 * w = (2 ^ (h - 2) * w) * 4 by ring,
      Nat.mul_div_cancel _ (by norm_num)]
  rw [q]
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · apply le_of_lt
    apply survives hh pre mlo mhi i hi0
    refine hi.trans ?_
    -- log2 (2^(h-2) w - 1) + 1 ≤ h - 2 + (log2 w + 1)
    have hw : w < 2 ^ (Nat.log2 w + 1) := Nat.lt_log2_self
    have hlt : 2 ^ (h - 2) * w - 1 < 2 ^ (h - 2 + (Nat.log2 w + 1)) := by
      rw [pow_add]
      have : 2 ^ (h - 2) * w < 2 ^ (h - 2) * 2 ^ (Nat.log2 w + 1) :=
        Nat.mul_lt_mul_of_pos_left hw (by positivity)
      omega
    rcases Nat.eq_zero_or_pos (2 ^ (h - 2) * w - 1) with h0 | hpos
    · rw [h0]; simp; omega
    · have := (Nat.log2_lt hpos.ne').mpr hlt
      omega

#print axioms survives
#print axioms survives_part

end CollatzConjecture.BoundedEvenRunsSurvival
