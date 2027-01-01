import Collatz.Community.Ledger.ShortcutBasics

/-!
# Survival of the third source in the unbounded-clock family (lean-a69c07698e07)

Formalizes §2 of n-4ee0ace044. For `2 ^ r ∣ 3 ^ (h + 2) * w - 1`, `r + 11 ≤ m = Nat.size w`
and `2 ^ (h - 2 + m) ≤ 3 ^ (h - 3 + r / 2)`, the source `N₂ = 2 ^ (h - 2) * w - 1` stays
strictly above itself for its whole bit length.

Route: the odd run to `Z = 3 ^ (h - 2) * w - 1`; then `81 Z + 80 = 2 ^ r u` forces
`Z ≡ 176 (mod 2048)`, the eleven-step trace of `-80/81` gives `T^11 Z = 2 ^ (r - 11) u + 1`,
and the alternating cycle `1, 2` gives `T^(11+2j) Z = 3 ^ j 2 ^ (r - 11 - 2 j) u + 1`.
The halving tail after `r` is paid by `3 ^ (r/2 - 5) u ≥ 2 ^ (h - 2 + m - r) w`.
-/

namespace CollatzConjecture.UnboundedClockSurvival

open Function

/-- The eleven-step trace of `-80/81`, in integer form: `Z ≡ 176 (mod 2048)`. -/
theorem eleven (t : ℕ) : shortcutStep^[11] (2048 * t + 176) = 81 * t + 8 := by
  have s1 : shortcutStep (2048 * t + 176) = 1024 * t + 88 := by
    rw [show 2048 * t + 176 = 2 * (1024 * t + 88) by ring, shortcutStep_two_mul]
  have s2 : shortcutStep (1024 * t + 88) = 512 * t + 44 := by
    rw [show 1024 * t + 88 = 2 * (512 * t + 44) by ring, shortcutStep_two_mul]
  have s3 : shortcutStep (512 * t + 44) = 256 * t + 22 := by
    rw [show 512 * t + 44 = 2 * (256 * t + 22) by ring, shortcutStep_two_mul]
  have s4 : shortcutStep (256 * t + 22) = 128 * t + 11 := by
    rw [show 256 * t + 22 = 2 * (128 * t + 11) by ring, shortcutStep_two_mul]
  have s5 : shortcutStep (128 * t + 11) = 192 * t + 17 := by
    rw [show 128 * t + 11 = 2 * (64 * t + 5) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s6 : shortcutStep (192 * t + 17) = 288 * t + 26 := by
    rw [show 192 * t + 17 = 2 * (96 * t + 8) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s7 : shortcutStep (288 * t + 26) = 144 * t + 13 := by
    rw [show 288 * t + 26 = 2 * (144 * t + 13) by ring, shortcutStep_two_mul]
  have s8 : shortcutStep (144 * t + 13) = 216 * t + 20 := by
    rw [show 144 * t + 13 = 2 * (72 * t + 6) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  have s9 : shortcutStep (216 * t + 20) = 108 * t + 10 := by
    rw [show 216 * t + 20 = 2 * (108 * t + 10) by ring, shortcutStep_two_mul]
  have s10 : shortcutStep (108 * t + 10) = 54 * t + 5 := by
    rw [show 108 * t + 10 = 2 * (54 * t + 5) by ring, shortcutStep_two_mul]
  have s11 : shortcutStep (54 * t + 5) = 81 * t + 8 := by
    rw [show 54 * t + 5 = 2 * (27 * t + 2) + 1 by ring, shortcutStep_two_mul_add_one]; ring
  simp only [iterate_succ_apply, iterate_zero_apply, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10,
    s11]

/-- From `81 Z + 80 = 2 ^ r u` with `r ≥ 11`: `T^11 Z = 2 ^ (r - 11) u + 1`. -/
theorem eleven_of {Z u r : ℕ} (hr : 11 ≤ r) (hX : 81 * Z + 80 = 2 ^ r * u) :
    shortcutStep^[11] Z = 2 ^ (r - 11) * u + 1 := by
  have e : 2 ^ r * u = 2048 * (2 ^ (r - 11) * u) := by
    rw [show r = (r - 11) + 11 by omega, pow_add]; norm_num; ring_nf
  rw [e] at hX
  set U := 2 ^ (r - 11) * u
  have hz : Z = 2048 * (Z / 2048) + 176 := by omega
  have hU : U = 81 * (Z / 2048) + 7 := by omega
  rw [hz, eleven, hU]

/-- The alternating cycle `1, 2` up to the clock `r`. -/
theorem alternate {Z u r : ℕ} (hr : 11 ≤ r) (hX : 81 * Z + 80 = 2 ^ r * u) :
    ∀ j, 11 + 2 * j ≤ r → shortcutStep^[11 + 2 * j] Z = 3 ^ j * 2 ^ (r - 11 - 2 * j) * u + 1 := by
  intro j
  induction j with
  | zero => intro _; simpa using eleven_of hr hX
  | succ j ih =>
    intro hj
    have prev := ih (by omega)
    set A := 3 ^ j * 2 ^ (r - 11 - 2 * (j + 1)) * u
    have e4 : 3 ^ j * 2 ^ (r - 11 - 2 * j) * u = 2 * (2 * A) := by
      rw [show r - 11 - 2 * j = (r - 11 - 2 * (j + 1)) + 2 by omega, pow_add]; ring
    rw [show 11 + 2 * (j + 1) = 2 + (11 + 2 * j) by ring, iterate_add_apply, prev, e4,
      show (2 : ℕ) = 1 + 1 from rfl, iterate_succ_apply, iterate_one,
      shortcutStep_two_mul_add_one, show 3 * (2 * A) + 2 = 2 * (3 * A + 1) by ring,
      shortcutStep_two_mul, pow_succ]
    ring

/-- `3 ^ e ≤ 2 * 3 ^ j * 2 ^ (r - 11 - 2 j)` for `e = r / 2 - 5` and `11 + 2 j ≤ r`. -/
theorem slope_floor {r j : ℕ} (hj : 11 + 2 * j ≤ r) :
    3 ^ (r / 2 - 5) ≤ 2 * (3 ^ j * 2 ^ (r - 11 - 2 * j)) := by
  have hje : j ≤ r / 2 - 5 := by omega
  have h1 : 3 ^ (r / 2 - 5) = 3 ^ j * 3 ^ (r / 2 - 5 - j) := by
    rw [← pow_add]; congr 1; omega
  have h2 : 3 ^ (r / 2 - 5 - j) ≤ 2 ^ (2 * (r / 2 - 5 - j)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : 2 ^ (2 * (r / 2 - 5 - j)) ≤ 2 * 2 ^ (r - 11 - 2 * j) := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ (r / 2 - 5) = 3 ^ j * 3 ^ (r / 2 - 5 - j) := h1
    _ ≤ 3 ^ j * (2 * 2 ^ (r - 11 - 2 * j)) := Nat.mul_le_mul_left _ (h2.trans h3)
    _ = 2 * (3 ^ j * 2 ^ (r - 11 - 2 * j)) := by ring

/-- `T^r Z ≥ 3 ^ (r/2 - 5) u + 1` (exactly `+1` for odd `r`, `+2` for even `r`). -/
theorem at_r {Z u r : ℕ} (hr : 11 ≤ r) (hX : 81 * Z + 80 = 2 ^ r * u) :
    3 ^ (r / 2 - 5) * u + 1 ≤ shortcutStep^[r] Z := by
  rcases Nat.even_or_odd r with ⟨c, hc⟩ | ⟨c, hc⟩
  · -- r = 12 + 2 (e - 1)
    have hrr : r = 1 + (11 + 2 * (r / 2 - 6)) := by omega
    have a := alternate hr hX (r / 2 - 6) (by omega)
    have e2 : r - 11 - 2 * (r / 2 - 6) = 1 := by omega
    rw [e2, pow_one] at a
    have step : shortcutStep^[r] Z = 3 * (3 ^ (r / 2 - 6) * u) + 2 := by
      conv_lhs => rw [hrr]
      rw [iterate_add_apply, a, iterate_one,
        show 3 ^ (r / 2 - 6) * 2 * u = 2 * (3 ^ (r / 2 - 6) * u) by ring,
        shortcutStep_two_mul_add_one]
    have p : 3 ^ (r / 2 - 5) = 3 * 3 ^ (r / 2 - 6) := by
      rw [show r / 2 - 5 = (r / 2 - 6) + 1 by omega, pow_succ]; ring
    rw [step, p, mul_assoc]; omega
  · have hrr : r = 11 + 2 * (r / 2 - 5) := by omega
    have a := alternate hr hX (r / 2 - 5) (by omega)
    rw [show r - 11 - 2 * (r / 2 - 5) = 0 by omega, pow_zero, mul_one] at a
    have step : shortcutStep^[r] Z = 3 ^ (r / 2 - 5) * u + 1 := by
      conv_lhs => rw [hrr]
      exact a
    rw [step]

/-- The halving tail is paid: `2 ^ (h - 2 + m - r) * w ≤ 3 ^ (r / 2 - 5) * u`. -/
theorem key {h r w u m : ℕ} (hh : 3 ≤ h) (hr : 11 ≤ r) (hm : r + 11 ≤ m)
    (hw : 2 ^ (m - 1) ≤ w) (hu : 3 ^ (h + 2) * w - 1 = 2 ^ r * u)
    (budget : 2 ^ (h - 2 + m) ≤ 3 ^ (h - 3 + r / 2)) :
    2 ^ (h - 2 + m - r) * w ≤ 3 ^ (r / 2 - 5) * u := by
  have wpos : 0 < w := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hw
  -- strictness by parity
  have odd3 : (3 ^ (h - 3 + r / 2)) % 2 = 1 := by
    rw [Nat.pow_mod]; norm_num
  have even2 : (2 ^ (h - 2 + m)) % 2 = 0 := by
    rw [show h - 2 + m = (h - 3 + m) + 1 by omega, pow_succ]; simp
  have strict : 2 ^ (h - 2 + m) + 1 ≤ 3 ^ (h - 3 + r / 2) := by omega
  have small : 3 ^ (r / 2 - 5) ≤ w := by
    calc 3 ^ (r / 2 - 5) ≤ 4 ^ (r / 2 - 5) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (r / 2 - 5)) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ w := hw
  have exps : 3 ^ (r / 2 - 5) * 3 ^ (h + 2) = 3 ^ (h - 3 + r / 2) := by
    rw [← pow_add]; congr 1; omega
  have pos3 : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have lhs : 2 ^ r * (3 ^ (r / 2 - 5) * u) + 3 ^ (r / 2 - 5)
      = 3 ^ (h - 3 + r / 2) * w := by
    have : 2 ^ r * u + 1 = 3 ^ (h + 2) * w := by omega
    calc 2 ^ r * (3 ^ (r / 2 - 5) * u) + 3 ^ (r / 2 - 5)
        = 3 ^ (r / 2 - 5) * (2 ^ r * u + 1) := by ring
      _ = 3 ^ (r / 2 - 5) * (3 ^ (h + 2) * w) := by rw [this]
      _ = _ := by rw [← exps]; ring
  have big : 2 ^ r * (2 ^ (h - 2 + m - r) * w) + w ≤ 3 ^ (h - 3 + r / 2) * w := by
    rw [← mul_assoc, ← pow_add, show r + (h - 2 + m - r) = h - 2 + m by omega]
    nlinarith
  have : 2 ^ r * (2 ^ (h - 2 + m - r) * w) ≤ 2 ^ r * (3 ^ (r / 2 - 5) * u) := by omega
  exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by norm_num))

/-- Survival of `Z = 3 ^ (h - 2) * w - 1` for `m` more steps, above `2 ^ (h - 2) * w`. -/
theorem tail {h r w u m : ℕ} (hh : 230 ≤ h) (hr : 11 ≤ r) (hm : r + 11 ≤ m)
    (hw : 2 ^ (m - 1) ≤ w) (hu : 3 ^ (h + 2) * w - 1 = 2 ^ r * u)
    (budget : 2 ^ (h - 2 + m) ≤ 3 ^ (h - 3 + r / 2)) :
    ∀ i, i ≤ m → 2 ^ (h - 2) * w ≤ shortcutStep^[i] (3 ^ (h - 2) * w - 1) := by
  intro i hi
  have wpos : 0 < w := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hw
  set Z := 3 ^ (h - 2) * w - 1 with hZ
  have p81 : 3 ^ (h + 2) = 81 * 3 ^ (h - 2) := by
    rw [show h + 2 = (h - 2) + 4 by omega, pow_add]; ring
  have zpos : 1 ≤ 3 ^ (h - 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hX : 81 * Z + 80 = 2 ^ r * u := by
    rw [← hu, p81, hZ]
    have : 81 * (3 ^ (h - 2) * w) = 81 * 3 ^ (h - 2) * w := by ring
    omega
  have K := key (by omega) hr hm hw hu budget
  -- 2^(h-2+m-r) = 2^(m-r) * 2^(h-2)
  have split : 2 ^ (h - 2 + m - r) * w = 2 ^ (m - r) * (2 ^ (h - 2) * w) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rcases le_or_gt i 11 with h11 | h11
  · -- before the cycle: T^11 Z ≤ 2^(11-i) T^i Z
    have up := shortcutIterate_le_two_pow_mul (11 - i) (shortcutStep^[i] Z)
    rw [← iterate_add_apply, show 11 - i + i = 11 by omega, eleven_of hr hX] at up
    have e : 2 ^ r * u = 2 ^ 11 * (2 ^ (r - 11) * u) := by
      rw [← mul_assoc, ← pow_add, show 11 + (r - 11) = r by omega]
    have base : 2 ^ 250 ≤ 3 ^ 232 := by norm_num
    have grow : 2 ^ (h + 20) ≤ 3 ^ (h + 2) := by
      rw [show h + 20 = 250 + (h - 230) by omega, show h + 2 = 232 + (h - 230) by omega,
        pow_add, pow_add]
      exact Nat.mul_le_mul base (Nat.pow_le_pow_left (by norm_num) _)
    have g2 : 2 ^ (h + 20) * w ≤ 3 ^ (h + 2) * w := Nat.mul_le_mul_right _ grow
    have s22 : 2 ^ (h + 20) * w = 2 ^ 11 * (2 ^ 11 * (2 ^ (h - 2) * w)) := by
      rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    have pw : 2 ^ (11 - i) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have pos3 : 1 ≤ 3 ^ (h + 2) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have c1 := Nat.mul_le_mul_left 2048 up
    have c2 : 2 ^ (11 - i) * shortcutStep^[i] Z ≤ 2048 * shortcutStep^[i] Z := by
      have := Nat.mul_le_mul_right (shortcutStep^[i] Z) pw; norm_num at this ⊢; exact this
    have e' : 2 ^ r * u = 2048 * (2 ^ (r - 11) * u) := by rw [e]; norm_num
    have s22' : 2 ^ (h + 20) * w = 2048 * (2048 * (2 ^ (h - 2) * w)) := by rw [s22]; norm_num
    omega
  rcases le_or_gt i r with hir | hir
  · -- inside the alternating cycle
    have m11 : 2 ^ 11 ≤ 2 ^ (m - r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have lowA : ∀ j, 11 + 2 * j ≤ r → 2 * (2 ^ (h - 2) * w) ≤ 3 ^ j * 2 ^ (r - 11 - 2 * j) * u := by
      intro j hj
      have sf := slope_floor hj
      have c1 : 3 ^ (r / 2 - 5) * u ≤ 2 * (3 ^ j * 2 ^ (r - 11 - 2 * j) * u) :=
        calc 3 ^ (r / 2 - 5) * u ≤ 2 * (3 ^ j * 2 ^ (r - 11 - 2 * j)) * u :=
              Nat.mul_le_mul_right _ sf
          _ = 2 * (3 ^ j * 2 ^ (r - 11 - 2 * j) * u) := by ring
      have c2 : 2048 * (2 ^ (h - 2) * w) ≤ 2 ^ (m - r) * (2 ^ (h - 2) * w) :=
        Nat.mul_le_mul_right _ (by simpa using m11)
      omega
    rcases Nat.even_or_odd (i - 11) with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hi' : i = 11 + 2 * c := by omega
      have a := alternate hr hX c (by omega)
      have l := lowA c (by omega)
      rw [hi', a]; omega
    · have hi' : i = 1 + (11 + 2 * c) := by omega
      have a := alternate hr hX c (by omega)
      have l := lowA c (by omega)
      have e : 3 ^ c * 2 ^ (r - 11 - 2 * c) * u = 2 * (3 ^ c * 2 ^ (r - 12 - 2 * c) * u) := by
        rw [show r - 11 - 2 * c = (r - 12 - 2 * c) + 1 by omega, pow_succ]; ring
      rw [hi', iterate_add_apply, a, iterate_one, e, shortcutStep_two_mul_add_one]
      omega
  · -- the halving tail after r
    have R := at_r hr hX
    have L := le_two_pow_mul_shortcutIterate (i - r) (shortcutStep^[r] Z)
    rw [← iterate_add_apply, show i - r + r = i by omega] at L
    have mi : 2 ^ (m - r) = 2 ^ (i - r) * 2 ^ (m - i) := by
      rw [← pow_add]; congr 1; omega
    have one : 1 ≤ 2 ^ (m - i) := Nat.one_le_two_pow
    have : 2 ^ (i - r) * (2 ^ (h - 2) * w) < 2 ^ (i - r) * shortcutStep^[i] Z := by
      have c1 : 2 ^ (i - r) * (2 ^ (h - 2) * w) ≤ 2 ^ (m - r) * (2 ^ (h - 2) * w) := by
        rw [mi, mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by positivity))
      omega
    exact (Nat.lt_of_mul_lt_mul_left this).le

/-- **Survival.** The source `2 ^ (h - 2) * w - 1` stays strictly above itself at every clock
`1 ≤ i ≤ h - 2 + Nat.size w`. -/
theorem survives {h r w : ℕ} (hh : 230 ≤ h) (hr : 11 ≤ r)
    (run : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) (hm : r + 11 ≤ Nat.size w)
    (budget : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 3 + r / 2)) :
    ∀ i, 1 ≤ i → i ≤ h - 2 + Nat.size w →
      2 ^ (h - 2) * w - 1 < shortcutStep^[i] (2 ^ (h - 2) * w - 1) := by
  intro i hi1 hi
  obtain ⟨u, hu⟩ := run
  set m := Nat.size w with hmdef
  have hw : 2 ^ (m - 1) ≤ w := Nat.lt_size.mp (by omega)
  have wpos : 0 < w := lt_of_lt_of_le (Nat.pow_pos (by norm_num)) hw
  have pos2 : 0 < 2 ^ (h - 2) * w := by positivity
  rcases le_or_gt i (h - 2) with hih | hih
  · -- the odd run
    have e : 2 ^ (h - 2) * w = 2 ^ i * (2 ^ (h - 2 - i) * w) := by
      rw [← mul_assoc, ← pow_add]; congr 2; omega
    rw [e, shortcutIterate_two_pow_mul_sub_one, ← e]
    have g : 2 ^ i < 3 ^ i := Nat.pow_lt_pow_left (by norm_num) (by omega)
    have g2 : 2 ^ i * (2 ^ (h - 2 - i) * w) < 3 ^ i * (2 ^ (h - 2 - i) * w) :=
      Nat.mul_lt_mul_of_pos_right g (by positivity)
    rw [← e] at g2
    omega
  · have e : 2 ^ (h - 2) * w = 2 ^ (h - 2) * w := rfl
    have z : shortcutStep^[h - 2] (2 ^ (h - 2) * w - 1) = 3 ^ (h - 2) * w - 1 :=
      shortcutIterate_two_pow_mul_sub_one _ _
    rw [show i = (i - (h - 2)) + (h - 2) by omega, iterate_add_apply, z]
    have := tail hh hr hm hw hu budget (i - (h - 2)) (by omega)
    omega

/-- The same, up to the bit length of the source itself. -/
theorem survives_size {h r w : ℕ} (hh : 230 ≤ h) (hr : 11 ≤ r)
    (run : 2 ^ r ∣ 3 ^ (h + 2) * w - 1) (hm : r + 11 ≤ Nat.size w)
    (budget : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 3 + r / 2)) :
    ∀ i, 1 ≤ i → i ≤ Nat.size (2 ^ (h - 2) * w - 1) →
      2 ^ (h - 2) * w - 1 < shortcutStep^[i] (2 ^ (h - 2) * w - 1) := by
  intro i hi1 hi
  apply survives hh hr run hm budget i hi1
  refine hi.trans (Nat.size_le.mpr ?_)
  have := Nat.lt_size_self w
  have : 2 ^ (h - 2) * w < 2 ^ (h - 2) * 2 ^ Nat.size w :=
    Nat.mul_lt_mul_of_pos_left this (by positivity)
  rw [← pow_add] at this
  omega

#print axioms survives
#print axioms survives_size

end CollatzConjecture.UnboundedClockSurvival
