set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 796.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 796, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 796 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 796.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ796

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 796: u = 0 + 796*2 = 1592, B = 917074, arrivals 47/131. -/
theorem cell0_arrivals :
    iter 47 917074 = 1 ∧ iter 131 8253665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 917074 ↔ P 8253665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 917074 = iter 130 8253665 := by
  decide +kernel
/-- Cell 1 at j = 796: u = 1 + 796*4 = 3185, B = 1834642, arrivals 75/67. -/
theorem cell1_arrivals :
    iter 75 1834642 = 1 ∧ iter 67 16511777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1834642 ↔ P 16511777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 2. -/
theorem cell1_meet : iter 74 1834642 = iter 74 16511777 := by
  decide +kernel
/-- Cell 2 at j = 796: u = 7 + 796*8 = 6375, B = 3672082, arrivals 114/171. -/
theorem cell2_arrivals :
    iter 114 3672082 = 1 ∧ iter 171 33048737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3672082 ↔ P 33048737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3672082 ≠ iter k 33048737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 796: u = 11 + 796*16 = 12747, B = 7342354, arrivals 96/126. -/
theorem cell3_arrivals :
    iter 96 7342354 = 1 ∧ iter 126 66081185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7342354 ↔ P 66081185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 125, value 2. -/
theorem cell3_meet : iter 125 7342354 = iter 125 66081185 := by
  decide +kernel
/-- Cell 4 at j = 796: u = 19 + 796*32 = 25491, B = 14682898, arrivals 78/127. -/
theorem cell4_arrivals :
    iter 78 14682898 = 1 ∧ iter 127 132146081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14682898 ↔ P 132146081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14682898 ≠ iter k 132146081 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 796: u = 3 + 796*64 = 50947, B = 29345554, arrivals 117/155. -/
theorem cell5_arrivals :
    iter 117 29345554 = 1 ∧ iter 155 264109985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29345554 ↔ P 264109985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 29345554 = iter 154 264109985 := by
  decide +kernel
/-- Cell 6 at j = 796: u = 99 + 796*128 = 101987, B = 58744594, arrivals 129/83. -/
theorem cell6_arrivals :
    iter 129 58744594 = 1 ∧ iter 83 528701345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58744594 ↔ P 528701345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 128, value 2. -/
theorem cell6_meet : iter 128 58744594 = iter 128 528701345 := by
  decide +kernel
/-- Cell 7 at j = 796: u = 35 + 796*256 = 203811, B = 117395218, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 117395218 = 1 ∧ iter 119 1056556961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117395218 ↔ P 1056556961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11752778. -/
theorem cell7_meet : iter 16 117395218 = iter 16 1056556961 := by
  decide +kernel
/-- Cell 8 at j = 796: u = 419 + 796*512 = 407971, B = 234991378, arrivals 139/120. -/
theorem cell8_arrivals :
    iter 139 234991378 = 1 ∧ iter 120 2114922401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234991378 ↔ P 2114922401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 234991378 ≠ iter k 2114922401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 796: u = 675 + 796*1024 = 815779, B = 469888786, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 469888786 = 1 ∧ iter 132 4228999073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469888786 ↔ P 4228999073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 18650. -/
theorem cell9_meet : iter 59 469888786 = iter 59 4228999073 := by
  decide +kernel
/-- Cell 10 at j = 796: u = 163 + 796*2048 = 1630371, B = 939093778, arrivals 122/152. -/
theorem cell10_arrivals :
    iter 122 939093778 = 1 ∧ iter 152 8451844001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939093778 ↔ P 8451844001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 939093778 = iter 151 8451844001 := by
  decide +kernel
/-- Cell 11 at j = 796: u = 1187 + 796*4096 = 3261603, B = 1878683410, arrivals 104/169. -/
theorem cell11_arrivals :
    iter 104 1878683410 = 1 ∧ iter 169 16908150689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1878683410 ↔ P 16908150689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1878683410 ≠ iter k 16908150689 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 796: u = 7331 + 796*8192 = 6528163, B = 3760221970, arrivals 135/246. -/
theorem cell12_arrivals :
    iter 135 3760221970 = 1 ∧ iter 246 33841997729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3760221970 ↔ P 33841997729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3760221970 ≠ iter k 33841997729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 796: u = 3235 + 796*16384 = 13044899, B = 7513861906, arrivals 125/236. -/
theorem cell13_arrivals :
    iter 125 7513861906 = 1 ∧ iter 236 67624757153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7513861906 ↔ P 67624757153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7513861906 ≠ iter k 67624757153 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 796: u = 11427 + 796*32768 = 26094755, B = 15030578962, arrivals 237/237. -/
theorem cell14_arrivals :
    iter 237 15030578962 = 1 ∧ iter 237 135275210657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15030578962 ↔ P 135275210657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 214, value 344. -/
theorem cell14_meet : iter 214 15030578962 = iter 214 135275210657 := by
  decide +kernel
/-- Cell 16 at j = 796: u = 27811 + 796*131072 = 104361123, B = 60112006930, arrivals 239/128. -/
theorem cell16_arrivals :
    iter 239 60112006930 = 1 ∧ iter 128 541008062369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60112006930 ↔ P 541008062369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 60112006930 ≠ iter k 541008062369 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 796: u = 224419 + 796*262144 = 208891043, B = 120321240850, arrivals 156/270. -/
theorem cell17_arrivals :
    iter 156 120321240850 = 1 ∧ iter 270 1082891167649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120321240850 ↔ P 1082891167649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 269, value 2. -/
theorem cell17_meet : iter 269 120321240850 = iter 269 1082891167649 := by
  decide +kernel
/-- Cell 18 at j = 796: u = 93347 + 796*524288 = 417426595, B = 240437718802, arrivals 149/130. -/
theorem cell18_arrivals :
    iter 149 240437718802 = 1 ∧ iter 130 2163939469217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240437718802 ↔ P 2163939469217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 240437718802 ≠ iter k 2163939469217 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 796: u = 409824419 + 796*452984832 = 360985750691, B = 207927792398098, arrivals 200/138. -/
theorem cell28_arrivals :
    iter 200 207927792398098 = 1 ∧ iter 138 1871350131582881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207927792398098 ↔ P 1871350131582881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 199, value 2. -/
theorem cell28_meet : iter 199 207927792398098 = iter 199 1871350131582881 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 796: [2, 4, 8, 11, 12, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3672082 ≠ iter k 33048737 ∧
    iter k 14682898 ≠ iter k 132146081 ∧
    iter k 234991378 ≠ iter k 2114922401 ∧
    iter k 1878683410 ≠ iter k 16908150689 ∧
    iter k 3760221970 ≠ iter k 33841997729 ∧
    iter k 7513861906 ≠ iter k 67624757153 ∧
    iter k 60112006930 ≠ iter k 541008062369 ∧
    iter k 240437718802 ≠ iter k 2163939469217 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ796
