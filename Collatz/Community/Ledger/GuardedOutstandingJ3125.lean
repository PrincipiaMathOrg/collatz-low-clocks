set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3125.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3125, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3125 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3125.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3125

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










/-- Cell 0 at j = 3125: u = 0 + 3125*2 = 6250, B = 3600082, arrivals 152/171. -/
theorem cell0_arrivals :
    iter 152 3600082 = 1 ∧ iter 171 32400737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3600082 ↔ P 32400737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3600082 ≠ iter k 32400737 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3125: u = 1 + 3125*4 = 12501, B = 7200658, arrivals 126/180. -/
theorem cell1_arrivals :
    iter 126 7200658 = 1 ∧ iter 180 64805921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7200658 ↔ P 64805921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 179, value 2. -/
theorem cell1_meet : iter 179 7200658 = iter 179 64805921 := by
  decide +kernel
/-- Cell 2 at j = 3125: u = 7 + 3125*8 = 25007, B = 14404114, arrivals 108/116. -/
theorem cell2_arrivals :
    iter 108 14404114 = 1 ∧ iter 116 129637025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14404114 ↔ P 129637025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14404114 = iter 115 129637025 := by
  decide +kernel
/-- Cell 3 at j = 3125: u = 11 + 3125*16 = 50011, B = 28806418, arrivals 82/82. -/
theorem cell3_arrivals :
    iter 82 28806418 = 1 ∧ iter 82 259257761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28806418 ↔ P 259257761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 462467. -/
theorem cell3_meet : iter 44 28806418 = iter 44 259257761 := by
  decide +kernel
/-- Cell 4 at j = 3125: u = 19 + 3125*32 = 100019, B = 57611026, arrivals 167/167. -/
theorem cell4_arrivals :
    iter 167 57611026 = 1 ∧ iter 167 518499233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57611026 ↔ P 518499233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 62, value 625016. -/
theorem cell4_meet : iter 62 57611026 = iter 62 518499233 := by
  decide +kernel
/-- Cell 5 at j = 3125: u = 3 + 3125*64 = 200003, B = 115201810, arrivals 130/138. -/
theorem cell5_arrivals :
    iter 130 115201810 = 1 ∧ iter 138 1036816289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115201810 ↔ P 1036816289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 137, value 2. -/
theorem cell5_meet : iter 137 115201810 = iter 137 1036816289 := by
  decide +kernel
/-- Cell 6 at j = 3125: u = 99 + 3125*128 = 400099, B = 230457106, arrivals 177/153. -/
theorem cell6_arrivals :
    iter 177 230457106 = 1 ∧ iter 153 2074113953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230457106 ↔ P 2074113953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 176, value 2. -/
theorem cell6_meet : iter 176 230457106 = iter 176 2074113953 := by
  decide +kernel
/-- Cell 7 at j = 3125: u = 35 + 3125*256 = 800035, B = 460820242, arrivals 154/132. -/
theorem cell7_arrivals :
    iter 154 460820242 = 1 ∧ iter 132 4147382177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 460820242 ↔ P 4147382177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 153, value 2. -/
theorem cell7_meet : iter 153 460820242 = iter 153 4147382177 := by
  decide +kernel
/-- Cell 8 at j = 3125: u = 419 + 3125*512 = 1600419, B = 921841426, arrivals 141/141. -/
theorem cell8_arrivals :
    iter 141 921841426 = 1 ∧ iter 141 8296572833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 921841426 ↔ P 8296572833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 32, value 27717734. -/
theorem cell8_meet : iter 32 921841426 = iter 32 8296572833 := by
  decide +kernel
/-- Cell 9 at j = 3125: u = 675 + 3125*1024 = 3200675, B = 1843588882, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1843588882 = 1 ∧ iter 134 16592299937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1843588882 ↔ P 16592299937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 50, value 154154. -/
theorem cell9_meet : iter 50 1843588882 = iter 50 16592299937 := by
  decide +kernel
/-- Cell 10 at j = 3125: u = 163 + 3125*2048 = 6400163, B = 3686493970, arrivals 135/246. -/
theorem cell10_arrivals :
    iter 135 3686493970 = 1 ∧ iter 246 33178445729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3686493970 ↔ P 33178445729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3686493970 ≠ iter k 33178445729 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3125: u = 1187 + 3125*4096 = 12801187, B = 7373483794, arrivals 136/190. -/
theorem cell11_arrivals :
    iter 136 7373483794 = 1 ∧ iter 190 66361354145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7373483794 ↔ P 66361354145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 189, value 2. -/
theorem cell11_meet : iter 189 7373483794 = iter 189 66361354145 := by
  decide +kernel
/-- Cell 12 at j = 3125: u = 7331 + 3125*8192 = 25607331, B = 14749822738, arrivals 202/248. -/
theorem cell12_arrivals :
    iter 202 14749822738 = 1 ∧ iter 248 132748404641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14749822738 ↔ P 132748404641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 247, value 2. -/
theorem cell12_meet : iter 247 14749822738 = iter 247 132748404641 := by
  decide +kernel
/-- Cell 13 at j = 3125: u = 3235 + 3125*16384 = 51203235, B = 29493063442, arrivals 92/92. -/
theorem cell13_arrivals :
    iter 92 29493063442 = 1 ∧ iter 92 265437570977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29493063442 ↔ P 265437570977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 33, value 16422059. -/
theorem cell13_meet : iter 33 29493063442 = iter 33 265437570977 := by
  decide +kernel
/-- Cell 14 at j = 3125: u = 11427 + 3125*32768 = 102411427, B = 58988982034, arrivals 250/193. -/
theorem cell14_arrivals :
    iter 250 58988982034 = 1 ∧ iter 193 530900838305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58988982034 ↔ P 530900838305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 58988982034 ≠ iter k 530900838305 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3125: u = 27811 + 3125*131072 = 409627811, B = 235945619218, arrivals 252/122. -/
theorem cell16_arrivals :
    iter 252 235945619218 = 1 ∧ iter 122 2123510572961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235945619218 ↔ P 2123510572961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 251, value 2. -/
theorem cell16_meet : iter 251 235945619218 = iter 251 2123510572961 := by
  decide +kernel
/-- Cell 17 at j = 3125: u = 224419 + 3125*262144 = 819424419, B = 471988465426, arrivals 253/253. -/
theorem cell17_arrivals :
    iter 253 471988465426 = 1 ∧ iter 253 4247896188833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 471988465426 ↔ P 4247896188833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 112, value 142721. -/
theorem cell17_meet : iter 112 471988465426 = iter 112 4247896188833 := by
  decide +kernel
/-- Cell 18 at j = 3125: u = 93347 + 3125*524288 = 1638493347, B = 943772167954, arrivals 170/154. -/
theorem cell18_arrivals :
    iter 170 943772167954 = 1 ∧ iter 154 8493949511585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 943772167954 ↔ P 8493949511585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 943772167954 = iter 169 8493949511585 := by
  decide +kernel
/-- Cell 28 at j = 3125: u = 409824419 + 3125*452984832 = 1415987424419, B = 815608756465426, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 815608756465426 = 1 ∧ iter 259 7340478808188833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 815608756465426 ↔ P 7340478808188833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 45465261788. -/
theorem cell28_meet : iter 49 815608756465426 = iter 49 7340478808188833 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3125: [0, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3600082 ≠ iter k 32400737 ∧
    iter k 3686493970 ≠ iter k 33178445729 ∧
    iter k 58988982034 ≠ iter k 530900838305 :=
  ⟨cell0_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3125
