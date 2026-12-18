set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 118.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 118, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 118 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 118.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ118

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










/-- Cell 0 at j = 118: u = 0 + 118*2 = 236, B = 136018, arrivals 133/133. -/
theorem cell0_arrivals :
    iter 133 136018 = 1 ∧ iter 133 1224161 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136018 ↔ P 1224161 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 127, value 20. -/
theorem cell0_meet : iter 127 136018 = iter 127 1224161 := by
  decide +kernel
/-- Cell 1 at j = 118: u = 1 + 118*4 = 473, B = 272530, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 272530 = 1 ∧ iter 107 2452769 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272530 ↔ P 2452769 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 1460. -/
theorem cell1_meet : iter 44 272530 = iter 44 2452769 := by
  decide +kernel
/-- Cell 2 at j = 118: u = 7 + 118*8 = 951, B = 547858, arrivals 78/127. -/
theorem cell2_arrivals :
    iter 78 547858 = 1 ∧ iter 127 4930721 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547858 ↔ P 4930721 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 547858 ≠ iter k 4930721 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 118: u = 11 + 118*16 = 1899, B = 1093906, arrivals 117/212. -/
theorem cell3_arrivals :
    iter 117 1093906 = 1 ∧ iter 212 9845153 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1093906 ↔ P 9845153 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1093906 ≠ iter k 9845153 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 118: u = 19 + 118*32 = 3795, B = 2186002, arrivals 118/99. -/
theorem cell4_arrivals :
    iter 118 2186002 = 1 ∧ iter 99 19674017 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2186002 ↔ P 19674017 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2186002 ≠ iter k 19674017 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 118: u = 3 + 118*64 = 7555, B = 4351762, arrivals 65/138. -/
theorem cell5_arrivals :
    iter 65 4351762 = 1 ∧ iter 138 39165857 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4351762 ↔ P 39165857 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 4351762 ≠ iter k 39165857 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 118: u = 99 + 118*128 = 15203, B = 8757010, arrivals 112/120. -/
theorem cell6_arrivals :
    iter 112 8757010 = 1 ∧ iter 120 78813089 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8757010 ↔ P 78813089 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 119, value 2. -/
theorem cell6_meet : iter 119 8757010 = iter 119 78813089 := by
  decide +kernel
/-- Cell 7 at j = 118: u = 35 + 118*256 = 30243, B = 17420050, arrivals 121/67. -/
theorem cell7_arrivals :
    iter 121 17420050 = 1 ∧ iter 67 156780449 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17420050 ↔ P 156780449 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 17420050 = iter 120 156780449 := by
  decide +kernel
/-- Cell 8 at j = 118: u = 419 + 118*512 = 60835, B = 35041042, arrivals 133/141. -/
theorem cell8_arrivals :
    iter 133 35041042 = 1 ∧ iter 141 315369377 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35041042 ↔ P 315369377 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 35041042 = iter 140 315369377 := by
  decide +kernel
/-- Cell 9 at j = 118: u = 675 + 118*1024 = 121507, B = 69988114, arrivals 69/180. -/
theorem cell9_arrivals :
    iter 69 69988114 = 1 ∧ iter 180 629893025 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69988114 ↔ P 629893025 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 69988114 ≠ iter k 629893025 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 118: u = 163 + 118*2048 = 241827, B = 139292434, arrivals 105/181. -/
theorem cell10_arrivals :
    iter 105 139292434 = 1 ∧ iter 181 1253631905 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139292434 ↔ P 1253631905 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 139292434 = iter 180 1253631905 := by
  decide +kernel
/-- Cell 11 at j = 118: u = 1187 + 118*4096 = 484515, B = 279080722, arrivals 79/182. -/
theorem cell11_arrivals :
    iter 79 279080722 = 1 ∧ iter 182 2511726497 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279080722 ↔ P 2511726497 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 279080722 ≠ iter k 2511726497 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 118: u = 7331 + 118*8192 = 973987, B = 561016594, arrivals 210/153. -/
theorem cell12_arrivals :
    iter 210 561016594 = 1 ∧ iter 153 5049149345 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561016594 ↔ P 5049149345 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 561016594 ≠ iter k 5049149345 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 118: u = 3235 + 118*16384 = 1936547, B = 1115451154, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 1115451154 = 1 ∧ iter 127 10039060385 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1115451154 ↔ P 10039060385 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 101. -/
theorem cell13_meet : iter 109 1115451154 = iter 109 10039060385 := by
  decide +kernel
/-- Cell 14 at j = 118: u = 11427 + 118*32768 = 3878051, B = 2233757458, arrivals 109/93. -/
theorem cell14_arrivals :
    iter 109 2233757458 = 1 ∧ iter 93 20103817121 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2233757458 ↔ P 20103817121 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 2. -/
theorem cell14_meet : iter 108 2233757458 = iter 108 20103817121 := by
  decide +kernel
/-- Cell 16 at j = 118: u = 27811 + 118*131072 = 15494307, B = 8924720914, arrivals 130/157. -/
theorem cell16_arrivals :
    iter 130 8924720914 = 1 ∧ iter 157 80322488225 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8924720914 ↔ P 80322488225 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 8924720914 ≠ iter k 80322488225 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 118: u = 224419 + 118*262144 = 31157411, B = 17946668818, arrivals 126/180. -/
theorem cell17_arrivals :
    iter 126 17946668818 = 1 ∧ iter 180 161520019361 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17946668818 ↔ P 161520019361 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 17946668818 = iter 179 161520019361 := by
  decide +kernel
/-- Cell 18 at j = 118: u = 93347 + 118*524288 = 61959331, B = 35688574738, arrivals 132/189. -/
theorem cell18_arrivals :
    iter 132 35688574738 = 1 ∧ iter 189 321197172641 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35688574738 ↔ P 321197172641 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 35688574738 ≠ iter k 321197172641 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 118: u = 409824419 + 118*452984832 = 53862034595, B = 31024531926802, arrivals 221/248. -/
theorem cell28_arrivals :
    iter 221 31024531926802 = 1 ∧ iter 248 279220787341217 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31024531926802 ↔ P 279220787341217 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 31024531926802 ≠ iter k 279220787341217 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 118: [2, 3, 4, 5, 9, 11, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 547858 ≠ iter k 4930721 ∧
    iter k 1093906 ≠ iter k 9845153 ∧
    iter k 2186002 ≠ iter k 19674017 ∧
    iter k 4351762 ≠ iter k 39165857 ∧
    iter k 69988114 ≠ iter k 629893025 ∧
    iter k 279080722 ≠ iter k 2511726497 ∧
    iter k 561016594 ≠ iter k 5049149345 ∧
    iter k 8924720914 ≠ iter k 80322488225 ∧
    iter k 35688574738 ≠ iter k 321197172641 ∧
    iter k 31024531926802 ≠ iter k 279220787341217 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ118
