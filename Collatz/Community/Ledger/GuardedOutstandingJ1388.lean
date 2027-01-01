set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1388.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1388, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1388 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1388.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1388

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










/-- Cell 0 at j = 1388: u = 0 + 1388*2 = 2776, B = 1599058, arrivals 65/135. -/
theorem cell0_arrivals :
    iter 65 1599058 = 1 ∧ iter 135 14391521 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1599058 ↔ P 14391521 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1599058 = iter 134 14391521 := by
  decide +kernel
/-- Cell 1 at j = 1388: u = 1 + 1388*4 = 5553, B = 3198610, arrivals 136/109. -/
theorem cell1_arrivals :
    iter 136 3198610 = 1 ∧ iter 109 28787489 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3198610 ↔ P 28787489 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3198610 ≠ iter k 28787489 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1388: u = 7 + 1388*8 = 11111, B = 6400018, arrivals 129/91. -/
theorem cell2_arrivals :
    iter 129 6400018 = 1 ∧ iter 91 57600161 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6400018 ↔ P 57600161 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 6400018 = iter 128 57600161 := by
  decide +kernel
/-- Cell 3 at j = 1388: u = 11 + 1388*16 = 22219, B = 12798226, arrivals 130/241. -/
theorem cell3_arrivals :
    iter 130 12798226 = 1 ∧ iter 241 115184033 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12798226 ↔ P 115184033 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12798226 ≠ iter k 115184033 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1388: u = 19 + 1388*32 = 44435, B = 25594642, arrivals 153/131. -/
theorem cell4_arrivals :
    iter 153 25594642 = 1 ∧ iter 131 230351777 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25594642 ↔ P 230351777 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 25594642 = iter 152 230351777 := by
  decide +kernel
/-- Cell 5 at j = 1388: u = 3 + 1388*64 = 88835, B = 51169042, arrivals 140/132. -/
theorem cell5_arrivals :
    iter 140 51169042 = 1 ∧ iter 132 460521377 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51169042 ↔ P 460521377 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 139, value 2. -/
theorem cell5_meet : iter 139 51169042 = iter 139 460521377 := by
  decide +kernel
/-- Cell 6 at j = 1388: u = 99 + 1388*128 = 177763, B = 102391570, arrivals 263/263. -/
theorem cell6_arrivals :
    iter 263 102391570 = 1 ∧ iter 263 921524129 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102391570 ↔ P 921524129 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 23, value 19460351. -/
theorem cell6_meet : iter 23 102391570 = iter 23 921524129 := by
  decide +kernel
/-- Cell 7 at j = 1388: u = 35 + 1388*256 = 355363, B = 204689170, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 204689170 = 1 ∧ iter 88 1842202529 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204689170 ↔ P 1842202529 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 20492030. -/
theorem cell7_meet : iter 16 204689170 = iter 16 1842202529 := by
  decide +kernel
/-- Cell 8 at j = 1388: u = 419 + 1388*512 = 711075, B = 409579282, arrivals 181/105. -/
theorem cell8_arrivals :
    iter 181 409579282 = 1 ∧ iter 105 3686213537 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409579282 ↔ P 3686213537 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 180, value 2. -/
theorem cell8_meet : iter 180 409579282 = iter 180 3686213537 := by
  decide +kernel
/-- Cell 9 at j = 1388: u = 675 + 1388*1024 = 1421987, B = 819064594, arrivals 74/74. -/
theorem cell9_arrivals :
    iter 74 819064594 = 1 ∧ iter 74 7371581345 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819064594 ↔ P 7371581345 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 14594051. -/
theorem cell9_meet : iter 28 819064594 = iter 28 7371581345 := by
  decide +kernel
/-- Cell 10 at j = 1388: u = 163 + 1388*2048 = 2842787, B = 1637445394, arrivals 183/175. -/
theorem cell10_arrivals :
    iter 183 1637445394 = 1 ∧ iter 175 14737008545 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1637445394 ↔ P 14737008545 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1637445394 = iter 182 14737008545 := by
  decide +kernel
/-- Cell 11 at j = 1388: u = 1187 + 1388*4096 = 5686435, B = 3275386642, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 3275386642 = 1 ∧ iter 176 29478479777 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3275386642 ↔ P 29478479777 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 154055. -/
theorem cell11_meet : iter 54 3275386642 = iter 54 29478479777 := by
  decide +kernel
/-- Cell 12 at j = 1388: u = 7331 + 1388*8192 = 11377827, B = 6553628434, arrivals 101/112. -/
theorem cell12_arrivals :
    iter 101 6553628434 = 1 ∧ iter 112 58982655905 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6553628434 ↔ P 58982655905 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6553628434 ≠ iter k 58982655905 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1388: u = 3235 + 1388*16384 = 22744227, B = 13100674834, arrivals 159/186. -/
theorem cell13_arrivals :
    iter 159 13100674834 = 1 ∧ iter 186 117906073505 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13100674834 ↔ P 117906073505 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 13100674834 ≠ iter k 117906073505 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1388: u = 11427 + 1388*32768 = 45493411, B = 26204204818, arrivals 279/179. -/
theorem cell14_arrivals :
    iter 279 26204204818 = 1 ∧ iter 179 235837843361 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26204204818 ↔ P 235837843361 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 278, value 2. -/
theorem cell14_meet : iter 278 26204204818 = iter 278 235837843361 := by
  decide +kernel
/-- Cell 16 at j = 1388: u = 27811 + 1388*131072 = 181955747, B = 104806510354, arrivals 170/181. -/
theorem cell16_arrivals :
    iter 170 104806510354 = 1 ∧ iter 181 943258593185 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104806510354 ↔ P 943258593185 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 104806510354 ≠ iter k 943258593185 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1388: u = 224419 + 1388*262144 = 364080291, B = 209710247698, arrivals 155/152. -/
theorem cell17_arrivals :
    iter 155 209710247698 = 1 ∧ iter 152 1887392229281 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209710247698 ↔ P 1887392229281 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 209710247698 ≠ iter k 1887392229281 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1388: u = 93347 + 1388*524288 = 727805091, B = 419215732498, arrivals 183/191. -/
theorem cell18_arrivals :
    iter 183 419215732498 = 1 ∧ iter 191 3772941592481 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419215732498 ↔ P 3772941592481 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 190, value 2. -/
theorem cell18_meet : iter 190 419215732498 = iter 190 3772941592481 := by
  decide +kernel
/-- Cell 28 at j = 1388: u = 409824419 + 1388*452984832 = 629152771235, B = 362391996231442, arrivals 261/161. -/
theorem cell28_arrivals :
    iter 261 362391996231442 = 1 ∧ iter 161 3261527966082977 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 362391996231442 ↔ P 3261527966082977 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 362391996231442 = iter 260 3261527966082977 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1388: [1, 3, 12, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3198610 ≠ iter k 28787489 ∧
    iter k 12798226 ≠ iter k 115184033 ∧
    iter k 6553628434 ≠ iter k 58982655905 ∧
    iter k 13100674834 ≠ iter k 117906073505 ∧
    iter k 104806510354 ≠ iter k 943258593185 ∧
    iter k 209710247698 ≠ iter k 1887392229281 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1388
