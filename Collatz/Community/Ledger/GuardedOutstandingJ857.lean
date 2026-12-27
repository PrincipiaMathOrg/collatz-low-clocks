set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 857.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 857, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 857 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 857.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ857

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










/-- Cell 0 at j = 857: u = 0 + 857*2 = 1714, B = 987346, arrivals 85/55. -/
theorem cell0_arrivals :
    iter 85 987346 = 1 ∧ iter 55 8886113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 987346 ↔ P 8886113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 987346 = iter 84 8886113 := by
  decide +kernel
/-- Cell 1 at j = 857: u = 1 + 857*4 = 3429, B = 1975186, arrivals 129/186. -/
theorem cell1_arrivals :
    iter 129 1975186 = 1 ∧ iter 186 17776673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1975186 ↔ P 17776673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1975186 ≠ iter k 17776673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 857: u = 7 + 857*8 = 6863, B = 3953170, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 3953170 = 1 ∧ iter 114 35578529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3953170 ↔ P 35578529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 85, value 911. -/
theorem cell2_meet : iter 85 3953170 = iter 85 35578529 := by
  decide +kernel
/-- Cell 3 at j = 857: u = 11 + 857*16 = 13723, B = 7904530, arrivals 99/99. -/
theorem cell3_arrivals :
    iter 99 7904530 = 1 ∧ iter 99 71140769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7904530 ↔ P 71140769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 1901375. -/
theorem cell3_meet : iter 29 7904530 = iter 29 71140769 := by
  decide +kernel
/-- Cell 4 at j = 857: u = 19 + 857*32 = 27443, B = 15807250, arrivals 86/132. -/
theorem cell4_arrivals :
    iter 86 15807250 = 1 ∧ iter 132 142265249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15807250 ↔ P 142265249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 131, value 2. -/
theorem cell4_meet : iter 131 15807250 = iter 131 142265249 := by
  decide +kernel
/-- Cell 5 at j = 857: u = 3 + 857*64 = 54851, B = 31594258, arrivals 155/117. -/
theorem cell5_arrivals :
    iter 155 31594258 = 1 ∧ iter 117 284348321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31594258 ↔ P 284348321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 31594258 = iter 154 284348321 := by
  decide +kernel
/-- Cell 6 at j = 857: u = 99 + 857*128 = 109795, B = 63242002, arrivals 102/134. -/
theorem cell6_arrivals :
    iter 102 63242002 = 1 ∧ iter 134 569178017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63242002 ↔ P 569178017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 133, value 2. -/
theorem cell6_meet : iter 133 63242002 = iter 133 569178017 := by
  decide +kernel
/-- Cell 7 at j = 857: u = 35 + 857*256 = 219427, B = 126390034, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 126390034 = 1 ∧ iter 127 1137510305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126390034 ↔ P 1137510305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 18979913. -/
theorem cell7_meet : iter 17 126390034 = iter 17 1137510305 := by
  decide +kernel
/-- Cell 8 at j = 857: u = 419 + 857*512 = 439203, B = 252981010, arrivals 147/136. -/
theorem cell8_arrivals :
    iter 147 252981010 = 1 ∧ iter 136 2276829089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252981010 ↔ P 2276829089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 252981010 ≠ iter k 2276829089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 857: u = 675 + 857*1024 = 878243, B = 505868050, arrivals 232/129. -/
theorem cell9_arrivals :
    iter 232 505868050 = 1 ∧ iter 129 4552812449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505868050 ↔ P 4552812449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 505868050 ≠ iter k 4552812449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 857: u = 163 + 857*2048 = 1755299, B = 1011052306, arrivals 195/95. -/
theorem cell10_arrivals :
    iter 195 1011052306 = 1 ∧ iter 95 9099470753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011052306 ↔ P 9099470753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 194, value 2. -/
theorem cell10_meet : iter 194 1011052306 = iter 194 9099470753 := by
  decide +kernel
/-- Cell 11 at j = 857: u = 1187 + 857*4096 = 3511459, B = 2022600466, arrivals 207/139. -/
theorem cell11_arrivals :
    iter 207 2022600466 = 1 ∧ iter 139 18203404193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2022600466 ↔ P 18203404193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 2022600466 = iter 206 18203404193 := by
  decide +kernel
/-- Cell 12 at j = 857: u = 7331 + 857*8192 = 7027875, B = 4048056082, arrivals 75/216. -/
theorem cell12_arrivals :
    iter 75 4048056082 = 1 ∧ iter 216 36432504737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4048056082 ↔ P 36432504737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4048056082 ≠ iter k 36432504737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 857: u = 3235 + 857*16384 = 14044323, B = 8089530130, arrivals 125/98. -/
theorem cell13_arrivals :
    iter 125 8089530130 = 1 ∧ iter 98 72805771169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8089530130 ↔ P 72805771169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8089530130 ≠ iter k 72805771169 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 857: u = 11427 + 857*32768 = 28093603, B = 16181915410, arrivals 142/199. -/
theorem cell14_arrivals :
    iter 142 16181915410 = 1 ∧ iter 199 145637238689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16181915410 ↔ P 145637238689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 16181915410 ≠ iter k 145637238689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 857: u = 27811 + 857*131072 = 112356515, B = 64717352722, arrivals 201/144. -/
theorem cell16_arrivals :
    iter 201 64717352722 = 1 ∧ iter 144 582456174497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64717352722 ↔ P 582456174497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 64717352722 ≠ iter k 582456174497 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 857: u = 224419 + 857*262144 = 224881827, B = 129531932434, arrivals 129/145. -/
theorem cell17_arrivals :
    iter 129 129531932434 = 1 ∧ iter 145 1165787391905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129531932434 ↔ P 1165787391905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 2. -/
theorem cell17_meet : iter 144 129531932434 = iter 144 1165787391905 := by
  decide +kernel
/-- Cell 18 at j = 857: u = 93347 + 857*524288 = 449408163, B = 258859101970, arrivals 103/203. -/
theorem cell18_arrivals :
    iter 103 258859101970 = 1 ∧ iter 203 2329731917729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258859101970 ↔ P 2329731917729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 202, value 2. -/
theorem cell18_meet : iter 202 258859101970 = iter 202 2329731917729 := by
  decide +kernel
/-- Cell 28 at j = 857: u = 409824419 + 857*452984832 = 388617825443, B = 223843867455250, arrivals 119/119. -/
theorem cell28_arrivals :
    iter 119 223843867455250 = 1 ∧ iter 119 2014594807097249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223843867455250 ↔ P 2014594807097249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 46739512424. -/
theorem cell28_meet : iter 36 223843867455250 = iter 36 2014594807097249 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 857: [1, 8, 9, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1975186 ≠ iter k 17776673 ∧
    iter k 252981010 ≠ iter k 2276829089 ∧
    iter k 505868050 ≠ iter k 4552812449 ∧
    iter k 4048056082 ≠ iter k 36432504737 ∧
    iter k 8089530130 ≠ iter k 72805771169 ∧
    iter k 16181915410 ≠ iter k 145637238689 ∧
    iter k 64717352722 ≠ iter k 582456174497 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ857
