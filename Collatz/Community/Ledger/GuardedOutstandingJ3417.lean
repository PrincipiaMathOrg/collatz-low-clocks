set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3417.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3417, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3417 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3417.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3417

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










/-- Cell 0 at j = 3417: u = 0 + 3417*2 = 6834, B = 3936466, arrivals 206/95. -/
theorem cell0_arrivals :
    iter 206 3936466 = 1 ∧ iter 95 35428193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3936466 ↔ P 35428193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3936466 ≠ iter k 35428193 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3417: u = 1 + 3417*4 = 13669, B = 7873426, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 7873426 = 1 ∧ iter 77 70860833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7873426 ↔ P 70860833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 56180. -/
theorem cell1_meet : iter 42 7873426 = iter 42 70860833 := by
  decide +kernel
/-- Cell 2 at j = 3417: u = 7 + 3417*8 = 27343, B = 15749650, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 15749650 = 1 ∧ iter 86 141746849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15749650 ↔ P 141746849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 157853. -/
theorem cell2_meet : iter 32 15749650 = iter 32 141746849 := by
  decide +kernel
/-- Cell 3 at j = 3417: u = 11 + 3417*16 = 54683, B = 31497490, arrivals 171/101. -/
theorem cell3_arrivals :
    iter 171 31497490 = 1 ∧ iter 101 283477409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31497490 ↔ P 283477409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 31497490 = iter 170 283477409 := by
  decide +kernel
/-- Cell 4 at j = 3417: u = 19 + 3417*32 = 109363, B = 62993170, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 62993170 = 1 ∧ iter 88 566938529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62993170 ↔ P 566938529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 2130824. -/
theorem cell4_meet : iter 35 62993170 = iter 35 566938529 := by
  decide +kernel
/-- Cell 5 at j = 3417: u = 3 + 3417*64 = 218691, B = 125966098, arrivals 184/103. -/
theorem cell5_arrivals :
    iter 184 125966098 = 1 ∧ iter 103 1133694881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125966098 ↔ P 1133694881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125966098 ≠ iter k 1133694881 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3417: u = 99 + 3417*128 = 437475, B = 251985682, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 251985682 = 1 ∧ iter 104 2267871137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251985682 ↔ P 2267871137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 92, value 452. -/
theorem cell6_meet : iter 92 251985682 = iter 92 2267871137 := by
  decide +kernel
/-- Cell 7 at j = 3417: u = 35 + 3417*256 = 874787, B = 503877394, arrivals 205/205. -/
theorem cell7_arrivals :
    iter 205 503877394 = 1 ∧ iter 205 4534896545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503877394 ↔ P 4534896545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 75666953. -/
theorem cell7_meet : iter 17 503877394 = iter 17 4534896545 := by
  decide +kernel
/-- Cell 8 at j = 3417: u = 419 + 3417*512 = 1749923, B = 1007955730, arrivals 176/106. -/
theorem cell8_arrivals :
    iter 176 1007955730 = 1 ∧ iter 106 9071601569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007955730 ↔ P 9071601569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1007955730 = iter 175 9071601569 := by
  decide +kernel
/-- Cell 9 at j = 3417: u = 675 + 3417*1024 = 3499683, B = 2015817490, arrivals 123/107. -/
theorem cell9_arrivals :
    iter 123 2015817490 = 1 ∧ iter 107 18142357409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2015817490 ↔ P 18142357409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 2015817490 = iter 122 18142357409 := by
  decide +kernel
/-- Cell 10 at j = 3417: u = 163 + 3417*2048 = 6998179, B = 4030951186, arrivals 216/108. -/
theorem cell10_arrivals :
    iter 216 4030951186 = 1 ∧ iter 108 36278560673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4030951186 ↔ P 36278560673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 215, value 2. -/
theorem cell10_meet : iter 215 4030951186 = iter 215 36278560673 := by
  decide +kernel
/-- Cell 11 at j = 3417: u = 1187 + 3417*4096 = 13997219, B = 8062398226, arrivals 109/87. -/
theorem cell11_arrivals :
    iter 109 8062398226 = 1 ∧ iter 87 72561584033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8062398226 ↔ P 72561584033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 2. -/
theorem cell11_meet : iter 108 8062398226 = iter 108 72561584033 := by
  decide +kernel
/-- Cell 12 at j = 3417: u = 7331 + 3417*8192 = 27999395, B = 16127651602, arrivals 180/283. -/
theorem cell12_arrivals :
    iter 180 16127651602 = 1 ∧ iter 283 145148864417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16127651602 ↔ P 145148864417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16127651602 ≠ iter k 145148864417 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3417: u = 3235 + 3417*16384 = 55987363, B = 32248721170, arrivals 111/143. -/
theorem cell13_arrivals :
    iter 111 32248721170 = 1 ∧ iter 143 290238490529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32248721170 ↔ P 290238490529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 32248721170 = iter 142 290238490529 := by
  decide +kernel
/-- Cell 14 at j = 3417: u = 11427 + 3417*32768 = 111979683, B = 64500297490, arrivals 144/247. -/
theorem cell14_arrivals :
    iter 144 64500297490 = 1 ∧ iter 247 580502677409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64500297490 ↔ P 580502677409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64500297490 ≠ iter k 580502677409 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3417: u = 27811 + 3417*131072 = 447900835, B = 257990881042, arrivals 146/92. -/
theorem cell16_arrivals :
    iter 146 257990881042 = 1 ∧ iter 92 2321917929377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257990881042 ↔ P 2321917929377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 145, value 2. -/
theorem cell16_meet : iter 145 257990881042 = iter 145 2321917929377 := by
  decide +kernel
/-- Cell 17 at j = 3417: u = 224419 + 3417*262144 = 895970467, B = 516078989074, arrivals 196/115. -/
theorem cell17_arrivals :
    iter 196 516078989074 = 1 ∧ iter 115 4644710901665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 516078989074 ↔ P 4644710901665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 516078989074 ≠ iter k 4644710901665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3417: u = 93347 + 3417*524288 = 1791585443, B = 1031953215250, arrivals 205/205. -/
theorem cell18_arrivals :
    iter 205 1031953215250 = 1 ∧ iter 205 9287578937249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031953215250 ↔ P 9287578937249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 121, value 1829. -/
theorem cell18_meet : iter 121 1031953215250 = iter 121 9287578937249 := by
  decide +kernel
/-- Cell 28 at j = 3417: u = 409824419 + 3417*452984832 = 1548258995363, B = 891797181329170, arrivals 153/153. -/
theorem cell28_arrivals :
    iter 153 891797181329170 = 1 ∧ iter 153 8026174631962529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891797181329170 ↔ P 8026174631962529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 186210888464. -/
theorem cell28_meet : iter 36 891797181329170 = iter 36 8026174631962529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3417: [0, 5, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3936466 ≠ iter k 35428193 ∧
    iter k 125966098 ≠ iter k 1133694881 ∧
    iter k 16127651602 ≠ iter k 145148864417 ∧
    iter k 64500297490 ≠ iter k 580502677409 ∧
    iter k 516078989074 ≠ iter k 4644710901665 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3417
