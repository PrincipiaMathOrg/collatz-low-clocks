set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1069.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1069, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1069 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1069.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1069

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










/-- Cell 0 at j = 1069: u = 0 + 1069*2 = 2138, B = 1231570, arrivals 106/152. -/
theorem cell0_arrivals :
    iter 106 1231570 = 1 ∧ iter 152 11084129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1231570 ↔ P 11084129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 1231570 = iter 151 11084129 := by
  decide +kernel
/-- Cell 1 at j = 1069: u = 1 + 1069*4 = 4277, B = 2463634, arrivals 69/126. -/
theorem cell1_arrivals :
    iter 69 2463634 = 1 ∧ iter 126 22172705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2463634 ↔ P 22172705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2463634 ≠ iter k 22172705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1069: u = 7 + 1069*8 = 8559, B = 4930066, arrivals 227/97. -/
theorem cell2_arrivals :
    iter 227 4930066 = 1 ∧ iter 97 44370593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4930066 ↔ P 44370593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 226, value 2. -/
theorem cell2_meet : iter 226 4930066 = iter 226 44370593 := by
  decide +kernel
/-- Cell 3 at j = 1069: u = 11 + 1069*16 = 17115, B = 9858322, arrivals 98/239. -/
theorem cell3_arrivals :
    iter 98 9858322 = 1 ∧ iter 239 88724897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9858322 ↔ P 88724897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9858322 ≠ iter k 88724897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1069: u = 19 + 1069*32 = 34227, B = 19714834, arrivals 240/129. -/
theorem cell4_arrivals :
    iter 240 19714834 = 1 ∧ iter 129 177433505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19714834 ↔ P 177433505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 19714834 ≠ iter k 177433505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1069: u = 3 + 1069*64 = 68419, B = 39409426, arrivals 130/130. -/
theorem cell5_arrivals :
    iter 130 39409426 = 1 ∧ iter 130 354684833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39409426 ↔ P 354684833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 53444. -/
theorem cell5_meet : iter 65 39409426 = iter 65 354684833 := by
  decide +kernel
/-- Cell 6 at j = 1069: u = 99 + 1069*128 = 136931, B = 78872338, arrivals 131/115. -/
theorem cell6_arrivals :
    iter 131 78872338 = 1 ∧ iter 115 709851041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78872338 ↔ P 709851041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 130, value 2. -/
theorem cell6_meet : iter 130 78872338 = iter 130 709851041 := by
  decide +kernel
/-- Cell 7 at j = 1069: u = 35 + 1069*256 = 273699, B = 157650706, arrivals 116/159. -/
theorem cell7_arrivals :
    iter 116 157650706 = 1 ∧ iter 159 1418856353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157650706 ↔ P 1418856353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 157650706 ≠ iter k 1418856353 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1069: u = 419 + 1069*512 = 547747, B = 315502354, arrivals 76/133. -/
theorem cell8_arrivals :
    iter 76 315502354 = 1 ∧ iter 133 2839521185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315502354 ↔ P 2839521185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 315502354 ≠ iter k 2839521185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1069: u = 675 + 1069*1024 = 1095331, B = 630910738, arrivals 104/310. -/
theorem cell9_arrivals :
    iter 104 630910738 = 1 ∧ iter 310 5678196641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 630910738 ↔ P 5678196641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 309, value 2. -/
theorem cell9_meet : iter 309 630910738 = iter 309 5678196641 := by
  decide +kernel
/-- Cell 10 at j = 1069: u = 163 + 1069*2048 = 2189475, B = 1261137682, arrivals 162/135. -/
theorem cell10_arrivals :
    iter 162 1261137682 = 1 ∧ iter 135 11350239137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1261137682 ↔ P 11350239137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1261137682 ≠ iter k 11350239137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1069: u = 1187 + 1069*4096 = 4379811, B = 2522771218, arrivals 209/209. -/
theorem cell11_arrivals :
    iter 209 2522771218 = 1 ∧ iter 209 22704940961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2522771218 ↔ P 22704940961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 203, value 20. -/
theorem cell11_meet : iter 203 2522771218 = iter 203 22704940961 := by
  decide +kernel
/-- Cell 12 at j = 1069: u = 7331 + 1069*8192 = 8764579, B = 5048397586, arrivals 153/275. -/
theorem cell12_arrivals :
    iter 153 5048397586 = 1 ∧ iter 275 45435578273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5048397586 ↔ P 45435578273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 274, value 2. -/
theorem cell12_meet : iter 274 5048397586 = iter 274 45435578273 := by
  decide +kernel
/-- Cell 13 at j = 1069: u = 3235 + 1069*16384 = 17517731, B = 10090213138, arrivals 211/238. -/
theorem cell13_arrivals :
    iter 211 10090213138 = 1 ∧ iter 238 90811918241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10090213138 ↔ P 90811918241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10090213138 ≠ iter k 90811918241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1069: u = 11427 + 1069*32768 = 35040419, B = 20183281426, arrivals 123/223. -/
theorem cell14_arrivals :
    iter 123 20183281426 = 1 ∧ iter 223 181649532833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20183281426 ↔ P 181649532833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 222, value 2. -/
theorem cell14_meet : iter 222 20183281426 = iter 222 181649532833 := by
  decide +kernel
/-- Cell 16 at j = 1069: u = 27811 + 1069*131072 = 140143779, B = 80722816786, arrivals 125/214. -/
theorem cell16_arrivals :
    iter 125 80722816786 = 1 ∧ iter 214 726505351073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80722816786 ↔ P 726505351073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 80722816786 ≠ iter k 726505351073 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1069: u = 224419 + 1069*262144 = 280456355, B = 161542860562, arrivals 180/242. -/
theorem cell17_arrivals :
    iter 180 161542860562 = 1 ∧ iter 242 1453885745057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161542860562 ↔ P 1453885745057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 161542860562 = iter 241 1453885745057 := by
  decide +kernel
/-- Cell 18 at j = 1069: u = 93347 + 1069*524288 = 560557219, B = 322880958226, arrivals 216/216. -/
theorem cell18_arrivals :
    iter 216 322880958226 = 1 ∧ iter 216 2905928624033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 322880958226 ↔ P 2905928624033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 49, value 5999555. -/
theorem cell18_meet : iter 49 322880958226 = iter 49 2905928624033 := by
  decide +kernel
/-- Cell 28 at j = 1069: u = 409824419 + 1069*452984832 = 484650609827, B = 279158751260434, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 279158751260434 = 1 ∧ iter 164 2512428761343905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279158751260434 ↔ P 2512428761343905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 1172387. -/
theorem cell28_meet : iter 115 279158751260434 = iter 115 2512428761343905 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1069: [1, 3, 4, 7, 8, 10, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2463634 ≠ iter k 22172705 ∧
    iter k 9858322 ≠ iter k 88724897 ∧
    iter k 19714834 ≠ iter k 177433505 ∧
    iter k 157650706 ≠ iter k 1418856353 ∧
    iter k 315502354 ≠ iter k 2839521185 ∧
    iter k 1261137682 ≠ iter k 11350239137 ∧
    iter k 10090213138 ≠ iter k 90811918241 ∧
    iter k 80722816786 ≠ iter k 726505351073 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1069
