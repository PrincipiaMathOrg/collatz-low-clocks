set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 356.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 356, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 356 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 356.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ356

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










/-- Cell 0 at j = 356: u = 0 + 356*2 = 712, B = 410194, arrivals 152/179. -/
theorem cell0_arrivals :
    iter 152 410194 = 1 ∧ iter 179 3691745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410194 ↔ P 3691745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 410194 ≠ iter k 3691745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 356: u = 1 + 356*4 = 1425, B = 820882, arrivals 115/153. -/
theorem cell1_arrivals :
    iter 115 820882 = 1 ∧ iter 153 7387937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 820882 ↔ P 7387937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 152, value 2. -/
theorem cell1_meet : iter 152 820882 = iter 152 7387937 := by
  decide +kernel
/-- Cell 2 at j = 356: u = 7 + 356*8 = 2855, B = 1644562, arrivals 59/143. -/
theorem cell2_arrivals :
    iter 59 1644562 = 1 ∧ iter 143 14801057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1644562 ↔ P 14801057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 1644562 = iter 142 14801057 := by
  decide +kernel
/-- Cell 3 at j = 356: u = 11 + 356*16 = 5707, B = 3287314, arrivals 128/101. -/
theorem cell3_arrivals :
    iter 128 3287314 = 1 ∧ iter 101 29585825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3287314 ↔ P 29585825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3287314 ≠ iter k 29585825 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 356: u = 19 + 356*32 = 11411, B = 6572818, arrivals 129/110. -/
theorem cell4_arrivals :
    iter 129 6572818 = 1 ∧ iter 110 59155361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6572818 ↔ P 59155361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6572818 ≠ iter k 59155361 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 356: u = 3 + 356*64 = 22787, B = 13125394, arrivals 249/65. -/
theorem cell5_arrivals :
    iter 249 13125394 = 1 ∧ iter 65 118128545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13125394 ↔ P 118128545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 248, value 2. -/
theorem cell5_meet : iter 248 13125394 = iter 248 118128545 := by
  decide +kernel
/-- Cell 6 at j = 356: u = 99 + 356*128 = 45667, B = 26304274, arrivals 115/66. -/
theorem cell6_arrivals :
    iter 115 26304274 = 1 ∧ iter 66 236738465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26304274 ↔ P 236738465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 26304274 ≠ iter k 236738465 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 356: u = 35 + 356*256 = 91171, B = 52514578, arrivals 159/159. -/
theorem cell7_arrivals :
    iter 159 52514578 = 1 ∧ iter 159 472631201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52514578 ↔ P 472631201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 5257388. -/
theorem cell7_meet : iter 16 52514578 = iter 16 472631201 := by
  decide +kernel
/-- Cell 8 at j = 356: u = 419 + 356*512 = 182691, B = 105230098, arrivals 141/103. -/
theorem cell8_arrivals :
    iter 141 105230098 = 1 ∧ iter 103 947070881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105230098 ↔ P 947070881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 140, value 2. -/
theorem cell8_meet : iter 140 105230098 = iter 140 947070881 := by
  decide +kernel
/-- Cell 9 at j = 356: u = 675 + 356*1024 = 365219, B = 210366226, arrivals 150/69. -/
theorem cell9_arrivals :
    iter 150 210366226 = 1 ∧ iter 69 1893296033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210366226 ↔ P 1893296033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 210366226 ≠ iter k 1893296033 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 356: u = 163 + 356*2048 = 729251, B = 420048658, arrivals 70/189. -/
theorem cell10_arrivals :
    iter 70 420048658 = 1 ∧ iter 189 3780437921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420048658 ↔ P 3780437921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 420048658 ≠ iter k 3780437921 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 356: u = 1187 + 356*4096 = 1459363, B = 840593170, arrivals 228/136. -/
theorem cell11_arrivals :
    iter 228 840593170 = 1 ∧ iter 136 7565338529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 840593170 ↔ P 7565338529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 227, value 2. -/
theorem cell11_meet : iter 227 840593170 = iter 227 7565338529 := by
  decide +kernel
/-- Cell 12 at j = 356: u = 7331 + 356*8192 = 2923683, B = 1684041490, arrivals 88/172. -/
theorem cell12_arrivals :
    iter 88 1684041490 = 1 ∧ iter 172 15156373409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1684041490 ↔ P 15156373409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 1684041490 = iter 171 15156373409 := by
  decide +kernel
/-- Cell 13 at j = 356: u = 3235 + 356*16384 = 5835939, B = 3361500946, arrivals 211/192. -/
theorem cell13_arrivals :
    iter 211 3361500946 = 1 ∧ iter 192 30253508513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3361500946 ↔ P 30253508513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3361500946 ≠ iter k 30253508513 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 356: u = 11427 + 356*32768 = 11676835, B = 6725857042, arrivals 158/231. -/
theorem cell14_arrivals :
    iter 158 6725857042 = 1 ∧ iter 231 60532713377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6725857042 ↔ P 60532713377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6725857042 ≠ iter k 60532713377 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 356: u = 27811 + 356*131072 = 46689443, B = 26893119250, arrivals 241/141. -/
theorem cell16_arrivals :
    iter 241 26893119250 = 1 ∧ iter 141 242038073249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26893119250 ↔ P 242038073249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 26893119250 = iter 240 242038073249 := by
  decide +kernel
/-- Cell 17 at j = 356: u = 224419 + 356*262144 = 93547683, B = 53883465490, arrivals 253/242. -/
theorem cell17_arrivals :
    iter 253 53883465490 = 1 ∧ iter 242 484951189409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53883465490 ↔ P 484951189409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 53883465490 ≠ iter k 484951189409 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 356: u = 93347 + 356*524288 = 186739875, B = 107562168082, arrivals 170/189. -/
theorem cell18_arrivals :
    iter 170 107562168082 = 1 ∧ iter 189 968059512737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107562168082 ↔ P 968059512737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 107562168082 ≠ iter k 968059512737 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 356: u = 409824419 + 356*452984832 = 161672424611, B = 93123316576018, arrivals 183/229. -/
theorem cell28_arrivals :
    iter 183 93123316576018 = 1 ∧ iter 229 838109849184161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93123316576018 ↔ P 838109849184161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 93123316576018 = iter 228 838109849184161 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 356: [0, 3, 4, 6, 9, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 410194 ≠ iter k 3691745 ∧
    iter k 3287314 ≠ iter k 29585825 ∧
    iter k 6572818 ≠ iter k 59155361 ∧
    iter k 26304274 ≠ iter k 236738465 ∧
    iter k 210366226 ≠ iter k 1893296033 ∧
    iter k 420048658 ≠ iter k 3780437921 ∧
    iter k 3361500946 ≠ iter k 30253508513 ∧
    iter k 6725857042 ≠ iter k 60532713377 ∧
    iter k 53883465490 ≠ iter k 484951189409 ∧
    iter k 107562168082 ≠ iter k 968059512737 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ356
