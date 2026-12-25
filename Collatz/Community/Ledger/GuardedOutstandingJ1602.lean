set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1602.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1602, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1602 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1602.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1602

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










/-- Cell 0 at j = 1602: u = 0 + 1602*2 = 3204, B = 1845586, arrivals 151/86. -/
theorem cell0_arrivals :
    iter 151 1845586 = 1 ∧ iter 86 16610273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1845586 ↔ P 16610273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1845586 ≠ iter k 16610273 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1602: u = 1 + 1602*4 = 6409, B = 3691666, arrivals 133/114. -/
theorem cell1_arrivals :
    iter 133 3691666 = 1 ∧ iter 114 33224993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3691666 ↔ P 33224993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3691666 ≠ iter k 33224993 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1602: u = 7 + 1602*8 = 12823, B = 7386130, arrivals 134/172. -/
theorem cell2_arrivals :
    iter 134 7386130 = 1 ∧ iter 172 66475169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7386130 ↔ P 66475169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 171, value 2. -/
theorem cell2_meet : iter 171 7386130 = iter 171 66475169 := by
  decide +kernel
/-- Cell 3 at j = 1602: u = 11 + 1602*16 = 25643, B = 14770450, arrivals 97/108. -/
theorem cell3_arrivals :
    iter 97 14770450 = 1 ∧ iter 108 132934049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14770450 ↔ P 132934049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14770450 ≠ iter k 132934049 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1602: u = 19 + 1602*32 = 51283, B = 29539090, arrivals 112/144. -/
theorem cell4_arrivals :
    iter 112 29539090 = 1 ∧ iter 144 265851809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29539090 ↔ P 265851809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 29539090 = iter 143 265851809 := by
  decide +kernel
/-- Cell 5 at j = 1602: u = 3 + 1602*64 = 102531, B = 59057938, arrivals 202/197. -/
theorem cell5_arrivals :
    iter 202 59057938 = 1 ∧ iter 197 531521441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59057938 ↔ P 531521441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 59057938 ≠ iter k 531521441 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1602: u = 99 + 1602*128 = 205155, B = 118169362, arrivals 184/130. -/
theorem cell6_arrivals :
    iter 184 118169362 = 1 ∧ iter 130 1063524257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118169362 ↔ P 1063524257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 183, value 2. -/
theorem cell6_meet : iter 183 118169362 = iter 183 1063524257 := by
  decide +kernel
/-- Cell 7 at j = 1602: u = 35 + 1602*256 = 410147, B = 236244754, arrivals 131/63. -/
theorem cell7_arrivals :
    iter 131 236244754 = 1 ∧ iter 63 2126202785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236244754 ↔ P 2126202785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 130, value 2. -/
theorem cell7_meet : iter 130 236244754 = iter 130 2126202785 := by
  decide +kernel
/-- Cell 8 at j = 1602: u = 419 + 1602*512 = 820643, B = 472690450, arrivals 178/116. -/
theorem cell8_arrivals :
    iter 178 472690450 = 1 ∧ iter 116 4254214049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472690450 ↔ P 4254214049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 177, value 2. -/
theorem cell8_meet : iter 177 472690450 = iter 177 4254214049 := by
  decide +kernel
/-- Cell 9 at j = 1602: u = 675 + 1602*1024 = 1641123, B = 945286930, arrivals 117/117. -/
theorem cell9_arrivals :
    iter 117 945286930 = 1 ∧ iter 117 8507582369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945286930 ↔ P 8507582369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 84, value 5348. -/
theorem cell9_meet : iter 84 945286930 = iter 84 8507582369 := by
  decide +kernel
/-- Cell 10 at j = 1602: u = 163 + 1602*2048 = 3281059, B = 1889890066, arrivals 180/207. -/
theorem cell10_arrivals :
    iter 180 1889890066 = 1 ∧ iter 207 17009010593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1889890066 ↔ P 17009010593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1889890066 ≠ iter k 17009010593 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1602: u = 1187 + 1602*4096 = 6562979, B = 3780275986, arrivals 143/119. -/
theorem cell11_arrivals :
    iter 143 3780275986 = 1 ∧ iter 119 34022483873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3780275986 ↔ P 34022483873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 142, value 2. -/
theorem cell11_meet : iter 142 3780275986 = iter 142 34022483873 := by
  decide +kernel
/-- Cell 12 at j = 1602: u = 7331 + 1602*8192 = 13130915, B = 7563407122, arrivals 190/182. -/
theorem cell12_arrivals :
    iter 190 7563407122 = 1 ∧ iter 182 68070664097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7563407122 ↔ P 68070664097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 189, value 2. -/
theorem cell12_meet : iter 189 7563407122 = iter 189 68070664097 := by
  decide +kernel
/-- Cell 13 at j = 1602: u = 3235 + 1602*16384 = 26250403, B = 15120232210, arrivals 183/183. -/
theorem cell13_arrivals :
    iter 183 15120232210 = 1 ∧ iter 183 136082089889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15120232210 ↔ P 136082089889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 2844659. -/
theorem cell13_meet : iter 52 15120232210 = iter 52 136082089889 := by
  decide +kernel
/-- Cell 14 at j = 1602: u = 11427 + 1602*32768 = 52505763, B = 30243319570, arrivals 122/138. -/
theorem cell14_arrivals :
    iter 122 30243319570 = 1 ∧ iter 138 272189876129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30243319570 ↔ P 272189876129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 2. -/
theorem cell14_meet : iter 137 30243319570 = iter 137 272189876129 := by
  decide +kernel
/-- Cell 16 at j = 1602: u = 27811 + 1602*131072 = 210005155, B = 120962969362, arrivals 102/259. -/
theorem cell16_arrivals :
    iter 102 120962969362 = 1 ∧ iter 259 1088666724257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120962969362 ↔ P 1088666724257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 120962969362 ≠ iter k 1088666724257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1602: u = 224419 + 1602*262144 = 420179107, B = 242023165714, arrivals 214/130. -/
theorem cell17_arrivals :
    iter 214 242023165714 = 1 ∧ iter 130 2178208491425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242023165714 ↔ P 2178208491425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 242023165714 = iter 213 2178208491425 := by
  decide +kernel
/-- Cell 18 at j = 1602: u = 93347 + 1602*524288 = 840002723, B = 483841568530, arrivals 280/280. -/
theorem cell18_arrivals :
    iter 280 483841568530 = 1 ∧ iter 280 4354574116769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 483841568530 ↔ P 4354574116769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 97, value 59186153. -/
theorem cell18_meet : iter 97 483841568530 = iter 97 4354574116769 := by
  decide +kernel
/-- Cell 28 at j = 1602: u = 409824419 + 1602*452984832 = 726091525283, B = 418228718563090, arrivals 350/182. -/
theorem cell28_arrivals :
    iter 350 418228718563090 = 1 ∧ iter 182 3764058467067809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 418228718563090 ↔ P 3764058467067809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 349, value 2. -/
theorem cell28_meet : iter 349 418228718563090 = iter 349 3764058467067809 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1602: [0, 1, 3, 5, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1845586 ≠ iter k 16610273 ∧
    iter k 3691666 ≠ iter k 33224993 ∧
    iter k 14770450 ≠ iter k 132934049 ∧
    iter k 59057938 ≠ iter k 531521441 ∧
    iter k 1889890066 ≠ iter k 17009010593 ∧
    iter k 120962969362 ≠ iter k 1088666724257 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1602
