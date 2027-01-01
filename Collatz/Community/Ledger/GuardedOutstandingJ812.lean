set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 812.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 812, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 812 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 812.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ812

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










/-- Cell 0 at j = 812: u = 0 + 812*2 = 1624, B = 935506, arrivals 112/88. -/
theorem cell0_arrivals :
    iter 112 935506 = 1 ∧ iter 88 8419553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935506 ↔ P 8419553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 935506 = iter 111 8419553 := by
  decide +kernel
/-- Cell 1 at j = 812: u = 1 + 812*4 = 3249, B = 1871506, arrivals 132/189. -/
theorem cell1_arrivals :
    iter 132 1871506 = 1 ∧ iter 189 16843553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1871506 ↔ P 16843553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1871506 ≠ iter k 16843553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 812: u = 7 + 812*8 = 6503, B = 3745810, arrivals 90/179. -/
theorem cell2_arrivals :
    iter 90 3745810 = 1 ∧ iter 179 33712289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3745810 ↔ P 33712289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3745810 ≠ iter k 33712289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 812: u = 11 + 812*16 = 13003, B = 7489810, arrivals 126/175. -/
theorem cell3_arrivals :
    iter 126 7489810 = 1 ∧ iter 175 67408289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7489810 ↔ P 67408289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7489810 ≠ iter k 67408289 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 812: u = 19 + 812*32 = 26003, B = 14977810, arrivals 135/135. -/
theorem cell4_arrivals :
    iter 135 14977810 = 1 ∧ iter 135 134800289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14977810 ↔ P 134800289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 800624. -/
theorem cell4_meet : iter 28 14977810 = iter 28 134800289 := by
  decide +kernel
/-- Cell 5 at j = 812: u = 3 + 812*64 = 51971, B = 29935378, arrivals 93/266. -/
theorem cell5_arrivals :
    iter 93 29935378 = 1 ∧ iter 266 269418401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29935378 ↔ P 269418401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 29935378 ≠ iter k 269418401 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 812: u = 99 + 812*128 = 104035, B = 59924242, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 59924242 = 1 ∧ iter 94 539318177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59924242 ↔ P 539318177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 5061818. -/
theorem cell6_meet : iter 21 59924242 = iter 21 539318177 := by
  decide +kernel
/-- Cell 7 at j = 812: u = 35 + 812*256 = 207907, B = 119754514, arrivals 157/157. -/
theorem cell7_arrivals :
    iter 157 119754514 = 1 ∧ iter 157 1077790625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119754514 ↔ P 1077790625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11988974. -/
theorem cell7_meet : iter 16 119754514 = iter 16 1077790625 := by
  decide +kernel
/-- Cell 8 at j = 812: u = 419 + 812*512 = 416163, B = 239709970, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 239709970 = 1 ∧ iter 185 2157389729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239709970 ↔ P 2157389729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 70, value 274286. -/
theorem cell8_meet : iter 70 239709970 = iter 70 2157389729 := by
  decide +kernel
/-- Cell 9 at j = 812: u = 675 + 812*1024 = 832163, B = 479325970, arrivals 97/205. -/
theorem cell9_arrivals :
    iter 97 479325970 = 1 ∧ iter 205 4313933729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479325970 ↔ P 4313933729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 479325970 = iter 204 4313933729 := by
  decide +kernel
/-- Cell 10 at j = 812: u = 163 + 812*2048 = 1663139, B = 957968146, arrivals 160/130. -/
theorem cell10_arrivals :
    iter 160 957968146 = 1 ∧ iter 130 8621713313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957968146 ↔ P 8621713313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 957968146 = iter 159 8621713313 := by
  decide +kernel
/-- Cell 11 at j = 812: u = 1187 + 812*4096 = 3327139, B = 1916432146, arrivals 237/237. -/
theorem cell11_arrivals :
    iter 237 1916432146 = 1 ∧ iter 237 17247889313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1916432146 ↔ P 17247889313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 18733295. -/
theorem cell11_meet : iter 78 1916432146 = iter 78 17247889313 := by
  decide +kernel
/-- Cell 12 at j = 812: u = 7331 + 812*8192 = 6659235, B = 3835719442, arrivals 100/132. -/
theorem cell12_arrivals :
    iter 100 3835719442 = 1 ∧ iter 132 34521474977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3835719442 ↔ P 34521474977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2. -/
theorem cell12_meet : iter 131 3835719442 = iter 131 34521474977 := by
  decide +kernel
/-- Cell 13 at j = 812: u = 3235 + 812*16384 = 13307043, B = 7664856850, arrivals 163/133. -/
theorem cell13_arrivals :
    iter 163 7664856850 = 1 ∧ iter 133 68983711649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7664856850 ↔ P 68983711649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 162, value 2. -/
theorem cell13_meet : iter 162 7664856850 = iter 162 68983711649 := by
  decide +kernel
/-- Cell 14 at j = 812: u = 11427 + 812*32768 = 26619043, B = 15332568850, arrivals 186/153. -/
theorem cell14_arrivals :
    iter 186 15332568850 = 1 ∧ iter 153 137993119649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15332568850 ↔ P 137993119649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15332568850 ≠ iter k 137993119649 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 812: u = 27811 + 812*131072 = 106458275, B = 61319966482, arrivals 212/231. -/
theorem cell16_arrivals :
    iter 212 61319966482 = 1 ∧ iter 231 551879698337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61319966482 ↔ P 551879698337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 61319966482 ≠ iter k 551879698337 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 812: u = 224419 + 812*262144 = 213085347, B = 122737159954, arrivals 121/289. -/
theorem cell17_arrivals :
    iter 121 122737159954 = 1 ∧ iter 289 1104634439585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122737159954 ↔ P 1104634439585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 288, value 2. -/
theorem cell17_meet : iter 288 122737159954 = iter 288 1104634439585 := by
  decide +kernel
/-- Cell 18 at j = 812: u = 93347 + 812*524288 = 425815203, B = 245269557010, arrivals 141/241. -/
theorem cell18_arrivals :
    iter 141 245269557010 = 1 ∧ iter 241 2207426013089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245269557010 ↔ P 2207426013089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 240, value 2. -/
theorem cell18_meet : iter 240 245269557010 = iter 240 2207426013089 := by
  decide +kernel
/-- Cell 28 at j = 812: u = 409824419 + 812*452984832 = 368233508003, B = 212102500609810, arrivals 284/284. -/
theorem cell28_arrivals :
    iter 284 212102500609810 = 1 ∧ iter 284 1908922505488289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212102500609810 ↔ P 1908922505488289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 1870504094. -/
theorem cell28_meet : iter 58 212102500609810 = iter 58 1908922505488289 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 812: [1, 2, 3, 5, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1871506 ≠ iter k 16843553 ∧
    iter k 3745810 ≠ iter k 33712289 ∧
    iter k 7489810 ≠ iter k 67408289 ∧
    iter k 29935378 ≠ iter k 269418401 ∧
    iter k 15332568850 ≠ iter k 137993119649 ∧
    iter k 61319966482 ≠ iter k 551879698337 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ812
