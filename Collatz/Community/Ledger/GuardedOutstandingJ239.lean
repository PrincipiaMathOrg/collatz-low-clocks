set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 239.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 239, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 239 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 239.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ239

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










/-- Cell 0 at j = 239: u = 0 + 239*2 = 478, B = 275410, arrivals 115/115. -/
theorem cell0_arrivals :
    iter 115 275410 = 1 ∧ iter 115 2478689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275410 ↔ P 2478689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 32, value 8282. -/
theorem cell0_meet : iter 32 275410 = iter 32 2478689 := by
  decide +kernel
/-- Cell 1 at j = 239: u = 1 + 239*4 = 957, B = 551314, arrivals 51/97. -/
theorem cell1_arrivals :
    iter 51 551314 = 1 ∧ iter 97 4961825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551314 ↔ P 4961825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 551314 = iter 96 4961825 := by
  decide +kernel
/-- Cell 2 at j = 239: u = 7 + 239*8 = 1919, B = 1105426, arrivals 63/98. -/
theorem cell2_arrivals :
    iter 63 1105426 = 1 ∧ iter 98 9948833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105426 ↔ P 9948833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1105426 ≠ iter k 9948833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 239: u = 11 + 239*16 = 3835, B = 2209042, arrivals 118/99. -/
theorem cell3_arrivals :
    iter 118 2209042 = 1 ∧ iter 99 19881377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2209042 ↔ P 19881377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2209042 ≠ iter k 19881377 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 239: u = 19 + 239*32 = 7667, B = 4416274, arrivals 100/100. -/
theorem cell4_arrivals :
    iter 100 4416274 = 1 ∧ iter 100 39746465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4416274 ↔ P 39746465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 101. -/
theorem cell4_meet : iter 82 4416274 = iter 82 39746465 := by
  decide +kernel
/-- Cell 5 at j = 239: u = 3 + 239*64 = 15299, B = 8812306, arrivals 128/139. -/
theorem cell5_arrivals :
    iter 128 8812306 = 1 ∧ iter 139 79310753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8812306 ↔ P 79310753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 8812306 ≠ iter k 79310753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 239: u = 99 + 239*128 = 30691, B = 17678098, arrivals 159/129. -/
theorem cell6_arrivals :
    iter 159 17678098 = 1 ∧ iter 129 159102881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17678098 ↔ P 159102881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 17678098 = iter 158 159102881 := by
  decide +kernel
/-- Cell 7 at j = 239: u = 35 + 239*256 = 61219, B = 35262226, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 35262226 = 1 ∧ iter 103 317360033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35262226 ↔ P 317360033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 7942961. -/
theorem cell7_meet : iter 18 35262226 = iter 18 317360033 := by
  decide +kernel
/-- Cell 8 at j = 239: u = 419 + 239*512 = 122787, B = 70725394, arrivals 161/207. -/
theorem cell8_arrivals :
    iter 161 70725394 = 1 ∧ iter 207 636528545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70725394 ↔ P 636528545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 206, value 2. -/
theorem cell8_meet : iter 206 70725394 = iter 206 636528545 := by
  decide +kernel
/-- Cell 9 at j = 239: u = 675 + 239*1024 = 245411, B = 141356818, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 141356818 = 1 ∧ iter 170 1272211361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141356818 ↔ P 1272211361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 40, value 448274. -/
theorem cell9_meet : iter 40 141356818 = iter 40 1272211361 := by
  decide +kernel
/-- Cell 10 at j = 239: u = 163 + 239*2048 = 489635, B = 282029842, arrivals 144/144. -/
theorem cell10_arrivals :
    iter 144 282029842 = 1 ∧ iter 144 2538268577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282029842 ↔ P 2538268577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 75, value 125. -/
theorem cell10_meet : iter 75 282029842 = iter 75 2538268577 := by
  decide +kernel
/-- Cell 11 at j = 239: u = 1187 + 239*4096 = 980131, B = 564555538, arrivals 107/137. -/
theorem cell11_arrivals :
    iter 107 564555538 = 1 ∧ iter 137 5080999841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564555538 ↔ P 5080999841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 136, value 2. -/
theorem cell11_meet : iter 136 564555538 = iter 136 5080999841 := by
  decide +kernel
/-- Cell 12 at j = 239: u = 7331 + 239*8192 = 1965219, B = 1131966226, arrivals 108/135. -/
theorem cell12_arrivals :
    iter 108 1131966226 = 1 ∧ iter 135 10187696033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131966226 ↔ P 10187696033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1131966226 ≠ iter k 10187696033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 239: u = 3235 + 239*16384 = 3919011, B = 2257350418, arrivals 109/166. -/
theorem cell13_arrivals :
    iter 109 2257350418 = 1 ∧ iter 166 20316153761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2257350418 ↔ P 20316153761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2257350418 ≠ iter k 20316153761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 239: u = 11427 + 239*32768 = 7842979, B = 4517555986, arrivals 91/213. -/
theorem cell14_arrivals :
    iter 91 4517555986 = 1 ∧ iter 213 40658003873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4517555986 ↔ P 40658003873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 212, value 2. -/
theorem cell14_meet : iter 212 4517555986 = iter 212 40658003873 := by
  decide +kernel
/-- Cell 16 at j = 239: u = 27811 + 239*131072 = 31354019, B = 18059915026, arrivals 123/126. -/
theorem cell16_arrivals :
    iter 123 18059915026 = 1 ∧ iter 126 162539235233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18059915026 ↔ P 162539235233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 18059915026 ≠ iter k 162539235233 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 239: u = 224419 + 239*262144 = 62876835, B = 36217057042, arrivals 197/197. -/
theorem cell17_arrivals :
    iter 197 36217057042 = 1 ∧ iter 197 325953513377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36217057042 ↔ P 325953513377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 43, value 4785500. -/
theorem cell17_meet : iter 43 36217057042 = iter 43 325953513377 := by
  decide +kernel
/-- Cell 18 at j = 239: u = 93347 + 239*524288 = 125398179, B = 72229351186, arrivals 114/190. -/
theorem cell18_arrivals :
    iter 114 72229351186 = 1 ∧ iter 190 650064160673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72229351186 ↔ P 650064160673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 72229351186 = iter 189 650064160673 := by
  decide +kernel
/-- Cell 28 at j = 239: u = 409824419 + 239*452984832 = 108673199267, B = 62595762777874, arrivals 222/203. -/
theorem cell28_arrivals :
    iter 222 62595762777874 = 1 ∧ iter 203 563361865000865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62595762777874 ↔ P 563361865000865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 62595762777874 ≠ iter k 563361865000865 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 239: [2, 3, 5, 12, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1105426 ≠ iter k 9948833 ∧
    iter k 2209042 ≠ iter k 19881377 ∧
    iter k 8812306 ≠ iter k 79310753 ∧
    iter k 1131966226 ≠ iter k 10187696033 ∧
    iter k 2257350418 ≠ iter k 20316153761 ∧
    iter k 18059915026 ≠ iter k 162539235233 ∧
    iter k 62595762777874 ≠ iter k 563361865000865 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ239
