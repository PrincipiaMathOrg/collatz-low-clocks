set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3710.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3710, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3710 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3710.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3710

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










/-- Cell 0 at j = 3710: u = 0 + 3710*2 = 7420, B = 4274002, arrivals 100/222. -/
theorem cell0_arrivals :
    iter 100 4274002 = 1 ∧ iter 222 38466017 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4274002 ↔ P 38466017 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 221, value 2. -/
theorem cell0_meet : iter 221 4274002 = iter 221 38466017 := by
  decide +kernel
/-- Cell 1 at j = 3710: u = 1 + 3710*4 = 14841, B = 8548498, arrivals 139/101. -/
theorem cell1_arrivals :
    iter 139 8548498 = 1 ∧ iter 101 76936481 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8548498 ↔ P 76936481 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8548498 = iter 138 76936481 := by
  decide +kernel
/-- Cell 2 at j = 3710: u = 7 + 3710*8 = 29687, B = 17099794, arrivals 102/170. -/
theorem cell2_arrivals :
    iter 102 17099794 = 1 ∧ iter 170 153898145 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17099794 ↔ P 153898145 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 169, value 2. -/
theorem cell2_meet : iter 169 17099794 = iter 169 153898145 := by
  decide +kernel
/-- Cell 3 at j = 3710: u = 11 + 3710*16 = 59371, B = 34197778, arrivals 103/187. -/
theorem cell3_arrivals :
    iter 103 34197778 = 1 ∧ iter 187 307780001 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34197778 ↔ P 307780001 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 186, value 2. -/
theorem cell3_meet : iter 186 34197778 = iter 186 307780001 := by
  decide +kernel
/-- Cell 4 at j = 3710: u = 19 + 3710*32 = 118739, B = 68393746, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 68393746 = 1 ∧ iter 161 615543713 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68393746 ↔ P 615543713 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 366005. -/
theorem cell4_meet : iter 44 68393746 = iter 44 615543713 := by
  decide +kernel
/-- Cell 5 at j = 3710: u = 3 + 3710*64 = 237443, B = 136767250, arrivals 62/254. -/
theorem cell5_arrivals :
    iter 62 136767250 = 1 ∧ iter 254 1230905249 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136767250 ↔ P 1230905249 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 253, value 2. -/
theorem cell5_meet : iter 253 136767250 = iter 253 1230905249 := by
  decide +kernel
/-- Cell 6 at j = 3710: u = 99 + 3710*128 = 474979, B = 273587986, arrivals 106/128. -/
theorem cell6_arrivals :
    iter 106 273587986 = 1 ∧ iter 128 2462291873 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273587986 ↔ P 2462291873 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 273587986 = iter 127 2462291873 := by
  decide +kernel
/-- Cell 7 at j = 3710: u = 35 + 3710*256 = 949795, B = 547082002, arrivals 126/191. -/
theorem cell7_arrivals :
    iter 126 547082002 = 1 ∧ iter 191 4923738017 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547082002 ↔ P 4923738017 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 547082002 ≠ iter k 4923738017 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3710: u = 419 + 3710*512 = 1899939, B = 1094364946, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1094364946 = 1 ∧ iter 130 9849284513 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094364946 ↔ P 9849284513 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 123255074. -/
theorem cell8_meet : iter 19 1094364946 = iter 19 9849284513 := by
  decide +kernel
/-- Cell 9 at j = 3710: u = 675 + 3710*1024 = 3799715, B = 2188635922, arrivals 166/315. -/
theorem cell9_arrivals :
    iter 166 2188635922 = 1 ∧ iter 315 19697723297 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2188635922 ↔ P 19697723297 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2188635922 ≠ iter k 19697723297 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3710: u = 163 + 3710*2048 = 7598243, B = 4376588050, arrivals 110/132. -/
theorem cell10_arrivals :
    iter 110 4376588050 = 1 ∧ iter 132 39389292449 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4376588050 ↔ P 39389292449 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 2. -/
theorem cell10_meet : iter 131 4376588050 = iter 131 39389292449 := by
  decide +kernel
/-- Cell 11 at j = 3710: u = 1187 + 3710*4096 = 15197347, B = 8753671954, arrivals 168/233. -/
theorem cell11_arrivals :
    iter 168 8753671954 = 1 ∧ iter 233 78783047585 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8753671954 ↔ P 78783047585 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8753671954 ≠ iter k 78783047585 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3710: u = 7331 + 3710*8192 = 30399651, B = 17510199058, arrivals 196/134. -/
theorem cell12_arrivals :
    iter 196 17510199058 = 1 ∧ iter 134 157591791521 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17510199058 ↔ P 157591791521 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17510199058 = iter 195 157591791521 := by
  decide +kernel
/-- Cell 13 at j = 3710: u = 3235 + 3710*16384 = 60787875, B = 35013816082, arrivals 197/197. -/
theorem cell13_arrivals :
    iter 197 35013816082 = 1 ∧ iter 197 315124344737 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35013816082 ↔ P 315124344737 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 134, value 1343. -/
theorem cell13_meet : iter 134 35013816082 = iter 134 315124344737 := by
  decide +kernel
/-- Cell 14 at j = 3710: u = 11427 + 3710*32768 = 121580707, B = 70030487314, arrivals 117/182. -/
theorem cell14_arrivals :
    iter 117 70030487314 = 1 ∧ iter 182 630274385825 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70030487314 ↔ P 630274385825 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70030487314 ≠ iter k 630274385825 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3710: u = 27811 + 3710*131072 = 486304931, B = 280111640338, arrivals 211/154. -/
theorem cell16_arrivals :
    iter 211 280111640338 = 1 ∧ iter 154 2521004763041 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280111640338 ↔ P 2521004763041 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 280111640338 ≠ iter k 2521004763041 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3710: u = 224419 + 3710*262144 = 972778659, B = 560320507666, arrivals 201/169. -/
theorem cell17_arrivals :
    iter 201 560320507666 = 1 ∧ iter 169 5042884568993 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560320507666 ↔ P 5042884568993 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 560320507666 = iter 200 5042884568993 := by
  decide +kernel
/-- Cell 18 at j = 3710: u = 93347 + 3710*524288 = 1945201827, B = 1120436252434, arrivals 194/194. -/
theorem cell18_arrivals :
    iter 194 1120436252434 = 1 ∧ iter 194 10083926271905 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1120436252434 ↔ P 10083926271905 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 66, value 28137638. -/
theorem cell18_meet : iter 66 1120436252434 = iter 66 10083926271905 := by
  decide +kernel
/-- Cell 28 at j = 3710: u = 409824419 + 3710*452984832 = 1680983551139, B = 968246525456146, arrivals 207/207. -/
theorem cell28_arrivals :
    iter 207 968246525456146 = 1 ∧ iter 207 8714218729105313 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968246525456146 ↔ P 8714218729105313 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 147, value 122267. -/
theorem cell28_meet : iter 147 968246525456146 = iter 147 8714218729105313 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3710: [7, 9, 11, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 547082002 ≠ iter k 4923738017 ∧
    iter k 2188635922 ≠ iter k 19697723297 ∧
    iter k 8753671954 ≠ iter k 78783047585 ∧
    iter k 70030487314 ≠ iter k 630274385825 ∧
    iter k 280111640338 ≠ iter k 2521004763041 :=
  ⟨cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3710
