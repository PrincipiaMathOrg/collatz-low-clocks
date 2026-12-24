set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1175.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1175, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1175 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1175.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1175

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










/-- Cell 0 at j = 1175: u = 0 + 1175*2 = 2350, B = 1353682, arrivals 149/149. -/
theorem cell0_arrivals :
    iter 149 1353682 = 1 ∧ iter 149 12183137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1353682 ↔ P 12183137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 71, value 776. -/
theorem cell0_meet : iter 71 1353682 = iter 71 12183137 := by
  decide +kernel
/-- Cell 1 at j = 1175: u = 1 + 1175*4 = 4701, B = 2707858, arrivals 104/93. -/
theorem cell1_arrivals :
    iter 104 2707858 = 1 ∧ iter 93 24370721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2707858 ↔ P 24370721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2707858 ≠ iter k 24370721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1175: u = 7 + 1175*8 = 9407, B = 5418514, arrivals 235/151. -/
theorem cell2_arrivals :
    iter 235 5418514 = 1 ∧ iter 151 48766625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5418514 ↔ P 48766625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 234, value 2. -/
theorem cell2_meet : iter 234 5418514 = iter 234 48766625 := by
  decide +kernel
/-- Cell 3 at j = 1175: u = 11 + 1175*16 = 18811, B = 10835218, arrivals 68/63. -/
theorem cell3_arrivals :
    iter 68 10835218 = 1 ∧ iter 63 97516961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10835218 ↔ P 97516961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10835218 ≠ iter k 97516961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1175: u = 19 + 1175*32 = 37619, B = 21668626, arrivals 126/161. -/
theorem cell4_arrivals :
    iter 126 21668626 = 1 ∧ iter 161 195017633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21668626 ↔ P 195017633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21668626 ≠ iter k 195017633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1175: u = 3 + 1175*64 = 75203, B = 43317010, arrivals 81/116. -/
theorem cell5_arrivals :
    iter 81 43317010 = 1 ∧ iter 116 389853089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43317010 ↔ P 389853089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 43317010 ≠ iter k 389853089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1175: u = 99 + 1175*128 = 150499, B = 86687506, arrivals 163/98. -/
theorem cell6_arrivals :
    iter 163 86687506 = 1 ∧ iter 98 780187553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86687506 ↔ P 780187553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 86687506 ≠ iter k 780187553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1175: u = 35 + 1175*256 = 300835, B = 173281042, arrivals 156/129. -/
theorem cell7_arrivals :
    iter 156 173281042 = 1 ∧ iter 129 1559529377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173281042 ↔ P 1559529377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 173281042 ≠ iter k 1559529377 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1175: u = 419 + 1175*512 = 602019, B = 346763026, arrivals 241/138. -/
theorem cell8_arrivals :
    iter 241 346763026 = 1 ∧ iter 138 3120867233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346763026 ↔ P 3120867233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 346763026 ≠ iter k 3120867233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1175: u = 675 + 1175*1024 = 1203875, B = 693432082, arrivals 69/169. -/
theorem cell9_arrivals :
    iter 69 693432082 = 1 ∧ iter 169 6240888737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693432082 ↔ P 6240888737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 693432082 = iter 168 6240888737 := by
  decide +kernel
/-- Cell 10 at j = 1175: u = 163 + 1175*2048 = 2406563, B = 1386180370, arrivals 121/86. -/
theorem cell10_arrivals :
    iter 121 1386180370 = 1 ∧ iter 86 12475623329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1386180370 ↔ P 12475623329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1386180370 ≠ iter k 12475623329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1175: u = 1187 + 1175*4096 = 4813987, B = 2772856594, arrivals 122/141. -/
theorem cell11_arrivals :
    iter 122 2772856594 = 1 ∧ iter 141 24955709345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2772856594 ↔ P 24955709345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2772856594 ≠ iter k 24955709345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1175: u = 7331 + 1175*8192 = 9632931, B = 5548568338, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 5548568338 = 1 ∧ iter 199 49937115041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5548568338 ↔ P 49937115041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 109, value 4475. -/
theorem cell12_meet : iter 109 5548568338 = iter 109 49937115041 := by
  decide +kernel
/-- Cell 13 at j = 1175: u = 3235 + 1175*16384 = 19254435, B = 11090554642, arrivals 162/143. -/
theorem cell13_arrivals :
    iter 162 11090554642 = 1 ∧ iter 143 99814991777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11090554642 ↔ P 99814991777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11090554642 ≠ iter k 99814991777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1175: u = 11427 + 1175*32768 = 38513827, B = 22183964434, arrivals 182/182. -/
theorem cell14_arrivals :
    iter 182 22183964434 = 1 ∧ iter 182 199655679905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22183964434 ↔ P 199655679905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 20. -/
theorem cell14_meet : iter 176 22183964434 = iter 176 199655679905 := by
  decide +kernel
/-- Cell 16 at j = 1175: u = 27811 + 1175*131072 = 154037411, B = 88725548818, arrivals 268/268. -/
theorem cell16_arrivals :
    iter 268 88725548818 = 1 ∧ iter 268 798529939361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88725548818 ↔ P 798529939361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 41684078. -/
theorem cell16_meet : iter 38 88725548818 = iter 38 798529939361 := by
  decide +kernel
/-- Cell 17 at j = 1175: u = 224419 + 1175*262144 = 308243619, B = 177548324626, arrivals 204/204. -/
theorem cell17_arrivals :
    iter 204 177548324626 = 1 ∧ iter 204 1597934921633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177548324626 ↔ P 1597934921633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 144, value 182. -/
theorem cell17_meet : iter 144 177548324626 = iter 144 1597934921633 := by
  decide +kernel
/-- Cell 18 at j = 1175: u = 93347 + 1175*524288 = 616131747, B = 354891886354, arrivals 148/94. -/
theorem cell18_arrivals :
    iter 148 354891886354 = 1 ∧ iter 94 3194026977185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 354891886354 ↔ P 3194026977185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 147, value 2. -/
theorem cell18_meet : iter 147 354891886354 = iter 147 3194026977185 := by
  decide +kernel
/-- Cell 28 at j = 1175: u = 409824419 + 1175*452984832 = 532667002019, B = 306816193163026, arrivals 237/256. -/
theorem cell28_arrivals :
    iter 237 306816193163026 = 1 ∧ iter 256 2761345738467233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306816193163026 ↔ P 2761345738467233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 306816193163026 ≠ iter k 2761345738467233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 1175: [1, 3, 4, 5, 6, 7, 8, 10, 11, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2707858 ≠ iter k 24370721 ∧
    iter k 10835218 ≠ iter k 97516961 ∧
    iter k 21668626 ≠ iter k 195017633 ∧
    iter k 43317010 ≠ iter k 389853089 ∧
    iter k 86687506 ≠ iter k 780187553 ∧
    iter k 173281042 ≠ iter k 1559529377 ∧
    iter k 346763026 ≠ iter k 3120867233 ∧
    iter k 1386180370 ≠ iter k 12475623329 ∧
    iter k 2772856594 ≠ iter k 24955709345 ∧
    iter k 11090554642 ≠ iter k 99814991777 ∧
    iter k 306816193163026 ≠ iter k 2761345738467233 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1175
