set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1448.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1448, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1448 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1448.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1448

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










/-- Cell 0 at j = 1448: u = 0 + 1448*2 = 2896, B = 1668178, arrivals 200/97. -/
theorem cell0_arrivals :
    iter 200 1668178 = 1 ∧ iter 97 15013601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1668178 ↔ P 15013601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1668178 ≠ iter k 15013601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1448: u = 1 + 1448*4 = 5793, B = 3336850, arrivals 109/93. -/
theorem cell1_arrivals :
    iter 109 3336850 = 1 ∧ iter 93 30031649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3336850 ↔ P 30031649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 108, value 2. -/
theorem cell1_meet : iter 108 3336850 = iter 108 30031649 := by
  decide +kernel
/-- Cell 2 at j = 1448: u = 7 + 1448*8 = 11591, B = 6676498, arrivals 64/94. -/
theorem cell2_arrivals :
    iter 64 6676498 = 1 ∧ iter 94 60088481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6676498 ↔ P 60088481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 6676498 = iter 93 60088481 := by
  decide +kernel
/-- Cell 3 at j = 1448: u = 11 + 1448*16 = 23179, B = 13351186, arrivals 203/203. -/
theorem cell3_arrivals :
    iter 203 13351186 = 1 ∧ iter 203 120160673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13351186 ↔ P 120160673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 27, value 1427345. -/
theorem cell3_meet : iter 27 13351186 = iter 27 120160673 := by
  decide +kernel
/-- Cell 4 at j = 1448: u = 19 + 1448*32 = 46355, B = 26700562, arrivals 96/269. -/
theorem cell4_arrivals :
    iter 96 26700562 = 1 ∧ iter 269 240305057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26700562 ↔ P 240305057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 26700562 ≠ iter k 240305057 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1448: u = 3 + 1448*64 = 92675, B = 53380882, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 53380882 = 1 ∧ iter 97 480427937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53380882 ↔ P 480427937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 5141945. -/
theorem cell5_meet : iter 43 53380882 = iter 43 480427937 := by
  decide +kernel
/-- Cell 6 at j = 1448: u = 99 + 1448*128 = 185443, B = 106815250, arrivals 195/114. -/
theorem cell6_arrivals :
    iter 195 106815250 = 1 ∧ iter 114 961337249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106815250 ↔ P 961337249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 106815250 ≠ iter k 961337249 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1448: u = 35 + 1448*256 = 370723, B = 213536530, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 213536530 = 1 ∧ iter 85 1921828769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213536530 ↔ P 1921828769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 21377765. -/
theorem cell7_meet : iter 16 213536530 = iter 16 1921828769 := by
  decide +kernel
/-- Cell 8 at j = 1448: u = 419 + 1448*512 = 741795, B = 427274002, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 427274002 = 1 ∧ iter 162 3845466017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427274002 ↔ P 3845466017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 32081735. -/
theorem cell8_meet : iter 18 427274002 = iter 18 3845466017 := by
  decide +kernel
/-- Cell 9 at j = 1448: u = 675 + 1448*1024 = 1483427, B = 854454034, arrivals 217/217. -/
theorem cell9_arrivals :
    iter 217 854454034 = 1 ∧ iter 217 7690086305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 854454034 ↔ P 7690086305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 137021564. -/
theorem cell9_meet : iter 28 854454034 = iter 28 7690086305 := by
  decide +kernel
/-- Cell 10 at j = 1448: u = 163 + 1448*2048 = 2965667, B = 1708224274, arrivals 210/107. -/
theorem cell10_arrivals :
    iter 210 1708224274 = 1 ∧ iter 107 15374018465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1708224274 ↔ P 15374018465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1708224274 ≠ iter k 15374018465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1448: u = 1187 + 1448*4096 = 5932195, B = 3416944402, arrivals 276/127. -/
theorem cell11_arrivals :
    iter 276 3416944402 = 1 ∧ iter 127 30752499617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3416944402 ↔ P 30752499617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3416944402 ≠ iter k 30752499617 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1448: u = 7331 + 1448*8192 = 11869347, B = 6836743954, arrivals 147/231. -/
theorem cell12_arrivals :
    iter 147 6836743954 = 1 ∧ iter 231 61530695585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6836743954 ↔ P 61530695585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 6836743954 = iter 230 61530695585 := by
  decide +kernel
/-- Cell 13 at j = 1448: u = 3235 + 1448*16384 = 23727267, B = 13666905874, arrivals 105/137. -/
theorem cell13_arrivals :
    iter 105 13666905874 = 1 ∧ iter 137 123002152865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13666905874 ↔ P 123002152865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 136, value 2. -/
theorem cell13_meet : iter 136 13666905874 = iter 136 123002152865 := by
  decide +kernel
/-- Cell 14 at j = 1448: u = 11427 + 1448*32768 = 47459491, B = 27336666898, arrivals 176/203. -/
theorem cell14_arrivals :
    iter 176 27336666898 = 1 ∧ iter 203 246030002081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27336666898 ↔ P 246030002081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 27336666898 ≠ iter k 246030002081 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1448: u = 27811 + 1448*131072 = 189820067, B = 109336358674, arrivals 281/235. -/
theorem cell16_arrivals :
    iter 281 109336358674 = 1 ∧ iter 235 984027228065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109336358674 ↔ P 984027228065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 280, value 2. -/
theorem cell16_meet : iter 280 109336358674 = iter 280 984027228065 := by
  decide +kernel
/-- Cell 17 at j = 1448: u = 224419 + 1448*262144 = 379808931, B = 218769944338, arrivals 152/179. -/
theorem cell17_arrivals :
    iter 152 218769944338 = 1 ∧ iter 179 1968929499041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218769944338 ↔ P 1968929499041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 218769944338 ≠ iter k 1968929499041 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1448: u = 93347 + 1448*524288 = 759262371, B = 437335125778, arrivals 199/226. -/
theorem cell18_arrivals :
    iter 199 437335125778 = 1 ∧ iter 226 3936016132001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437335125778 ↔ P 3936016132001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 437335125778 ≠ iter k 3936016132001 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1448: u = 409824419 + 1448*452984832 = 656331861155, B = 378047152025362, arrivals 242/242. -/
theorem cell28_arrivals :
    iter 242 378047152025362 = 1 ∧ iter 242 3402424368228257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378047152025362 ↔ P 3402424368228257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 881057. -/
theorem cell28_meet : iter 100 378047152025362 = iter 100 3402424368228257 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1448: [0, 4, 6, 10, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1668178 ≠ iter k 15013601 ∧
    iter k 26700562 ≠ iter k 240305057 ∧
    iter k 106815250 ≠ iter k 961337249 ∧
    iter k 1708224274 ≠ iter k 15374018465 ∧
    iter k 3416944402 ≠ iter k 30752499617 ∧
    iter k 27336666898 ≠ iter k 246030002081 ∧
    iter k 218769944338 ≠ iter k 1968929499041 ∧
    iter k 437335125778 ≠ iter k 3936016132001 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1448
