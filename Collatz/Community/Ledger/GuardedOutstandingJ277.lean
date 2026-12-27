set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 277.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 277, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 277 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 277.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ277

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










/-- Cell 0 at j = 277: u = 0 + 277*2 = 554, B = 319186, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 319186 = 1 ∧ iter 82 2872673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 319186 ↔ P 2872673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 43193. -/
theorem cell0_meet : iter 33 319186 = iter 33 2872673 := by
  decide +kernel
/-- Cell 1 at j = 277: u = 1 + 277*4 = 1109, B = 638866, arrivals 75/75. -/
theorem cell1_arrivals :
    iter 75 638866 = 1 ∧ iter 75 5749793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 638866 ↔ P 5749793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 25, value 30356. -/
theorem cell1_meet : iter 25 638866 = iter 25 5749793 := by
  decide +kernel
/-- Cell 2 at j = 277: u = 7 + 277*8 = 2223, B = 1280530, arrivals 76/133. -/
theorem cell2_arrivals :
    iter 76 1280530 = 1 ∧ iter 133 11524769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1280530 ↔ P 11524769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1280530 ≠ iter k 11524769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 277: u = 11 + 277*16 = 4443, B = 2559250, arrivals 77/69. -/
theorem cell3_arrivals :
    iter 77 2559250 = 1 ∧ iter 69 23033249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2559250 ↔ P 23033249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 76, value 2. -/
theorem cell3_meet : iter 76 2559250 = iter 76 23033249 := by
  decide +kernel
/-- Cell 4 at j = 277: u = 19 + 277*32 = 8883, B = 5116690, arrivals 143/143. -/
theorem cell4_arrivals :
    iter 143 5116690 = 1 ∧ iter 143 46050209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5116690 ↔ P 46050209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 31, value 102566. -/
theorem cell4_meet : iter 31 5116690 = iter 31 46050209 := by
  decide +kernel
/-- Cell 5 at j = 277: u = 3 + 277*64 = 17731, B = 10213138, arrivals 155/87. -/
theorem cell5_arrivals :
    iter 155 10213138 = 1 ∧ iter 87 91918241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10213138 ↔ P 91918241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 10213138 = iter 154 91918241 := by
  decide +kernel
/-- Cell 6 at j = 277: u = 99 + 277*128 = 35555, B = 20479762, arrivals 229/88. -/
theorem cell6_arrivals :
    iter 229 20479762 = 1 ∧ iter 88 184317857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20479762 ↔ P 184317857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 20479762 ≠ iter k 184317857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 277: u = 35 + 277*256 = 70947, B = 40865554, arrivals 141/62. -/
theorem cell7_arrivals :
    iter 141 40865554 = 1 ∧ iter 62 367789985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40865554 ↔ P 367789985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 40865554 ≠ iter k 367789985 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 277: u = 419 + 277*512 = 142243, B = 81932050, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 81932050 = 1 ∧ iter 101 737388449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81932050 ↔ P 737388449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 3460412. -/
theorem cell8_meet : iter 22 81932050 = iter 22 737388449 := by
  decide +kernel
/-- Cell 9 at j = 277: u = 675 + 277*1024 = 284323, B = 163770130, arrivals 94/148. -/
theorem cell9_arrivals :
    iter 94 163770130 = 1 ∧ iter 148 1473931169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163770130 ↔ P 1473931169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 163770130 = iter 147 1473931169 := by
  decide +kernel
/-- Cell 10 at j = 277: u = 163 + 277*2048 = 567459, B = 326856466, arrivals 130/141. -/
theorem cell10_arrivals :
    iter 130 326856466 = 1 ∧ iter 141 2941708193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326856466 ↔ P 2941708193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 326856466 ≠ iter k 2941708193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 277: u = 1187 + 277*4096 = 1135779, B = 654208786, arrivals 96/93. -/
theorem cell11_arrivals :
    iter 96 654208786 = 1 ∧ iter 93 5887879073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654208786 ↔ P 5887879073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 654208786 ≠ iter k 5887879073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 277: u = 7331 + 277*8192 = 2276515, B = 1311272722, arrivals 86/146. -/
theorem cell12_arrivals :
    iter 86 1311272722 = 1 ∧ iter 146 11801454497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1311272722 ↔ P 11801454497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 2. -/
theorem cell12_meet : iter 145 1311272722 = iter 145 11801454497 := by
  decide +kernel
/-- Cell 13 at j = 277: u = 3235 + 277*16384 = 4541603, B = 2615963410, arrivals 125/217. -/
theorem cell13_arrivals :
    iter 125 2615963410 = 1 ∧ iter 217 23543670689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2615963410 ↔ P 23543670689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 2615963410 = iter 216 23543670689 := by
  decide +kernel
/-- Cell 14 at j = 277: u = 11427 + 277*32768 = 9088163, B = 5234781970, arrivals 210/210. -/
theorem cell14_arrivals :
    iter 210 5234781970 = 1 ∧ iter 210 47113037729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5234781970 ↔ P 47113037729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 47, value 10505072. -/
theorem cell14_meet : iter 47 5234781970 = iter 47 47113037729 := by
  decide +kernel
/-- Cell 16 at j = 277: u = 27811 + 277*131072 = 36334755, B = 20928818962, arrivals 174/150. -/
theorem cell16_arrivals :
    iter 174 20928818962 = 1 ∧ iter 150 188359370657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20928818962 ↔ P 188359370657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 20928818962 = iter 173 188359370657 := by
  decide +kernel
/-- Cell 17 at j = 277: u = 224419 + 277*262144 = 72838307, B = 41954864914, arrivals 99/175. -/
theorem cell17_arrivals :
    iter 99 41954864914 = 1 ∧ iter 175 377593784225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41954864914 ↔ P 377593784225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 41954864914 = iter 174 377593784225 := by
  decide +kernel
/-- Cell 18 at j = 277: u = 93347 + 277*524288 = 145321123, B = 83704966930, arrivals 103/152. -/
theorem cell18_arrivals :
    iter 103 83704966930 = 1 ∧ iter 152 753344702369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83704966930 ↔ P 753344702369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 83704966930 ≠ iter k 753344702369 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 277: u = 409824419 + 277*452984832 = 125886622883, B = 72510694780690, arrivals 143/143. -/
theorem cell28_arrivals :
    iter 143 72510694780690 = 1 ∧ iter 143 652596253026209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72510694780690 ↔ P 652596253026209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 1000289. -/
theorem cell28_meet : iter 80 72510694780690 = iter 80 652596253026209 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 277: [2, 6, 7, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1280530 ≠ iter k 11524769 ∧
    iter k 20479762 ≠ iter k 184317857 ∧
    iter k 40865554 ≠ iter k 367789985 ∧
    iter k 326856466 ≠ iter k 2941708193 ∧
    iter k 654208786 ≠ iter k 5887879073 ∧
    iter k 83704966930 ≠ iter k 753344702369 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ277
