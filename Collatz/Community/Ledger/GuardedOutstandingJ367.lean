set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 367.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 367, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 367 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 367.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ367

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










/-- Cell 0 at j = 367: u = 0 + 367*2 = 734, B = 422866, arrivals 71/71. -/
theorem cell0_arrivals :
    iter 71 422866 = 1 ∧ iter 71 3805793 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422866 ↔ P 3805793 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 64, value 128. -/
theorem cell0_meet : iter 64 422866 = iter 64 3805793 := by
  decide +kernel
/-- Cell 1 at j = 367: u = 1 + 367*4 = 1469, B = 846226, arrivals 115/96. -/
theorem cell1_arrivals :
    iter 115 846226 = 1 ∧ iter 96 7616033 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846226 ↔ P 7616033 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 846226 ≠ iter k 7616033 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 367: u = 7 + 367*8 = 2943, B = 1695250, arrivals 162/162. -/
theorem cell2_arrivals :
    iter 162 1695250 = 1 ∧ iter 162 15257249 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1695250 ↔ P 15257249 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 43, value 489890. -/
theorem cell2_meet : iter 43 1695250 = iter 43 15257249 := by
  decide +kernel
/-- Cell 3 at j = 367: u = 11 + 367*16 = 5883, B = 3388690, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 3388690 = 1 ∧ iter 106 30498209 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3388690 ↔ P 30498209 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 51, value 3827. -/
theorem cell3_meet : iter 51 3388690 = iter 51 30498209 := by
  decide +kernel
/-- Cell 4 at j = 367: u = 19 + 367*32 = 11763, B = 6775570, arrivals 80/126. -/
theorem cell4_arrivals :
    iter 80 6775570 = 1 ∧ iter 126 60980129 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6775570 ↔ P 60980129 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 6775570 = iter 125 60980129 := by
  decide +kernel
/-- Cell 5 at j = 367: u = 3 + 367*64 = 23491, B = 13530898, arrivals 92/173. -/
theorem cell5_arrivals :
    iter 92 13530898 = 1 ∧ iter 173 121778081 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13530898 ↔ P 121778081 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 13530898 ≠ iter k 121778081 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 367: u = 99 + 367*128 = 47075, B = 27115282, arrivals 77/77. -/
theorem cell6_arrivals :
    iter 77 27115282 = 1 ∧ iter 77 244037537 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27115282 ↔ P 244037537 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 917210. -/
theorem cell6_meet : iter 35 27115282 = iter 35 244037537 := by
  decide +kernel
/-- Cell 7 at j = 367: u = 35 + 367*256 = 93987, B = 54136594, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 54136594 = 1 ∧ iter 140 487229345 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54136594 ↔ P 487229345 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 12194489. -/
theorem cell7_meet : iter 18 54136594 = iter 18 487229345 := by
  decide +kernel
/-- Cell 8 at j = 367: u = 419 + 367*512 = 188323, B = 108474130, arrivals 168/111. -/
theorem cell8_arrivals :
    iter 168 108474130 = 1 ∧ iter 111 976267169 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108474130 ↔ P 976267169 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 108474130 ≠ iter k 976267169 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 367: u = 675 + 367*1024 = 376483, B = 216854290, arrivals 131/150. -/
theorem cell9_arrivals :
    iter 131 216854290 = 1 ∧ iter 150 1951688609 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216854290 ↔ P 1951688609 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 216854290 ≠ iter k 1951688609 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 367: u = 163 + 367*2048 = 751779, B = 433024786, arrivals 97/113. -/
theorem cell10_arrivals :
    iter 97 433024786 = 1 ∧ iter 113 3897223073 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433024786 ↔ P 3897223073 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 112, value 2. -/
theorem cell10_meet : iter 112 433024786 = iter 112 3897223073 := by
  decide +kernel
/-- Cell 11 at j = 367: u = 1187 + 367*4096 = 1504419, B = 866545426, arrivals 114/163. -/
theorem cell11_arrivals :
    iter 114 866545426 = 1 ∧ iter 163 7798908833 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866545426 ↔ P 7798908833 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 866545426 ≠ iter k 7798908833 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 367: u = 7331 + 367*8192 = 3013795, B = 1735946002, arrivals 99/172. -/
theorem cell12_arrivals :
    iter 99 1735946002 = 1 ∧ iter 172 15623514017 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1735946002 ↔ P 15623514017 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1735946002 ≠ iter k 15623514017 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 367: u = 3235 + 367*16384 = 6016163, B = 3465309970, arrivals 84/84. -/
theorem cell13_arrivals :
    iter 84 3465309970 = 1 ∧ iter 84 31187789729 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3465309970 ↔ P 31187789729 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 50, value 289757. -/
theorem cell13_meet : iter 50 3465309970 = iter 50 31187789729 := by
  decide +kernel
/-- Cell 14 at j = 367: u = 11427 + 367*32768 = 12037283, B = 6933475090, arrivals 109/258. -/
theorem cell14_arrivals :
    iter 109 6933475090 = 1 ∧ iter 258 62401275809 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6933475090 ↔ P 62401275809 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6933475090 ≠ iter k 62401275809 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 367: u = 27811 + 367*131072 = 48131235, B = 27723591442, arrivals 176/222. -/
theorem cell16_arrivals :
    iter 176 27723591442 = 1 ∧ iter 222 249512322977 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27723591442 ↔ P 249512322977 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 27723591442 = iter 221 249512322977 := by
  decide +kernel
/-- Cell 17 at j = 367: u = 224419 + 367*262144 = 96431267, B = 55544409874, arrivals 120/215. -/
theorem cell17_arrivals :
    iter 120 55544409874 = 1 ∧ iter 215 499899688865 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55544409874 ↔ P 499899688865 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 55544409874 ≠ iter k 499899688865 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 367: u = 93347 + 367*524288 = 192507043, B = 110884056850, arrivals 89/189. -/
theorem cell18_arrivals :
    iter 89 110884056850 = 1 ∧ iter 189 997956511649 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110884056850 ↔ P 997956511649 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 110884056850 = iter 188 997956511649 := by
  decide +kernel
/-- Cell 28 at j = 367: u = 409824419 + 367*452984832 = 166655257763, B = 95993428471570, arrivals 167/286. -/
theorem cell28_arrivals :
    iter 167 95993428471570 = 1 ∧ iter 286 863940856244129 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95993428471570 ↔ P 863940856244129 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 95993428471570 ≠ iter k 863940856244129 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 367: [1, 5, 8, 9, 11, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 846226 ≠ iter k 7616033 ∧
    iter k 13530898 ≠ iter k 121778081 ∧
    iter k 108474130 ≠ iter k 976267169 ∧
    iter k 216854290 ≠ iter k 1951688609 ∧
    iter k 866545426 ≠ iter k 7798908833 ∧
    iter k 1735946002 ≠ iter k 15623514017 ∧
    iter k 6933475090 ≠ iter k 62401275809 ∧
    iter k 55544409874 ≠ iter k 499899688865 ∧
    iter k 95993428471570 ≠ iter k 863940856244129 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ367
