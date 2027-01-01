set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1327.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1327, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1327 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1327.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1327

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










/-- Cell 0 at j = 1327: u = 0 + 1327*2 = 2654, B = 1528786, arrivals 73/73. -/
theorem cell0_arrivals :
    iter 73 1528786 = 1 ∧ iter 73 13759073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1528786 ↔ P 13759073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 20, value 258275. -/
theorem cell0_meet : iter 20 1528786 = iter 20 13759073 := by
  decide +kernel
/-- Cell 1 at j = 1327: u = 1 + 1327*4 = 5309, B = 3058066, arrivals 101/155. -/
theorem cell1_arrivals :
    iter 101 3058066 = 1 ∧ iter 155 27522593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3058066 ↔ P 27522593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 154, value 2. -/
theorem cell1_meet : iter 154 3058066 = iter 154 27522593 := by
  decide +kernel
/-- Cell 2 at j = 1327: u = 7 + 1327*8 = 10623, B = 6118930, arrivals 75/129. -/
theorem cell2_arrivals :
    iter 75 6118930 = 1 ∧ iter 129 55070369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6118930 ↔ P 55070369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 6118930 = iter 128 55070369 := by
  decide +kernel
/-- Cell 3 at j = 1327: u = 11 + 1327*16 = 21243, B = 12236050, arrivals 149/76. -/
theorem cell3_arrivals :
    iter 149 12236050 = 1 ∧ iter 76 110124449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12236050 ↔ P 110124449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12236050 ≠ iter k 110124449 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1327: u = 19 + 1327*32 = 42483, B = 24470290, arrivals 150/158. -/
theorem cell4_arrivals :
    iter 150 24470290 = 1 ∧ iter 158 220232609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24470290 ↔ P 220232609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 157, value 2. -/
theorem cell4_meet : iter 157 24470290 = iter 157 220232609 := by
  decide +kernel
/-- Cell 5 at j = 1327: u = 3 + 1327*64 = 84931, B = 48920338, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 48920338 = 1 ∧ iter 151 440283041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48920338 ↔ P 440283041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 47, value 294518. -/
theorem cell5_meet : iter 47 48920338 = iter 47 440283041 := by
  decide +kernel
/-- Cell 6 at j = 1327: u = 99 + 1327*128 = 169955, B = 97894162, arrivals 87/133. -/
theorem cell6_arrivals :
    iter 87 97894162 = 1 ∧ iter 133 881047457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97894162 ↔ P 881047457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 132, value 2. -/
theorem cell6_meet : iter 132 97894162 = iter 132 881047457 := by
  decide +kernel
/-- Cell 7 at j = 1327: u = 35 + 1327*256 = 339747, B = 195694354, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 195694354 = 1 ∧ iter 134 1761249185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195694354 ↔ P 1761249185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 44080949. -/
theorem cell7_meet : iter 18 195694354 = iter 18 1761249185 := by
  decide +kernel
/-- Cell 8 at j = 1327: u = 419 + 1327*512 = 679843, B = 391589650, arrivals 97/200. -/
theorem cell8_arrivals :
    iter 97 391589650 = 1 ∧ iter 200 3524306849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391589650 ↔ P 3524306849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 391589650 ≠ iter k 3524306849 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1327: u = 675 + 1327*1024 = 1359523, B = 783085330, arrivals 101/220. -/
theorem cell9_arrivals :
    iter 101 783085330 = 1 ∧ iter 220 7047767969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783085330 ↔ P 7047767969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 783085330 ≠ iter k 7047767969 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1327: u = 163 + 1327*2048 = 2717859, B = 1565486866, arrivals 99/156. -/
theorem cell10_arrivals :
    iter 99 1565486866 = 1 ∧ iter 156 14089381793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1565486866 ↔ P 14089381793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1565486866 ≠ iter k 14089381793 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1327: u = 1187 + 1327*4096 = 5436579, B = 3131469586, arrivals 157/165. -/
theorem cell11_arrivals :
    iter 157 3131469586 = 1 ∧ iter 165 28183226273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3131469586 ↔ P 28183226273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 164, value 2. -/
theorem cell11_meet : iter 164 3131469586 = iter 164 28183226273 := by
  decide +kernel
/-- Cell 12 at j = 1327: u = 7331 + 1327*8192 = 10878115, B = 6265794322, arrivals 93/139. -/
theorem cell12_arrivals :
    iter 93 6265794322 = 1 ∧ iter 139 56392148897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6265794322 ↔ P 56392148897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 138, value 2. -/
theorem cell12_meet : iter 138 6265794322 = iter 138 56392148897 := by
  decide +kernel
/-- Cell 13 at j = 1327: u = 3235 + 1327*16384 = 21744803, B = 12525006610, arrivals 235/235. -/
theorem cell13_arrivals :
    iter 235 12525006610 = 1 ∧ iter 235 112725059489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12525006610 ↔ P 112725059489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 156, value 44327. -/
theorem cell13_meet : iter 156 12525006610 = iter 156 112725059489 := by
  decide +kernel
/-- Cell 14 at j = 1327: u = 11427 + 1327*32768 = 43494563, B = 25052868370, arrivals 179/236. -/
theorem cell14_arrivals :
    iter 179 25052868370 = 1 ∧ iter 236 225475815329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25052868370 ↔ P 225475815329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25052868370 ≠ iter k 225475815329 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1327: u = 27811 + 1327*131072 = 173960355, B = 100201164562, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 100201164562 = 1 ∧ iter 162 901810481057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100201164562 ↔ P 901810481057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 96, value 3737. -/
theorem cell16_meet : iter 96 100201164562 = iter 96 901810481057 := by
  decide +kernel
/-- Cell 17 at j = 1327: u = 224419 + 1327*262144 = 348089507, B = 200499556114, arrivals 106/163. -/
theorem cell17_arrivals :
    iter 106 200499556114 = 1 ∧ iter 163 1804496005025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200499556114 ↔ P 1804496005025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 200499556114 ≠ iter k 1804496005025 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1327: u = 93347 + 1327*524288 = 695823523, B = 400794349330, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 400794349330 = 1 ∧ iter 172 3607149143969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 400794349330 ↔ P 3607149143969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 57, value 7069106. -/
theorem cell18_meet : iter 57 400794349330 = iter 57 3607149143969 := by
  decide +kernel
/-- Cell 28 at j = 1327: u = 409824419 + 1327*452984832 = 601520696483, B = 346475921174290, arrivals 207/253. -/
theorem cell28_arrivals :
    iter 207 346475921174290 = 1 ∧ iter 253 3118283290568609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346475921174290 ↔ P 3118283290568609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 252, value 2. -/
theorem cell28_meet : iter 252 346475921174290 = iter 252 3118283290568609 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1327: [3, 8, 9, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12236050 ≠ iter k 110124449 ∧
    iter k 391589650 ≠ iter k 3524306849 ∧
    iter k 783085330 ≠ iter k 7047767969 ∧
    iter k 1565486866 ≠ iter k 14089381793 ∧
    iter k 25052868370 ≠ iter k 225475815329 ∧
    iter k 200499556114 ≠ iter k 1804496005025 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1327
