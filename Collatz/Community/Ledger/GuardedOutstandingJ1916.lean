set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1916.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1916, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1916 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1916.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1916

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










/-- Cell 0 at j = 1916: u = 0 + 1916*2 = 3832, B = 2207314, arrivals 99/126. -/
theorem cell0_arrivals :
    iter 99 2207314 = 1 ∧ iter 126 19865825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2207314 ↔ P 19865825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2207314 ≠ iter k 19865825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1916: u = 1 + 1916*4 = 7665, B = 4415122, arrivals 100/65. -/
theorem cell1_arrivals :
    iter 100 4415122 = 1 ∧ iter 65 39736097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4415122 ↔ P 39736097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4415122 ≠ iter k 39736097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1916: u = 7 + 1916*8 = 15335, B = 8833042, arrivals 101/66. -/
theorem cell2_arrivals :
    iter 101 8833042 = 1 ∧ iter 66 79497377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8833042 ↔ P 79497377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8833042 ≠ iter k 79497377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1916: u = 11 + 1916*16 = 30667, B = 17664274, arrivals 129/159. -/
theorem cell3_arrivals :
    iter 129 17664274 = 1 ∧ iter 159 158978465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17664274 ↔ P 158978465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 158, value 2. -/
theorem cell3_meet : iter 158 17664274 = iter 158 158978465 := by
  decide +kernel
/-- Cell 4 at j = 1916: u = 19 + 1916*32 = 61331, B = 35326738, arrivals 160/160. -/
theorem cell4_arrivals :
    iter 160 35326738 = 1 ∧ iter 160 317940641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35326738 ↔ P 317940641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 154, value 20. -/
theorem cell4_meet : iter 154 35326738 = iter 154 317940641 := by
  decide +kernel
/-- Cell 5 at j = 1916: u = 3 + 1916*64 = 122627, B = 70633234, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 70633234 = 1 ∧ iter 104 635699105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70633234 ↔ P 635699105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 62, value 9461. -/
theorem cell5_meet : iter 62 70633234 = iter 62 635699105 := by
  decide +kernel
/-- Cell 6 at j = 1916: u = 99 + 1916*128 = 245347, B = 141319954, arrivals 124/189. -/
theorem cell6_arrivals :
    iter 124 141319954 = 1 ∧ iter 189 1271879585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141319954 ↔ P 1271879585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 141319954 ≠ iter k 1271879585 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1916: u = 35 + 1916*256 = 490531, B = 282545938, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 282545938 = 1 ∧ iter 133 2542913441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282545938 ↔ P 2542913441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28286498. -/
theorem cell7_meet : iter 16 282545938 = iter 16 2542913441 := by
  decide +kernel
/-- Cell 8 at j = 1916: u = 419 + 1916*512 = 981411, B = 565292818, arrivals 126/72. -/
theorem cell8_arrivals :
    iter 126 565292818 = 1 ∧ iter 72 5087635361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565292818 ↔ P 5087635361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 565292818 = iter 125 5087635361 := by
  decide +kernel
/-- Cell 9 at j = 1916: u = 675 + 1916*1024 = 1962659, B = 1130491666, arrivals 73/165. -/
theorem cell9_arrivals :
    iter 73 1130491666 = 1 ∧ iter 165 10174424993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130491666 ↔ P 10174424993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 164, value 2. -/
theorem cell9_meet : iter 164 1130491666 = iter 164 10174424993 := by
  decide +kernel
/-- Cell 10 at j = 1916: u = 163 + 1916*2048 = 3924131, B = 2260299538, arrivals 147/139. -/
theorem cell10_arrivals :
    iter 147 2260299538 = 1 ∧ iter 139 20342695841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2260299538 ↔ P 20342695841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 146, value 2. -/
theorem cell10_meet : iter 146 2260299538 = iter 146 20342695841 := by
  decide +kernel
/-- Cell 11 at j = 1916: u = 1187 + 1916*4096 = 7849123, B = 4521094930, arrivals 75/75. -/
theorem cell11_arrivals :
    iter 75 4521094930 = 1 ∧ iter 75 40689854369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4521094930 ↔ P 40689854369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 53704424. -/
theorem cell11_meet : iter 27 4521094930 = iter 27 40689854369 := by
  decide +kernel
/-- Cell 12 at j = 1916: u = 7331 + 1916*8192 = 15703203, B = 9045045010, arrivals 111/157. -/
theorem cell12_arrivals :
    iter 111 9045045010 = 1 ∧ iter 157 81405405089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9045045010 ↔ P 81405405089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 156, value 2. -/
theorem cell12_meet : iter 156 9045045010 = iter 156 81405405089 := by
  decide +kernel
/-- Cell 13 at j = 1916: u = 3235 + 1916*16384 = 31394979, B = 18083507986, arrivals 142/188. -/
theorem cell13_arrivals :
    iter 142 18083507986 = 1 ∧ iter 188 162751571873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18083507986 ↔ P 162751571873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 18083507986 = iter 187 162751571873 := by
  decide +kernel
/-- Cell 14 at j = 1916: u = 11427 + 1916*32768 = 62794915, B = 36169871122, arrivals 178/78. -/
theorem cell14_arrivals :
    iter 178 36169871122 = 1 ∧ iter 78 325528840097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36169871122 ↔ P 325528840097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 177, value 2. -/
theorem cell14_meet : iter 177 36169871122 = iter 177 325528840097 := by
  decide +kernel
/-- Cell 16 at j = 1916: u = 27811 + 1916*131072 = 251161763, B = 144669175570, arrivals 199/218. -/
theorem cell16_arrivals :
    iter 199 144669175570 = 1 ∧ iter 218 1302022580129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144669175570 ↔ P 1302022580129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 144669175570 ≠ iter k 1302022580129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1916: u = 224419 + 1916*262144 = 502492323, B = 289435578130, arrivals 200/265. -/
theorem cell17_arrivals :
    iter 200 289435578130 = 1 ∧ iter 265 2604920203169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289435578130 ↔ P 2604920203169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 289435578130 ≠ iter k 2604920203169 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1916: u = 93347 + 1916*524288 = 1004629155, B = 578666393362, arrivals 201/258. -/
theorem cell18_arrivals :
    iter 201 578666393362 = 1 ∧ iter 258 5207997540257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578666393362 ↔ P 5207997540257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 578666393362 ≠ iter k 5207997540257 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1916: u = 409824419 + 1916*452984832 = 868328762531, B = 500157367217938, arrivals 168/168. -/
theorem cell28_arrivals :
    iter 168 500157367217938 = 1 ∧ iter 168 4501416304961441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500157367217938 ↔ P 4501416304961441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 87, value 39295901. -/
theorem cell28_meet : iter 87 500157367217938 = iter 87 4501416304961441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1916: [0, 1, 2, 6, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2207314 ≠ iter k 19865825 ∧
    iter k 4415122 ≠ iter k 39736097 ∧
    iter k 8833042 ≠ iter k 79497377 ∧
    iter k 141319954 ≠ iter k 1271879585 ∧
    iter k 144669175570 ≠ iter k 1302022580129 ∧
    iter k 289435578130 ≠ iter k 2604920203169 ∧
    iter k 578666393362 ≠ iter k 5207997540257 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1916
