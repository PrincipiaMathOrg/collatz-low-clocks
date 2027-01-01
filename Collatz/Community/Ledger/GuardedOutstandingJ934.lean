set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 934.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 934, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 934 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 934.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ934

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










/-- Cell 0 at j = 934: u = 0 + 934*2 = 1868, B = 1076050, arrivals 79/55. -/
theorem cell0_arrivals :
    iter 79 1076050 = 1 ∧ iter 55 9684449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1076050 ↔ P 9684449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 2. -/
theorem cell0_meet : iter 78 1076050 = iter 78 9684449 := by
  decide +kernel
/-- Cell 1 at j = 934: u = 1 + 934*4 = 3737, B = 2152594, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 2152594 = 1 ∧ iter 118 19373345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2152594 ↔ P 19373345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 22, value 272747. -/
theorem cell1_meet : iter 22 2152594 = iter 22 19373345 := by
  decide +kernel
/-- Cell 2 at j = 934: u = 7 + 934*8 = 7479, B = 4307986, arrivals 138/84. -/
theorem cell2_arrivals :
    iter 138 4307986 = 1 ∧ iter 84 38771873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4307986 ↔ P 38771873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 137, value 2. -/
theorem cell2_meet : iter 137 4307986 = iter 137 38771873 := by
  decide +kernel
/-- Cell 3 at j = 934: u = 11 + 934*16 = 14955, B = 8614162, arrivals 112/112. -/
theorem cell3_arrivals :
    iter 112 8614162 = 1 ∧ iter 112 77527457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8614162 ↔ P 77527457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 938. -/
theorem cell3_meet : iter 94 8614162 = iter 94 77527457 := by
  decide +kernel
/-- Cell 4 at j = 934: u = 19 + 934*32 = 29907, B = 17226514, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 17226514 = 1 ∧ iter 94 155038625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17226514 ↔ P 155038625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 68, value 26282. -/
theorem cell4_meet : iter 68 17226514 = iter 68 155038625 := by
  decide +kernel
/-- Cell 5 at j = 934: u = 3 + 934*64 = 59779, B = 34432786, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 34432786 = 1 ∧ iter 152 309895073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34432786 ↔ P 309895073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 14724524. -/
theorem cell5_meet : iter 25 34432786 = iter 25 309895073 := by
  decide +kernel
/-- Cell 6 at j = 934: u = 99 + 934*128 = 119651, B = 68919058, arrivals 104/115. -/
theorem cell6_arrivals :
    iter 104 68919058 = 1 ∧ iter 115 620271521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68919058 ↔ P 620271521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 68919058 ≠ iter k 620271521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 934: u = 35 + 934*256 = 239139, B = 137744146, arrivals 124/86. -/
theorem cell7_arrivals :
    iter 124 137744146 = 1 ∧ iter 86 1239697313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137744146 ↔ P 1239697313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 123, value 2. -/
theorem cell7_meet : iter 123 137744146 = iter 123 1239697313 := by
  decide +kernel
/-- Cell 8 at j = 934: u = 419 + 934*512 = 478627, B = 275689234, arrivals 117/163. -/
theorem cell8_arrivals :
    iter 117 275689234 = 1 ∧ iter 163 2481203105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275689234 ↔ P 2481203105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 162, value 2. -/
theorem cell8_meet : iter 162 275689234 = iter 162 2481203105 := by
  decide +kernel
/-- Cell 9 at j = 934: u = 675 + 934*1024 = 957091, B = 551284498, arrivals 145/164. -/
theorem cell9_arrivals :
    iter 145 551284498 = 1 ∧ iter 164 4961560481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551284498 ↔ P 4961560481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 551284498 ≠ iter k 4961560481 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 934: u = 163 + 934*2048 = 1912995, B = 1101885202, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 1101885202 = 1 ∧ iter 127 9916966817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1101885202 ↔ P 9916966817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 64, value 996185. -/
theorem cell10_meet : iter 64 1101885202 = iter 64 9916966817 := by
  decide +kernel
/-- Cell 11 at j = 934: u = 1187 + 934*4096 = 3826851, B = 2204266258, arrivals 128/128. -/
theorem cell11_arrivals :
    iter 128 2204266258 = 1 ∧ iter 128 19838396321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2204266258 ↔ P 19838396321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 47, value 4423484. -/
theorem cell11_meet : iter 47 2204266258 = iter 47 19838396321 := by
  decide +kernel
/-- Cell 12 at j = 934: u = 7331 + 934*8192 = 7658659, B = 4411387666, arrivals 121/232. -/
theorem cell12_arrivals :
    iter 121 4411387666 = 1 ∧ iter 232 39702488993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4411387666 ↔ P 39702488993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4411387666 ≠ iter k 39702488993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 934: u = 3235 + 934*16384 = 15305891, B = 8816193298, arrivals 160/206. -/
theorem cell13_arrivals :
    iter 160 8816193298 = 1 ∧ iter 206 79345739681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8816193298 ↔ P 79345739681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 205, value 2. -/
theorem cell13_meet : iter 205 8816193298 = iter 205 79345739681 := by
  decide +kernel
/-- Cell 14 at j = 934: u = 11427 + 934*32768 = 30616739, B = 17635241746, arrivals 169/207. -/
theorem cell14_arrivals :
    iter 169 17635241746 = 1 ∧ iter 207 158717175713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17635241746 ↔ P 158717175713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 206, value 2. -/
theorem cell14_meet : iter 206 17635241746 = iter 206 158717175713 := by
  decide +kernel
/-- Cell 16 at j = 934: u = 27811 + 934*131072 = 122449059, B = 70530658066, arrivals 217/217. -/
theorem cell16_arrivals :
    iter 217 70530658066 = 1 ∧ iter 217 634775922593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70530658066 ↔ P 634775922593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 132543803. -/
theorem cell16_meet : iter 36 70530658066 = iter 36 634775922593 := by
  decide +kernel
/-- Cell 17 at j = 934: u = 224419 + 934*262144 = 245066915, B = 141158543122, arrivals 96/126. -/
theorem cell17_arrivals :
    iter 96 141158543122 = 1 ∧ iter 126 1270426888097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141158543122 ↔ P 1270426888097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 125, value 2. -/
theorem cell17_meet : iter 125 141158543122 = iter 125 1270426888097 := by
  decide +kernel
/-- Cell 18 at j = 934: u = 93347 + 934*524288 = 489778339, B = 282112323346, arrivals 135/238. -/
theorem cell18_arrivals :
    iter 135 282112323346 = 1 ∧ iter 238 2539010910113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282112323346 ↔ P 2539010910113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 282112323346 ≠ iter k 2539010910113 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 934: u = 409824419 + 934*452984832 = 423497657507, B = 243934650724114, arrivals 281/281. -/
theorem cell28_arrivals :
    iter 281 243934650724114 = 1 ∧ iter 281 2195411856517025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243934650724114 ↔ P 2195411856517025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 4083971231. -/
theorem cell28_meet : iter 65 243934650724114 = iter 65 2195411856517025 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 934: [6, 9, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 68919058 ≠ iter k 620271521 ∧
    iter k 551284498 ≠ iter k 4961560481 ∧
    iter k 4411387666 ≠ iter k 39702488993 ∧
    iter k 282112323346 ≠ iter k 2539010910113 :=
  ⟨cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ934
