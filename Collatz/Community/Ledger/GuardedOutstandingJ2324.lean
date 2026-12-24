set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2324.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2324, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2324 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2324.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2324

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










/-- Cell 0 at j = 2324: u = 0 + 2324*2 = 4648, B = 2677330, arrivals 112/188. -/
theorem cell0_arrivals :
    iter 112 2677330 = 1 ∧ iter 188 24095969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2677330 ↔ P 24095969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 187, value 2. -/
theorem cell0_meet : iter 187 2677330 = iter 187 24095969 := by
  decide +kernel
/-- Cell 1 at j = 2324: u = 1 + 2324*4 = 9297, B = 5355154, arrivals 124/170. -/
theorem cell1_arrivals :
    iter 124 5355154 = 1 ∧ iter 170 48196385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5355154 ↔ P 48196385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 169, value 2. -/
theorem cell1_meet : iter 169 5355154 = iter 169 48196385 := by
  decide +kernel
/-- Cell 2 at j = 2324: u = 7 + 2324*8 = 18599, B = 10713106, arrivals 106/114. -/
theorem cell2_arrivals :
    iter 106 10713106 = 1 ∧ iter 114 96417953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10713106 ↔ P 96417953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 10713106 = iter 113 96417953 := by
  decide +kernel
/-- Cell 3 at j = 2324: u = 11 + 2324*16 = 37195, B = 21424402, arrivals 83/172. -/
theorem cell3_arrivals :
    iter 83 21424402 = 1 ∧ iter 172 192819617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21424402 ↔ P 192819617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21424402 ≠ iter k 192819617 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2324: u = 19 + 2324*32 = 74387, B = 42846994, arrivals 116/116. -/
theorem cell4_arrivals :
    iter 116 42846994 = 1 ∧ iter 116 385622945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42846994 ↔ P 385622945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 143147. -/
theorem cell4_meet : iter 32 42846994 = iter 32 385622945 := by
  decide +kernel
/-- Cell 5 at j = 2324: u = 3 + 2324*64 = 148739, B = 85673746, arrivals 155/109. -/
theorem cell5_arrivals :
    iter 155 85673746 = 1 ∧ iter 109 771063713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85673746 ↔ P 771063713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 154, value 2. -/
theorem cell5_meet : iter 154 85673746 = iter 154 771063713 := by
  decide +kernel
/-- Cell 6 at j = 2324: u = 99 + 2324*128 = 297571, B = 171400978, arrivals 175/86. -/
theorem cell6_arrivals :
    iter 175 171400978 = 1 ∧ iter 86 1542608801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171400978 ↔ P 1542608801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 171400978 ≠ iter k 1542608801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2324: u = 35 + 2324*256 = 594979, B = 342707986, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 342707986 = 1 ∧ iter 119 3084371873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342707986 ↔ P 3084371873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34309496. -/
theorem cell7_meet : iter 16 342707986 = iter 16 3084371873 := by
  decide +kernel
/-- Cell 8 at j = 2324: u = 419 + 2324*512 = 1190307, B = 685616914, arrivals 177/101. -/
theorem cell8_arrivals :
    iter 177 685616914 = 1 ∧ iter 101 6170552225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 685616914 ↔ P 6170552225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 176, value 2. -/
theorem cell8_meet : iter 176 685616914 = iter 176 6170552225 := by
  decide +kernel
/-- Cell 9 at j = 2324: u = 675 + 2324*1024 = 2380451, B = 1371139858, arrivals 178/178. -/
theorem cell9_arrivals :
    iter 178 1371139858 = 1 ∧ iter 178 12340258721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1371139858 ↔ P 12340258721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 85988. -/
theorem cell9_meet : iter 52 1371139858 = iter 52 12340258721 := by
  decide +kernel
/-- Cell 10 at j = 2324: u = 163 + 2324*2048 = 4759715, B = 2741595922, arrivals 114/122. -/
theorem cell10_arrivals :
    iter 114 2741595922 = 1 ∧ iter 122 24674363297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2741595922 ↔ P 24674363297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 2. -/
theorem cell10_meet : iter 121 2741595922 = iter 121 24674363297 := by
  decide +kernel
/-- Cell 11 at j = 2324: u = 1187 + 2324*4096 = 9520291, B = 5483687698, arrivals 115/123. -/
theorem cell11_arrivals :
    iter 115 5483687698 = 1 ∧ iter 123 49353189281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5483687698 ↔ P 49353189281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 2. -/
theorem cell11_meet : iter 122 5483687698 = iter 122 49353189281 := by
  decide +kernel
/-- Cell 12 at j = 2324: u = 7331 + 2324*8192 = 19045539, B = 10970230546, arrivals 124/200. -/
theorem cell12_arrivals :
    iter 124 10970230546 = 1 ∧ iter 200 98732074913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10970230546 ↔ P 98732074913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 199, value 2. -/
theorem cell12_meet : iter 199 10970230546 = iter 199 98732074913 := by
  decide +kernel
/-- Cell 13 at j = 2324: u = 3235 + 2324*16384 = 38079651, B = 21933879058, arrivals 201/163. -/
theorem cell13_arrivals :
    iter 201 21933879058 = 1 ∧ iter 163 197404911521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21933879058 ↔ P 197404911521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21933879058 = iter 200 197404911521 := by
  decide +kernel
/-- Cell 14 at j = 2324: u = 11427 + 2324*32768 = 76164259, B = 43870613266, arrivals 164/267. -/
theorem cell14_arrivals :
    iter 164 43870613266 = 1 ∧ iter 267 394835519393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43870613266 ↔ P 394835519393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43870613266 ≠ iter k 394835519393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2324: u = 27811 + 2324*131072 = 304639139, B = 175472144146, arrivals 204/269. -/
theorem cell16_arrivals :
    iter 204 175472144146 = 1 ∧ iter 269 1579249297313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175472144146 ↔ P 1579249297313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 175472144146 ≠ iter k 1579249297313 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2324: u = 224419 + 2324*262144 = 609447075, B = 351041515282, arrivals 186/167. -/
theorem cell17_arrivals :
    iter 186 351041515282 = 1 ∧ iter 167 3159373637537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 351041515282 ↔ P 3159373637537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 351041515282 ≠ iter k 3159373637537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2324: u = 93347 + 2324*524288 = 1218538659, B = 701878267666, arrivals 149/187. -/
theorem cell18_arrivals :
    iter 149 701878267666 = 1 ∧ iter 187 6316904408993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701878267666 ↔ P 6316904408993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 186, value 2. -/
theorem cell18_meet : iter 186 701878267666 = iter 186 6316904408993 := by
  decide +kernel
/-- Cell 28 at j = 2324: u = 409824419 + 2324*452984832 = 1053146573987, B = 606612426616594, arrivals 154/203. -/
theorem cell28_arrivals :
    iter 154 606612426616594 = 1 ∧ iter 203 5459511839549345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 606612426616594 ↔ P 5459511839549345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 606612426616594 ≠ iter k 5459511839549345 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2324: [3, 6, 14, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21424402 ≠ iter k 192819617 ∧
    iter k 171400978 ≠ iter k 1542608801 ∧
    iter k 43870613266 ≠ iter k 394835519393 ∧
    iter k 175472144146 ≠ iter k 1579249297313 ∧
    iter k 351041515282 ≠ iter k 3159373637537 ∧
    iter k 606612426616594 ≠ iter k 5459511839549345 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2324
