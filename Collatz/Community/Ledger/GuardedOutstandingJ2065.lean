set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2065.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2065, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2065 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2065.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2065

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










/-- Cell 0 at j = 2065: u = 0 + 2065*2 = 4130, B = 2378962, arrivals 69/115. -/
theorem cell0_arrivals :
    iter 69 2378962 = 1 ∧ iter 115 21410657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2378962 ↔ P 21410657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 114, value 2. -/
theorem cell0_meet : iter 114 2378962 = iter 114 21410657 := by
  decide +kernel
/-- Cell 1 at j = 2065: u = 1 + 2065*4 = 8261, B = 4758418, arrivals 70/70. -/
theorem cell1_arrivals :
    iter 70 4758418 = 1 ∧ iter 70 42825761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4758418 ↔ P 42825761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 17885. -/
theorem cell1_meet : iter 35 4758418 = iter 35 42825761 := by
  decide +kernel
/-- Cell 2 at j = 2065: u = 7 + 2065*8 = 16527, B = 9519634, arrivals 193/117. -/
theorem cell2_arrivals :
    iter 193 9519634 = 1 ∧ iter 117 85676705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9519634 ↔ P 85676705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 192, value 2. -/
theorem cell2_meet : iter 192 9519634 = iter 192 85676705 := by
  decide +kernel
/-- Cell 3 at j = 2065: u = 11 + 2065*16 = 33051, B = 19037458, arrivals 118/137. -/
theorem cell3_arrivals :
    iter 118 19037458 = 1 ∧ iter 137 171337121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19037458 ↔ P 171337121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19037458 ≠ iter k 171337121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2065: u = 19 + 2065*32 = 66099, B = 38073106, arrivals 138/138. -/
theorem cell4_arrivals :
    iter 138 38073106 = 1 ∧ iter 138 342657953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38073106 ↔ P 342657953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 73, value 5447. -/
theorem cell4_meet : iter 73 38073106 = iter 73 342657953 := by
  decide +kernel
/-- Cell 5 at j = 2065: u = 3 + 2065*64 = 132163, B = 76125970, arrivals 120/139. -/
theorem cell5_arrivals :
    iter 120 76125970 = 1 ∧ iter 139 685133729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76125970 ↔ P 685133729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76125970 ≠ iter k 685133729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2065: u = 99 + 2065*128 = 264419, B = 152305426, arrivals 75/113. -/
theorem cell6_arrivals :
    iter 75 152305426 = 1 ∧ iter 113 1370748833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152305426 ↔ P 1370748833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 112, value 2. -/
theorem cell6_meet : iter 112 152305426 = iter 112 1370748833 := by
  decide +kernel
/-- Cell 7 at j = 2065: u = 35 + 2065*256 = 528675, B = 304516882, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 304516882 = 1 ∧ iter 133 2740651937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304516882 ↔ P 2740651937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 45729110. -/
theorem cell7_meet : iter 17 304516882 = iter 17 2740651937 := by
  decide +kernel
/-- Cell 8 at j = 2065: u = 419 + 2065*512 = 1057699, B = 609234706, arrivals 107/142. -/
theorem cell8_arrivals :
    iter 107 609234706 = 1 ∧ iter 142 5483112353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 609234706 ↔ P 5483112353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 609234706 ≠ iter k 5483112353 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2065: u = 675 + 2065*1024 = 2115235, B = 1218375442, arrivals 200/116. -/
theorem cell9_arrivals :
    iter 200 1218375442 = 1 ∧ iter 116 10965378977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1218375442 ↔ P 10965378977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 199, value 2. -/
theorem cell9_meet : iter 199 1218375442 = iter 199 10965378977 := by
  decide +kernel
/-- Cell 10 at j = 2065: u = 163 + 2065*2048 = 4229283, B = 2436067090, arrivals 174/209. -/
theorem cell10_arrivals :
    iter 174 2436067090 = 1 ∧ iter 209 21924603809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2436067090 ↔ P 21924603809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2436067090 ≠ iter k 21924603809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2065: u = 1187 + 2065*4096 = 8459427, B = 4872630034, arrivals 126/164. -/
theorem cell11_arrivals :
    iter 126 4872630034 = 1 ∧ iter 164 43853670305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4872630034 ↔ P 43853670305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 163, value 2. -/
theorem cell11_meet : iter 163 4872630034 = iter 163 43853670305 := by
  decide +kernel
/-- Cell 12 at j = 2065: u = 7331 + 2065*8192 = 16923811, B = 9748115218, arrivals 127/127. -/
theorem cell12_arrivals :
    iter 127 9748115218 = 1 ∧ iter 127 87733036961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9748115218 ↔ P 87733036961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 103, value 692. -/
theorem cell12_meet : iter 103 9748115218 = iter 103 87733036961 := by
  decide +kernel
/-- Cell 13 at j = 2065: u = 3235 + 2065*16384 = 33836195, B = 19489648402, arrivals 139/166. -/
theorem cell13_arrivals :
    iter 139 19489648402 = 1 ∧ iter 166 175406835617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19489648402 ↔ P 175406835617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19489648402 ≠ iter k 175406835617 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2065: u = 11427 + 2065*32768 = 67677347, B = 38982151954, arrivals 148/167. -/
theorem cell14_arrivals :
    iter 148 38982151954 = 1 ∧ iter 167 350839367585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38982151954 ↔ P 350839367585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38982151954 ≠ iter k 350839367585 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2065: u = 27811 + 2065*131072 = 270691491, B = 155918298898, arrivals 115/131. -/
theorem cell16_arrivals :
    iter 115 155918298898 = 1 ∧ iter 131 1403264690081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 155918298898 ↔ P 1403264690081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 130, value 2. -/
theorem cell16_meet : iter 130 155918298898 = iter 130 1403264690081 := by
  decide +kernel
/-- Cell 17 at j = 2065: u = 224419 + 2065*262144 = 541551779, B = 311933824786, arrivals 170/132. -/
theorem cell17_arrivals :
    iter 170 311933824786 = 1 ∧ iter 132 2807404423073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311933824786 ↔ P 2807404423073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 169, value 2. -/
theorem cell17_meet : iter 169 311933824786 = iter 169 2807404423073 := by
  decide +kernel
/-- Cell 18 at j = 2065: u = 93347 + 2065*524288 = 1082748067, B = 623662886674, arrivals 171/255. -/
theorem cell18_arrivals :
    iter 171 623662886674 = 1 ∧ iter 255 5612965980065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623662886674 ↔ P 5612965980065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 254, value 2. -/
theorem cell18_meet : iter 254 623662886674 = iter 254 5612965980065 := by
  decide +kernel
/-- Cell 28 at j = 2065: u = 409824419 + 2065*452984832 = 935823502499, B = 539034337439506, arrivals 260/203. -/
theorem cell28_arrivals :
    iter 260 539034337439506 = 1 ∧ iter 203 4851309036955553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539034337439506 ↔ P 4851309036955553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 539034337439506 ≠ iter k 4851309036955553 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2065: [3, 5, 8, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19037458 ≠ iter k 171337121 ∧
    iter k 76125970 ≠ iter k 685133729 ∧
    iter k 609234706 ≠ iter k 5483112353 ∧
    iter k 2436067090 ≠ iter k 21924603809 ∧
    iter k 19489648402 ≠ iter k 175406835617 ∧
    iter k 38982151954 ≠ iter k 350839367585 ∧
    iter k 539034337439506 ≠ iter k 4851309036955553 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2065
