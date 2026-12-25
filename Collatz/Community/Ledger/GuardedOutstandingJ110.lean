set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 110.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 110, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 110 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 110.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ110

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










/-- Cell 0 at j = 110: u = 0 + 110*2 = 220, B = 126802, arrivals 79/87. -/
theorem cell0_arrivals :
    iter 79 126802 = 1 ∧ iter 87 1141217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126802 ↔ P 1141217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 2. -/
theorem cell0_meet : iter 86 126802 = iter 86 1141217 := by
  decide +kernel
/-- Cell 1 at j = 110: u = 1 + 110*4 = 441, B = 254098, arrivals 72/99. -/
theorem cell1_arrivals :
    iter 72 254098 = 1 ∧ iter 99 2286881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254098 ↔ P 2286881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 254098 ≠ iter k 2286881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 110: u = 7 + 110*8 = 887, B = 510994, arrivals 127/108. -/
theorem cell2_arrivals :
    iter 127 510994 = 1 ∧ iter 108 4598945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510994 ↔ P 4598945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 510994 ≠ iter k 4598945 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 110: u = 11 + 110*16 = 1771, B = 1020178, arrivals 74/74. -/
theorem cell3_arrivals :
    iter 74 1020178 = 1 ∧ iter 74 9181601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1020178 ↔ P 9181601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 122699. -/
theorem cell3_meet : iter 30 1020178 = iter 30 9181601 := by
  decide +kernel
/-- Cell 4 at j = 110: u = 19 + 110*32 = 3539, B = 2038546, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 2038546 = 1 ∧ iter 94 18346913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2038546 ↔ P 18346913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 63, value 33176. -/
theorem cell4_meet : iter 63 2038546 = iter 63 18346913 := by
  decide +kernel
/-- Cell 5 at j = 110: u = 3 + 110*64 = 7043, B = 4056850, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 4056850 = 1 ∧ iter 149 36511649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4056850 ↔ P 36511649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 40, value 115787. -/
theorem cell5_meet : iter 40 4056850 = iter 40 36511649 := by
  decide +kernel
/-- Cell 6 at j = 110: u = 99 + 110*128 = 14179, B = 8167186, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 8167186 = 1 ∧ iter 85 73504673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8167186 ↔ P 73504673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 3890. -/
theorem cell6_meet : iter 57 8167186 = iter 57 73504673 := by
  decide +kernel
/-- Cell 7 at j = 110: u = 35 + 110*256 = 28195, B = 16240402, arrivals 132/151. -/
theorem cell7_arrivals :
    iter 132 16240402 = 1 ∧ iter 151 146163617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16240402 ↔ P 146163617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 16240402 ≠ iter k 146163617 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 110: u = 419 + 110*512 = 56739, B = 32681746, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 32681746 = 1 ∧ iter 114 294135713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32681746 ↔ P 294135713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 3680849. -/
theorem cell8_meet : iter 19 32681746 = iter 19 294135713 := by
  decide +kernel
/-- Cell 9 at j = 110: u = 675 + 110*1024 = 113315, B = 65269522, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 65269522 = 1 ∧ iter 153 587425697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65269522 ↔ P 587425697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 39, value 137990. -/
theorem cell9_meet : iter 39 65269522 = iter 39 587425697 := by
  decide +kernel
/-- Cell 10 at j = 110: u = 163 + 110*2048 = 225443, B = 129855250, arrivals 97/89. -/
theorem cell10_arrivals :
    iter 97 129855250 = 1 ∧ iter 89 1168697249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129855250 ↔ P 1168697249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 96, value 2. -/
theorem cell10_meet : iter 96 129855250 = iter 96 1168697249 := by
  decide +kernel
/-- Cell 11 at j = 110: u = 1187 + 110*4096 = 451747, B = 260206354, arrivals 66/101. -/
theorem cell11_arrivals :
    iter 66 260206354 = 1 ∧ iter 101 2341857185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260206354 ↔ P 2341857185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 260206354 ≠ iter k 2341857185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 110: u = 7331 + 110*8192 = 908451, B = 523267858, arrivals 72/118. -/
theorem cell12_arrivals :
    iter 72 523267858 = 1 ∧ iter 118 4709410721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523267858 ↔ P 4709410721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 2. -/
theorem cell12_meet : iter 117 523267858 = iter 117 4709410721 := by
  decide +kernel
/-- Cell 13 at j = 110: u = 3235 + 110*16384 = 1805475, B = 1039953682, arrivals 184/184. -/
theorem cell13_arrivals :
    iter 184 1039953682 = 1 ∧ iter 184 9359583137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1039953682 ↔ P 9359583137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 19787483. -/
theorem cell13_meet : iter 39 1039953682 = iter 39 9359583137 := by
  decide +kernel
/-- Cell 14 at j = 110: u = 11427 + 110*32768 = 3615907, B = 2082762514, arrivals 101/177. -/
theorem cell14_arrivals :
    iter 101 2082762514 = 1 ∧ iter 177 18744862625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2082762514 ↔ P 18744862625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 176, value 2. -/
theorem cell14_meet : iter 176 2082762514 = iter 176 18744862625 := by
  decide +kernel
/-- Cell 16 at j = 110: u = 27811 + 110*131072 = 14445731, B = 8320741138, arrivals 198/168. -/
theorem cell16_arrivals :
    iter 198 8320741138 = 1 ∧ iter 168 74886670241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8320741138 ↔ P 74886670241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 8320741138 = iter 197 74886670241 := by
  decide +kernel
/-- Cell 17 at j = 110: u = 224419 + 110*262144 = 29060259, B = 16738709266, arrivals 123/226. -/
theorem cell17_arrivals :
    iter 123 16738709266 = 1 ∧ iter 226 150648383393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16738709266 ↔ P 150648383393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 16738709266 ≠ iter k 150648383393 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 110: u = 93347 + 110*524288 = 57765027, B = 33272655634, arrivals 105/124. -/
theorem cell18_arrivals :
    iter 105 33272655634 = 1 ∧ iter 124 299453900705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33272655634 ↔ P 299453900705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 33272655634 ≠ iter k 299453900705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 110: u = 409824419 + 110*452984832 = 50238155939, B = 28937177820946, arrivals 227/227. -/
theorem cell28_arrivals :
    iter 227 28937177820946 = 1 ∧ iter 227 260434600388513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28937177820946 ↔ P 260434600388513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 55121724821. -/
theorem cell28_meet : iter 55 28937177820946 = iter 55 260434600388513 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 110: [1, 2, 7, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 254098 ≠ iter k 2286881 ∧
    iter k 510994 ≠ iter k 4598945 ∧
    iter k 16240402 ≠ iter k 146163617 ∧
    iter k 260206354 ≠ iter k 2341857185 ∧
    iter k 16738709266 ≠ iter k 150648383393 ∧
    iter k 33272655634 ≠ iter k 299453900705 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ110
