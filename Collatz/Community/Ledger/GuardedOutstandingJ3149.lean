set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3149.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3149, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3149 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3149.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3149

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










/-- Cell 0 at j = 3149: u = 0 + 3149*2 = 6298, B = 3627730, arrivals 133/152. -/
theorem cell0_arrivals :
    iter 133 3627730 = 1 ∧ iter 152 32649569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3627730 ↔ P 32649569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3627730 ≠ iter k 32649569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3149: u = 1 + 3149*4 = 12597, B = 7255954, arrivals 126/153. -/
theorem cell1_arrivals :
    iter 126 7255954 = 1 ∧ iter 153 65303585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7255954 ↔ P 65303585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7255954 ≠ iter k 65303585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3149: u = 7 + 3149*8 = 25199, B = 14514706, arrivals 108/116. -/
theorem cell2_arrivals :
    iter 108 14514706 = 1 ∧ iter 116 130632353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14514706 ↔ P 130632353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14514706 = iter 115 130632353 := by
  decide +kernel
/-- Cell 3 at j = 3149: u = 11 + 3149*16 = 50395, B = 29027602, arrivals 128/101. -/
theorem cell3_arrivals :
    iter 128 29027602 = 1 ∧ iter 101 261248417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29027602 ↔ P 261248417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29027602 ≠ iter k 261248417 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3149: u = 19 + 3149*32 = 100787, B = 58053394, arrivals 156/156. -/
theorem cell4_arrivals :
    iter 156 58053394 = 1 ∧ iter 156 522480545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58053394 ↔ P 522480545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 110, value 5690. -/
theorem cell4_meet : iter 110 58053394 = iter 110 522480545 := by
  decide +kernel
/-- Cell 5 at j = 3149: u = 3 + 3149*64 = 201539, B = 116086546, arrivals 165/165. -/
theorem cell5_arrivals :
    iter 165 116086546 = 1 ∧ iter 165 1044778913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116086546 ↔ P 1044778913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 61, value 31097. -/
theorem cell5_meet : iter 61 116086546 = iter 61 1044778913 := by
  decide +kernel
/-- Cell 6 at j = 3149: u = 99 + 3149*128 = 403171, B = 232226578, arrivals 131/139. -/
theorem cell6_arrivals :
    iter 131 232226578 = 1 ∧ iter 139 2090039201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232226578 ↔ P 2090039201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 138, value 2. -/
theorem cell6_meet : iter 138 232226578 = iter 138 2090039201 := by
  decide +kernel
/-- Cell 7 at j = 3149: u = 35 + 3149*256 = 806179, B = 464359186, arrivals 140/132. -/
theorem cell7_arrivals :
    iter 140 464359186 = 1 ∧ iter 132 4179232673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 464359186 ↔ P 4179232673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 139, value 2. -/
theorem cell7_meet : iter 139 464359186 = iter 139 4179232673 := by
  decide +kernel
/-- Cell 8 at j = 3149: u = 419 + 3149*512 = 1612707, B = 928919314, arrivals 133/160. -/
theorem cell8_arrivals :
    iter 133 928919314 = 1 ∧ iter 160 8360273825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 928919314 ↔ P 8360273825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 928919314 ≠ iter k 8360273825 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3149: u = 675 + 3149*1024 = 3225251, B = 1857744658, arrivals 142/226. -/
theorem cell9_arrivals :
    iter 142 1857744658 = 1 ∧ iter 226 16719701921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1857744658 ↔ P 16719701921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 1857744658 = iter 225 16719701921 := by
  decide +kernel
/-- Cell 10 at j = 3149: u = 163 + 3149*2048 = 6449315, B = 3714805522, arrivals 162/200. -/
theorem cell10_arrivals :
    iter 162 3714805522 = 1 ∧ iter 200 33433249697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3714805522 ↔ P 33433249697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 199, value 2. -/
theorem cell10_meet : iter 199 3714805522 = iter 199 33433249697 := by
  decide +kernel
/-- Cell 11 at j = 3149: u = 1187 + 3149*4096 = 12899491, B = 7430106898, arrivals 163/155. -/
theorem cell11_arrivals :
    iter 163 7430106898 = 1 ∧ iter 155 66870962081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7430106898 ↔ P 66870962081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 7430106898 = iter 162 66870962081 := by
  decide +kernel
/-- Cell 12 at j = 3149: u = 7331 + 3149*8192 = 25803939, B = 14863068946, arrivals 164/126. -/
theorem cell12_arrivals :
    iter 164 14863068946 = 1 ∧ iter 126 133767620513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14863068946 ↔ P 133767620513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14863068946 = iter 163 133767620513 := by
  decide +kernel
/-- Cell 13 at j = 3149: u = 3235 + 3149*16384 = 51596451, B = 29719555858, arrivals 165/173. -/
theorem cell13_arrivals :
    iter 165 29719555858 = 1 ∧ iter 173 267476002721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29719555858 ↔ P 267476002721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 29719555858 = iter 172 267476002721 := by
  decide +kernel
/-- Cell 14 at j = 3149: u = 11427 + 3149*32768 = 103197859, B = 59441966866, arrivals 231/112. -/
theorem cell14_arrivals :
    iter 231 59441966866 = 1 ∧ iter 112 534977701793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59441966866 ↔ P 534977701793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 59441966866 ≠ iter k 534977701793 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3149: u = 27811 + 3149*131072 = 412773539, B = 237757558546, arrivals 168/206. -/
theorem cell16_arrivals :
    iter 168 237757558546 = 1 ∧ iter 206 2139818026913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237757558546 ↔ P 2139818026913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 237757558546 = iter 205 2139818026913 := by
  decide +kernel
/-- Cell 17 at j = 3149: u = 224419 + 3149*262144 = 825715875, B = 475612344082, arrivals 131/291. -/
theorem cell17_arrivals :
    iter 131 475612344082 = 1 ∧ iter 291 4280511096737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475612344082 ↔ P 4280511096737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 290, value 2. -/
theorem cell17_meet : iter 290 475612344082 = iter 290 4280511096737 := by
  decide +kernel
/-- Cell 18 at j = 3149: u = 93347 + 3149*524288 = 1651076259, B = 951019925266, arrivals 170/178. -/
theorem cell18_arrivals :
    iter 170 951019925266 = 1 ∧ iter 178 8559179327393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951019925266 ↔ P 8559179327393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 177, value 2. -/
theorem cell18_meet : iter 177 951019925266 = iter 177 8559179327393 := by
  decide +kernel
/-- Cell 28 at j = 3149: u = 409824419 + 3149*452984832 = 1426859060387, B = 821870818782994, arrivals 305/156. -/
theorem cell28_arrivals :
    iter 305 821870818782994 = 1 ∧ iter 156 7396837369046945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 821870818782994 ↔ P 7396837369046945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 821870818782994 ≠ iter k 7396837369046945 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3149: [0, 1, 3, 8, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3627730 ≠ iter k 32649569 ∧
    iter k 7255954 ≠ iter k 65303585 ∧
    iter k 29027602 ≠ iter k 261248417 ∧
    iter k 928919314 ≠ iter k 8360273825 ∧
    iter k 59441966866 ≠ iter k 534977701793 ∧
    iter k 821870818782994 ≠ iter k 7396837369046945 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3149
