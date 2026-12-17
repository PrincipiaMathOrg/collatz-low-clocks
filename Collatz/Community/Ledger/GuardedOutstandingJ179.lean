set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 179.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 179, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 179 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 179.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ179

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










/-- Cell 0 at j = 179: u = 0 + 179*2 = 358, B = 206290, arrivals 59/113. -/
theorem cell0_arrivals :
    iter 59 206290 = 1 ∧ iter 113 1856609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206290 ↔ P 1856609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 206290 = iter 112 1856609 := by
  decide +kernel
/-- Cell 1 at j = 179: u = 1 + 179*4 = 717, B = 413074, arrivals 57/133. -/
theorem cell1_arrivals :
    iter 57 413074 = 1 ∧ iter 133 3717665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 413074 ↔ P 3717665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 413074 = iter 132 3717665 := by
  decide +kernel
/-- Cell 2 at j = 179: u = 7 + 179*8 = 1439, B = 828946, arrivals 77/77. -/
theorem cell2_arrivals :
    iter 77 828946 = 1 ∧ iter 77 7460513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828946 ↔ P 7460513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 19694. -/
theorem cell2_meet : iter 26 828946 = iter 26 7460513 := by
  decide +kernel
/-- Cell 3 at j = 179: u = 11 + 179*16 = 2875, B = 1656082, arrivals 62/97. -/
theorem cell3_arrivals :
    iter 62 1656082 = 1 ∧ iter 97 14904737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1656082 ↔ P 14904737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1656082 ≠ iter k 14904737 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 179: u = 19 + 179*32 = 5747, B = 3310354, arrivals 117/125. -/
theorem cell4_arrivals :
    iter 117 3310354 = 1 ∧ iter 125 29793185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3310354 ↔ P 29793185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 124, value 2. -/
theorem cell4_meet : iter 124 3310354 = iter 124 29793185 := by
  decide +kernel
/-- Cell 5 at j = 179: u = 3 + 179*64 = 11459, B = 6600466, arrivals 248/156. -/
theorem cell5_arrivals :
    iter 248 6600466 = 1 ∧ iter 156 59404193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6600466 ↔ P 59404193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 247, value 2. -/
theorem cell5_meet : iter 247 6600466 = iter 247 59404193 := by
  decide +kernel
/-- Cell 6 at j = 179: u = 99 + 179*128 = 23011, B = 13254418, arrivals 127/138. -/
theorem cell6_arrivals :
    iter 127 13254418 = 1 ∧ iter 138 119289761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13254418 ↔ P 119289761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 13254418 ≠ iter k 119289761 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 179: u = 35 + 179*256 = 45859, B = 26414866, arrivals 204/204. -/
theorem cell7_arrivals :
    iter 204 26414866 = 1 ∧ iter 204 237733793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26414866 ↔ P 237733793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 8925086. -/
theorem cell7_meet : iter 19 26414866 = iter 19 237733793 := by
  decide +kernel
/-- Cell 8 at j = 179: u = 419 + 179*512 = 92067, B = 53030674, arrivals 83/186. -/
theorem cell8_arrivals :
    iter 83 53030674 = 1 ∧ iter 186 477276065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53030674 ↔ P 477276065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 53030674 ≠ iter k 477276065 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 179: u = 675 + 179*1024 = 183971, B = 105967378, arrivals 114/103. -/
theorem cell9_arrivals :
    iter 114 105967378 = 1 ∧ iter 103 953706401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105967378 ↔ P 953706401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 105967378 ≠ iter k 953706401 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 179: u = 163 + 179*2048 = 366755, B = 211250962, arrivals 104/134. -/
theorem cell10_arrivals :
    iter 104 211250962 = 1 ∧ iter 134 1901258657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211250962 ↔ P 1901258657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 133, value 2. -/
theorem cell10_meet : iter 133 211250962 = iter 133 1901258657 := by
  decide +kernel
/-- Cell 11 at j = 179: u = 1187 + 179*4096 = 734371, B = 422997778, arrivals 132/292. -/
theorem cell11_arrivals :
    iter 132 422997778 = 1 ∧ iter 292 3806980001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422997778 ↔ P 3806980001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 291, value 2. -/
theorem cell11_meet : iter 291 422997778 = iter 291 3806980001 := by
  decide +kernel
/-- Cell 12 at j = 179: u = 7331 + 179*8192 = 1473699, B = 848850706, arrivals 87/171. -/
theorem cell12_arrivals :
    iter 87 848850706 = 1 ∧ iter 171 7639656353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848850706 ↔ P 7639656353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 170, value 2. -/
theorem cell12_meet : iter 170 848850706 = iter 170 7639656353 := by
  decide +kernel
/-- Cell 13 at j = 179: u = 3235 + 179*16384 = 2935971, B = 1691119378, arrivals 137/191. -/
theorem cell13_arrivals :
    iter 137 1691119378 = 1 ∧ iter 191 15220074401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1691119378 ↔ P 15220074401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 1691119378 = iter 190 15220074401 := by
  decide +kernel
/-- Cell 14 at j = 179: u = 11427 + 179*32768 = 5876899, B = 3385093906, arrivals 138/108. -/
theorem cell14_arrivals :
    iter 138 3385093906 = 1 ∧ iter 108 30465845153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3385093906 ↔ P 30465845153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 137, value 2. -/
theorem cell14_meet : iter 137 3385093906 = iter 137 30465845153 := by
  decide +kernel
/-- Cell 16 at j = 179: u = 27811 + 179*131072 = 23489699, B = 13530066706, arrivals 110/110. -/
theorem cell16_arrivals :
    iter 110 13530066706 = 1 ∧ iter 110 121770600353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13530066706 ↔ P 121770600353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 305114384. -/
theorem cell16_meet : iter 34 13530066706 = iter 34 121770600353 := by
  decide +kernel
/-- Cell 17 at j = 179: u = 224419 + 179*262144 = 47148195, B = 27157360402, arrivals 168/176. -/
theorem cell17_arrivals :
    iter 168 27157360402 = 1 ∧ iter 176 244416243617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27157360402 ↔ P 244416243617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 27157360402 = iter 175 244416243617 := by
  decide +kernel
/-- Cell 18 at j = 179: u = 93347 + 179*524288 = 93940899, B = 54109957906, arrivals 142/196. -/
theorem cell18_arrivals :
    iter 142 54109957906 = 1 ∧ iter 196 486989621153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54109957906 ↔ P 486989621153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 195, value 2. -/
theorem cell18_meet : iter 195 54109957906 = iter 195 486989621153 := by
  decide +kernel
/-- Cell 28 at j = 179: u = 409824419 + 179*452984832 = 81494109347, B = 46940606983954, arrivals 212/182. -/
theorem cell28_arrivals :
    iter 212 46940606983954 = 1 ∧ iter 182 422465462855585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46940606983954 ↔ P 422465462855585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 211, value 2. -/
theorem cell28_meet : iter 211 46940606983954 = iter 211 422465462855585 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 179: [3, 6, 8, 9]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1656082 ≠ iter k 14904737 ∧
    iter k 13254418 ≠ iter k 119289761 ∧
    iter k 53030674 ≠ iter k 477276065 ∧
    iter k 105967378 ≠ iter k 953706401 :=
  ⟨cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k⟩

end GuardedOutstandingJ179
