set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3175.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3175, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3175 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3175.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3175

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










/-- Cell 0 at j = 3175: u = 0 + 3175*2 = 6350, B = 3657682, arrivals 171/95. -/
theorem cell0_arrivals :
    iter 171 3657682 = 1 ∧ iter 95 32919137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3657682 ↔ P 32919137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 170, value 2. -/
theorem cell0_meet : iter 170 3657682 = iter 170 32919137 := by
  decide +kernel
/-- Cell 1 at j = 3175: u = 1 + 3175*4 = 12701, B = 7315858, arrivals 77/172. -/
theorem cell1_arrivals :
    iter 77 7315858 = 1 ∧ iter 172 65842721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7315858 ↔ P 65842721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7315858 ≠ iter k 65842721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3175: u = 7 + 3175*8 = 25407, B = 14634514, arrivals 173/154. -/
theorem cell2_arrivals :
    iter 173 14634514 = 1 ∧ iter 154 131710625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14634514 ↔ P 131710625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14634514 ≠ iter k 131710625 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3175: u = 11 + 3175*16 = 50811, B = 29267218, arrivals 220/98. -/
theorem cell3_arrivals :
    iter 220 29267218 = 1 ∧ iter 98 263404961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29267218 ↔ P 263404961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 219, value 2. -/
theorem cell3_meet : iter 219 29267218 = iter 219 263404961 := by
  decide +kernel
/-- Cell 4 at j = 3175: u = 19 + 3175*32 = 101619, B = 58532626, arrivals 99/118. -/
theorem cell4_arrivals :
    iter 99 58532626 = 1 ∧ iter 118 526793633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58532626 ↔ P 526793633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58532626 ≠ iter k 526793633 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3175: u = 3 + 3175*64 = 203203, B = 117045010, arrivals 146/165. -/
theorem cell5_arrivals :
    iter 146 117045010 = 1 ∧ iter 165 1053405089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117045010 ↔ P 1053405089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 117045010 ≠ iter k 1053405089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3175: u = 99 + 3175*128 = 406499, B = 234143506, arrivals 101/74. -/
theorem cell6_arrivals :
    iter 101 234143506 = 1 ∧ iter 74 2107291553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234143506 ↔ P 2107291553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 234143506 ≠ iter k 2107291553 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3175: u = 35 + 3175*256 = 812835, B = 468193042, arrivals 338/140. -/
theorem cell7_arrivals :
    iter 338 468193042 = 1 ∧ iter 140 4213737377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468193042 ↔ P 4213737377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 337, value 2. -/
theorem cell7_meet : iter 337 468193042 = iter 337 4213737377 := by
  decide +kernel
/-- Cell 8 at j = 3175: u = 419 + 3175*512 = 1626019, B = 936587026, arrivals 103/122. -/
theorem cell8_arrivals :
    iter 103 936587026 = 1 ∧ iter 122 8429283233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 936587026 ↔ P 8429283233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 936587026 ≠ iter k 8429283233 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3175: u = 675 + 3175*1024 = 3251875, B = 1873080082, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 1873080082 = 1 ∧ iter 104 16857720737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1873080082 ↔ P 16857720737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 82, value 524. -/
theorem cell9_meet : iter 82 1873080082 = iter 82 16857720737 := by
  decide +kernel
/-- Cell 10 at j = 3175: u = 163 + 3175*2048 = 6502563, B = 3745476370, arrivals 105/108. -/
theorem cell10_arrivals :
    iter 105 3745476370 = 1 ∧ iter 108 33709287329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3745476370 ↔ P 33709287329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3745476370 ≠ iter k 33709287329 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3175: u = 1187 + 3175*4096 = 13005987, B = 7491448594, arrivals 247/152. -/
theorem cell11_arrivals :
    iter 247 7491448594 = 1 ∧ iter 152 67423037345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7491448594 ↔ P 67423037345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7491448594 ≠ iter k 67423037345 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3175: u = 7331 + 3175*8192 = 26016931, B = 14985752338, arrivals 229/221. -/
theorem cell12_arrivals :
    iter 229 14985752338 = 1 ∧ iter 221 134871771041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14985752338 ↔ P 134871771041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 228, value 2. -/
theorem cell12_meet : iter 228 14985752338 = iter 228 134871771041 := by
  decide +kernel
/-- Cell 13 at j = 3175: u = 3235 + 3175*16384 = 52022435, B = 29964922642, arrivals 111/154. -/
theorem cell13_arrivals :
    iter 111 29964922642 = 1 ∧ iter 154 269684303777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29964922642 ↔ P 269684303777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 29964922642 ≠ iter k 269684303777 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3175: u = 11427 + 3175*32768 = 104049827, B = 59932700434, arrivals 155/231. -/
theorem cell14_arrivals :
    iter 155 59932700434 = 1 ∧ iter 231 539394303905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59932700434 ↔ P 539394303905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 59932700434 = iter 230 539394303905 := by
  decide +kernel
/-- Cell 16 at j = 3175: u = 27811 + 3175*131072 = 416181411, B = 239720492818, arrivals 176/160. -/
theorem cell16_arrivals :
    iter 176 239720492818 = 1 ∧ iter 160 2157484435361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239720492818 ↔ P 2157484435361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 175, value 2. -/
theorem cell16_meet : iter 175 239720492818 = iter 175 2157484435361 := by
  decide +kernel
/-- Cell 17 at j = 3175: u = 224419 + 3175*262144 = 832531619, B = 479538212626, arrivals 112/299. -/
theorem cell17_arrivals :
    iter 112 479538212626 = 1 ∧ iter 299 4315843913633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479538212626 ↔ P 4315843913633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 479538212626 ≠ iter k 4315843913633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3175: u = 93347 + 3175*524288 = 1664707747, B = 958871662354, arrivals 189/162. -/
theorem cell18_arrivals :
    iter 189 958871662354 = 1 ∧ iter 162 8629844961185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958871662354 ↔ P 8629844961185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 958871662354 ≠ iter k 8629844961185 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3175: u = 409824419 + 3175*452984832 = 1438636666019, B = 828654719627026, arrivals 137/343. -/
theorem cell28_arrivals :
    iter 137 828654719627026 = 1 ∧ iter 343 7457892476643233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 828654719627026 ↔ P 7457892476643233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 342, value 2. -/
theorem cell28_meet : iter 342 828654719627026 = iter 342 7457892476643233 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 3175: [1, 2, 4, 5, 6, 8, 10, 11, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7315858 ≠ iter k 65842721 ∧
    iter k 14634514 ≠ iter k 131710625 ∧
    iter k 58532626 ≠ iter k 526793633 ∧
    iter k 117045010 ≠ iter k 1053405089 ∧
    iter k 234143506 ≠ iter k 2107291553 ∧
    iter k 936587026 ≠ iter k 8429283233 ∧
    iter k 3745476370 ≠ iter k 33709287329 ∧
    iter k 7491448594 ≠ iter k 67423037345 ∧
    iter k 29964922642 ≠ iter k 269684303777 ∧
    iter k 479538212626 ≠ iter k 4315843913633 ∧
    iter k 958871662354 ≠ iter k 8629844961185 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3175
