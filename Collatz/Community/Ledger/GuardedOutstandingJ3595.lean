set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3595.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3595, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3595 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3595.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3595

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










/-- Cell 0 at j = 3595: u = 0 + 3595*2 = 7190, B = 4141522, arrivals 92/149. -/
theorem cell0_arrivals :
    iter 92 4141522 = 1 ∧ iter 149 37273697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4141522 ↔ P 37273697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4141522 ≠ iter k 37273697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3595: u = 1 + 3595*4 = 14381, B = 8283538, arrivals 93/196. -/
theorem cell1_arrivals :
    iter 93 8283538 = 1 ∧ iter 196 74551841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8283538 ↔ P 74551841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8283538 ≠ iter k 74551841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3595: u = 7 + 3595*8 = 28767, B = 16569874, arrivals 170/170. -/
theorem cell2_arrivals :
    iter 170 16569874 = 1 ∧ iter 170 149128865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16569874 ↔ P 149128865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 29558. -/
theorem cell2_meet : iter 44 16569874 = iter 44 149128865 := by
  decide +kernel
/-- Cell 3 at j = 3595: u = 11 + 3595*16 = 57531, B = 33137938, arrivals 133/125. -/
theorem cell3_arrivals :
    iter 133 33137938 = 1 ∧ iter 125 298241441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33137938 ↔ P 298241441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 33137938 = iter 132 298241441 := by
  decide +kernel
/-- Cell 4 at j = 3595: u = 19 + 3595*32 = 115059, B = 66274066, arrivals 107/199. -/
theorem cell4_arrivals :
    iter 107 66274066 = 1 ∧ iter 199 596466593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66274066 ↔ P 596466593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 66274066 = iter 198 596466593 := by
  decide +kernel
/-- Cell 5 at j = 3595: u = 3 + 3595*64 = 230083, B = 132527890, arrivals 116/97. -/
theorem cell5_arrivals :
    iter 116 132527890 = 1 ∧ iter 97 1192751009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132527890 ↔ P 1192751009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 132527890 ≠ iter k 1192751009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3595: u = 99 + 3595*128 = 460259, B = 265109266, arrivals 136/228. -/
theorem cell6_arrivals :
    iter 136 265109266 = 1 ∧ iter 228 2385983393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265109266 ↔ P 2385983393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 227, value 2. -/
theorem cell6_meet : iter 227 265109266 = iter 227 2385983393 := by
  decide +kernel
/-- Cell 7 at j = 3595: u = 35 + 3595*256 = 920355, B = 530124562, arrivals 129/156. -/
theorem cell7_arrivals :
    iter 129 530124562 = 1 ∧ iter 156 4771121057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530124562 ↔ P 4771121057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 530124562 ≠ iter k 4771121057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3595: u = 419 + 3595*512 = 1841059, B = 1060450066, arrivals 176/100. -/
theorem cell8_arrivals :
    iter 176 1060450066 = 1 ∧ iter 100 9544050593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1060450066 ↔ P 9544050593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 175, value 2. -/
theorem cell8_meet : iter 175 1060450066 = iter 175 9544050593 := by
  decide +kernel
/-- Cell 9 at j = 3595: u = 675 + 3595*1024 = 3681955, B = 2120806162, arrivals 101/120. -/
theorem cell9_arrivals :
    iter 101 2120806162 = 1 ∧ iter 120 19087255457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2120806162 ↔ P 19087255457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2120806162 ≠ iter k 19087255457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3595: u = 163 + 3595*2048 = 7362723, B = 4240928530, arrivals 140/132. -/
theorem cell10_arrivals :
    iter 140 4240928530 = 1 ∧ iter 132 38168356769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4240928530 ↔ P 38168356769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 4240928530 = iter 139 38168356769 := by
  decide +kernel
/-- Cell 11 at j = 3595: u = 1187 + 3595*4096 = 14726307, B = 8482352914, arrivals 187/122. -/
theorem cell11_arrivals :
    iter 187 8482352914 = 1 ∧ iter 122 76341176225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8482352914 ↔ P 76341176225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8482352914 ≠ iter k 76341176225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3595: u = 7331 + 3595*8192 = 29457571, B = 16967560978, arrivals 207/180. -/
theorem cell12_arrivals :
    iter 207 16967560978 = 1 ∧ iter 180 152708048801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16967560978 ↔ P 152708048801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16967560978 ≠ iter k 152708048801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3595: u = 3235 + 3595*16384 = 58903715, B = 33928539922, arrivals 227/189. -/
theorem cell13_arrivals :
    iter 227 33928539922 = 1 ∧ iter 189 305356859297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33928539922 ↔ P 305356859297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 33928539922 = iter 226 305356859297 := by
  decide +kernel
/-- Cell 14 at j = 3595: u = 11427 + 3595*32768 = 117812387, B = 67859934994, arrivals 274/274. -/
theorem cell14_arrivals :
    iter 274 67859934994 = 1 ∧ iter 274 610739414945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67859934994 ↔ P 610739414945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 143, value 899549. -/
theorem cell14_meet : iter 143 67859934994 = iter 143 610739414945 := by
  decide +kernel
/-- Cell 16 at j = 3595: u = 27811 + 3595*131072 = 471231651, B = 271429431058, arrivals 314/287. -/
theorem cell16_arrivals :
    iter 314 271429431058 = 1 ∧ iter 287 2442864879521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271429431058 ↔ P 2442864879521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 271429431058 ≠ iter k 2442864879521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3595: u = 224419 + 3595*262144 = 942632099, B = 542956089106, arrivals 231/193. -/
theorem cell17_arrivals :
    iter 231 542956089106 = 1 ∧ iter 193 4886604801953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542956089106 ↔ P 4886604801953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 230, value 2. -/
theorem cell17_meet : iter 230 542956089106 = iter 230 4886604801953 := by
  decide +kernel
/-- Cell 18 at j = 3595: u = 93347 + 3595*524288 = 1884908707, B = 1085707415314, arrivals 159/278. -/
theorem cell18_arrivals :
    iter 159 1085707415314 = 1 ∧ iter 278 9771366737825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085707415314 ↔ P 9771366737825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1085707415314 ≠ iter k 9771366737825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3595: u = 409824419 + 3595*452984832 = 1628890295459, B = 938240810184466, arrivals 161/248. -/
theorem cell28_arrivals :
    iter 161 938240810184466 = 1 ∧ iter 248 8444167291660193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 938240810184466 ↔ P 8444167291660193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 938240810184466 ≠ iter k 8444167291660193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 3595: [0, 1, 5, 7, 9, 11, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4141522 ≠ iter k 37273697 ∧
    iter k 8283538 ≠ iter k 74551841 ∧
    iter k 132527890 ≠ iter k 1192751009 ∧
    iter k 530124562 ≠ iter k 4771121057 ∧
    iter k 2120806162 ≠ iter k 19087255457 ∧
    iter k 8482352914 ≠ iter k 76341176225 ∧
    iter k 16967560978 ≠ iter k 152708048801 ∧
    iter k 271429431058 ≠ iter k 2442864879521 ∧
    iter k 1085707415314 ≠ iter k 9771366737825 ∧
    iter k 938240810184466 ≠ iter k 8444167291660193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3595
