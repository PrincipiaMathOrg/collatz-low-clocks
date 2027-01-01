set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2144.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2144, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2144 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2144.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2144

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










/-- Cell 0 at j = 2144: u = 0 + 2144*2 = 4288, B = 2469970, arrivals 115/153. -/
theorem cell0_arrivals :
    iter 115 2469970 = 1 ∧ iter 153 22229729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2469970 ↔ P 22229729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 152, value 2. -/
theorem cell0_meet : iter 152 2469970 = iter 152 22229729 := by
  decide +kernel
/-- Cell 1 at j = 2144: u = 1 + 2144*4 = 8577, B = 4940434, arrivals 59/78. -/
theorem cell1_arrivals :
    iter 59 4940434 = 1 ∧ iter 78 44463905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4940434 ↔ P 44463905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4940434 ≠ iter k 44463905 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2144: u = 7 + 2144*8 = 17159, B = 9883666, arrivals 82/166. -/
theorem cell2_arrivals :
    iter 82 9883666 = 1 ∧ iter 166 88952993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9883666 ↔ P 88952993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 165, value 2. -/
theorem cell2_meet : iter 165 9883666 = iter 165 88952993 := by
  decide +kernel
/-- Cell 3 at j = 2144: u = 11 + 2144*16 = 34315, B = 19765522, arrivals 202/145. -/
theorem cell3_arrivals :
    iter 202 19765522 = 1 ∧ iter 145 177889697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19765522 ↔ P 177889697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19765522 ≠ iter k 177889697 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2144: u = 19 + 2144*32 = 68627, B = 39529234, arrivals 84/84. -/
theorem cell4_arrivals :
    iter 84 39529234 = 1 ∧ iter 84 355763105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39529234 ↔ P 355763105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 939107. -/
theorem cell4_meet : iter 26 39529234 = iter 26 355763105 := by
  decide +kernel
/-- Cell 5 at j = 2144: u = 3 + 2144*64 = 137219, B = 79038226, arrivals 223/223. -/
theorem cell5_arrivals :
    iter 223 79038226 = 1 ∧ iter 223 711344033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79038226 ↔ P 711344033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 13352762. -/
theorem cell5_meet : iter 20 79038226 = iter 20 711344033 := by
  decide +kernel
/-- Cell 6 at j = 2144: u = 99 + 2144*128 = 274531, B = 158129938, arrivals 159/148. -/
theorem cell6_arrivals :
    iter 159 158129938 = 1 ∧ iter 148 1423169441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158129938 ↔ P 1423169441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 158129938 ≠ iter k 1423169441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2144: u = 35 + 2144*256 = 548899, B = 316165906, arrivals 160/160. -/
theorem cell7_arrivals :
    iter 160 316165906 = 1 ∧ iter 160 2845493153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316165906 ↔ P 2845493153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 31652291. -/
theorem cell7_meet : iter 16 316165906 = iter 16 2845493153 := by
  decide +kernel
/-- Cell 8 at j = 2144: u = 419 + 2144*512 = 1098147, B = 632532754, arrivals 88/88. -/
theorem cell8_arrivals :
    iter 88 632532754 = 1 ∧ iter 88 5692794785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632532754 ↔ P 5692794785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 47493524. -/
theorem cell8_meet : iter 18 632532754 = iter 18 5692794785 := by
  decide +kernel
/-- Cell 9 at j = 2144: u = 675 + 2144*1024 = 2196131, B = 1264971538, arrivals 151/89. -/
theorem cell9_arrivals :
    iter 151 1264971538 = 1 ∧ iter 89 11384743841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1264971538 ↔ P 11384743841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 150, value 2. -/
theorem cell9_meet : iter 150 1264971538 = iter 150 11384743841 := by
  decide +kernel
/-- Cell 10 at j = 2144: u = 163 + 2144*2048 = 4391075, B = 2529259282, arrivals 90/136. -/
theorem cell10_arrivals :
    iter 90 2529259282 = 1 ∧ iter 136 22763333537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2529259282 ↔ P 22763333537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2529259282 = iter 135 22763333537 := by
  decide +kernel
/-- Cell 11 at j = 2144: u = 1187 + 2144*4096 = 8783011, B = 5059014418, arrivals 137/137. -/
theorem cell11_arrivals :
    iter 137 5059014418 = 1 ∧ iter 137 45531129761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5059014418 ↔ P 45531129761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 571718. -/
theorem cell11_meet : iter 67 5059014418 = iter 67 45531129761 := by
  decide +kernel
/-- Cell 12 at j = 2144: u = 7331 + 2144*8192 = 17570979, B = 10120883986, arrivals 211/146. -/
theorem cell12_arrivals :
    iter 211 10120883986 = 1 ∧ iter 146 91087955873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10120883986 ↔ P 91087955873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10120883986 ≠ iter k 91087955873 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2144: u = 3235 + 2144*16384 = 35130531, B = 20235185938, arrivals 220/220. -/
theorem cell13_arrivals :
    iter 220 20235185938 = 1 ∧ iter 220 182116673441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20235185938 ↔ P 182116673441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 27911. -/
theorem cell13_meet : iter 132 20235185938 = iter 132 182116673441 := by
  decide +kernel
/-- Cell 14 at j = 2144: u = 11427 + 2144*32768 = 70266019, B = 40473227026, arrivals 251/159. -/
theorem cell14_arrivals :
    iter 251 40473227026 = 1 ∧ iter 159 364259043233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40473227026 ↔ P 364259043233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 250, value 2. -/
theorem cell14_meet : iter 250 40473227026 = iter 250 364259043233 := by
  decide +kernel
/-- Cell 16 at j = 2144: u = 27811 + 2144*131072 = 281046179, B = 161882599186, arrivals 223/223. -/
theorem cell16_arrivals :
    iter 223 161882599186 = 1 ∧ iter 223 1456943392673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161882599186 ↔ P 1456943392673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 172, value 2126. -/
theorem cell16_meet : iter 172 161882599186 = iter 172 1456943392673 := by
  decide +kernel
/-- Cell 17 at j = 2144: u = 224419 + 2144*262144 = 562261155, B = 323862425362, arrivals 170/113. -/
theorem cell17_arrivals :
    iter 170 323862425362 = 1 ∧ iter 113 2914761828257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 323862425362 ↔ P 2914761828257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 323862425362 ≠ iter k 2914761828257 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2144: u = 93347 + 2144*524288 = 1124166819, B = 647520087826, arrivals 225/144. -/
theorem cell18_arrivals :
    iter 225 647520087826 = 1 ∧ iter 144 5827680790433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 647520087826 ↔ P 5827680790433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 647520087826 ≠ iter k 5827680790433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2144: u = 409824419 + 2144*452984832 = 971609304227, B = 559646959234834, arrivals 203/233. -/
theorem cell28_arrivals :
    iter 203 559646959234834 = 1 ∧ iter 233 5036822633113505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559646959234834 ↔ P 5036822633113505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 232, value 2. -/
theorem cell28_meet : iter 232 559646959234834 = iter 232 5036822633113505 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2144: [1, 3, 6, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4940434 ≠ iter k 44463905 ∧
    iter k 19765522 ≠ iter k 177889697 ∧
    iter k 158129938 ≠ iter k 1423169441 ∧
    iter k 10120883986 ≠ iter k 91087955873 ∧
    iter k 323862425362 ≠ iter k 2914761828257 ∧
    iter k 647520087826 ≠ iter k 5827680790433 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2144
