set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1845.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1845, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1845 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1845.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1845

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










/-- Cell 0 at j = 1845: u = 0 + 1845*2 = 3690, B = 2125522, arrivals 72/99. -/
theorem cell0_arrivals :
    iter 72 2125522 = 1 ∧ iter 99 19129697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2125522 ↔ P 19129697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2125522 ≠ iter k 19129697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1845: u = 1 + 1845*4 = 7381, B = 4251538, arrivals 157/138. -/
theorem cell1_arrivals :
    iter 157 4251538 = 1 ∧ iter 138 38263841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4251538 ↔ P 38263841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4251538 ≠ iter k 38263841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1845: u = 7 + 1845*8 = 14767, B = 8505874, arrivals 112/131. -/
theorem cell2_arrivals :
    iter 112 8505874 = 1 ∧ iter 131 76552865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8505874 ↔ P 76552865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8505874 ≠ iter k 76552865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1845: u = 11 + 1845*16 = 29531, B = 17009938, arrivals 178/178. -/
theorem cell3_arrivals :
    iter 178 17009938 = 1 ∧ iter 178 153089441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17009938 ↔ P 153089441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 511454. -/
theorem cell3_meet : iter 32 17009938 = iter 32 153089441 := by
  decide +kernel
/-- Cell 4 at j = 1845: u = 19 + 1845*32 = 59059, B = 34018066, arrivals 95/217. -/
theorem cell4_arrivals :
    iter 95 34018066 = 1 ∧ iter 217 306162593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34018066 ↔ P 306162593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 216, value 2. -/
theorem cell4_meet : iter 216 34018066 = iter 216 306162593 := by
  decide +kernel
/-- Cell 5 at j = 1845: u = 3 + 1845*64 = 118083, B = 68015890, arrivals 134/134. -/
theorem cell5_arrivals :
    iter 134 68015890 = 1 ∧ iter 134 612143009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68015890 ↔ P 612143009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 938. -/
theorem cell5_meet : iter 116 68015890 = iter 116 612143009 := by
  decide +kernel
/-- Cell 6 at j = 1845: u = 99 + 1845*128 = 236259, B = 136085266, arrivals 135/135. -/
theorem cell6_arrivals :
    iter 135 136085266 = 1 ∧ iter 135 1224767393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136085266 ↔ P 1224767393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 314603777. -/
theorem cell6_meet : iter 40 136085266 = iter 40 1224767393 := by
  decide +kernel
/-- Cell 7 at j = 1845: u = 35 + 1845*256 = 472355, B = 272076562, arrivals 109/106. -/
theorem cell7_arrivals :
    iter 109 272076562 = 1 ∧ iter 106 2448689057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272076562 ↔ P 2448689057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 272076562 ≠ iter k 2448689057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1845: u = 419 + 1845*512 = 945059, B = 544354066, arrivals 164/164. -/
theorem cell8_arrivals :
    iter 164 544354066 = 1 ∧ iter 164 4899186593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 544354066 ↔ P 4899186593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 51729455. -/
theorem cell8_meet : iter 24 544354066 = iter 24 4899186593 := by
  decide +kernel
/-- Cell 9 at j = 1845: u = 675 + 1845*1024 = 1889955, B = 1088614162, arrivals 108/165. -/
theorem cell9_arrivals :
    iter 108 1088614162 = 1 ∧ iter 165 9797527457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1088614162 ↔ P 9797527457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1088614162 ≠ iter k 9797527457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1845: u = 163 + 1845*2048 = 3778723, B = 2176544530, arrivals 166/161. -/
theorem cell10_arrivals :
    iter 166 2176544530 = 1 ∧ iter 161 19588900769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2176544530 ↔ P 19588900769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2176544530 ≠ iter k 19588900769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1845: u = 1187 + 1845*4096 = 7558307, B = 4353584914, arrivals 186/186. -/
theorem cell11_arrivals :
    iter 186 4353584914 = 1 ∧ iter 186 39182264225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4353584914 ↔ P 39182264225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 58178963. -/
theorem cell11_meet : iter 30 4353584914 = iter 30 39182264225 := by
  decide +kernel
/-- Cell 12 at j = 1845: u = 7331 + 1845*8192 = 15121571, B = 8710024978, arrivals 111/290. -/
theorem cell12_arrivals :
    iter 111 8710024978 = 1 ∧ iter 290 78390224801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8710024978 ↔ P 78390224801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8710024978 ≠ iter k 78390224801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1845: u = 3235 + 1845*16384 = 30231715, B = 17413467922, arrivals 112/115. -/
theorem cell13_arrivals :
    iter 112 17413467922 = 1 ∧ iter 115 156721211297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17413467922 ↔ P 156721211297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 17413467922 ≠ iter k 156721211297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1845: u = 11427 + 1845*32768 = 60468387, B = 34829790994, arrivals 116/181. -/
theorem cell14_arrivals :
    iter 116 34829790994 = 1 ∧ iter 181 313468118945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34829790994 ↔ P 313468118945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 34829790994 ≠ iter k 313468118945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1845: u = 27811 + 1845*131072 = 241855651, B = 139308855058, arrivals 167/172. -/
theorem cell16_arrivals :
    iter 167 139308855058 = 1 ∧ iter 172 1253779695521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139308855058 ↔ P 1253779695521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 139308855058 ≠ iter k 1253779695521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1845: u = 224419 + 1845*262144 = 483880099, B = 278714937106, arrivals 146/168. -/
theorem cell17_arrivals :
    iter 146 278714937106 = 1 ∧ iter 168 2508434433953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 278714937106 ↔ P 2508434433953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 167, value 2. -/
theorem cell17_meet : iter 167 278714937106 = iter 167 2508434433953 := by
  decide +kernel
/-- Cell 18 at j = 1845: u = 93347 + 1845*524288 = 967404707, B = 557225111314, arrivals 117/277. -/
theorem cell18_arrivals :
    iter 117 557225111314 = 1 ∧ iter 277 5015026001825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 557225111314 ↔ P 5015026001825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 276, value 2. -/
theorem cell18_meet : iter 276 557225111314 = iter 276 5015026001825 := by
  decide +kernel
/-- Cell 28 at j = 1845: u = 409824419 + 1845*452984832 = 836166839459, B = 481632099528466, arrivals 274/274. -/
theorem cell28_arrivals :
    iter 274 481632099528466 = 1 ∧ iter 274 4334688895756193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481632099528466 ↔ P 4334688895756193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 84853192457. -/
theorem cell28_meet : iter 41 481632099528466 = iter 41 4334688895756193 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1845: [0, 1, 2, 7, 9, 10, 12, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2125522 ≠ iter k 19129697 ∧
    iter k 4251538 ≠ iter k 38263841 ∧
    iter k 8505874 ≠ iter k 76552865 ∧
    iter k 272076562 ≠ iter k 2448689057 ∧
    iter k 1088614162 ≠ iter k 9797527457 ∧
    iter k 2176544530 ≠ iter k 19588900769 ∧
    iter k 8710024978 ≠ iter k 78390224801 ∧
    iter k 17413467922 ≠ iter k 156721211297 ∧
    iter k 34829790994 ≠ iter k 313468118945 ∧
    iter k 139308855058 ≠ iter k 1253779695521 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1845
