set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1447.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1447, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1447 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1447.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1447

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










/-- Cell 0 at j = 1447: u = 0 + 1447*2 = 2894, B = 1667026, arrivals 92/116. -/
theorem cell0_arrivals :
    iter 92 1667026 = 1 ∧ iter 116 15003233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1667026 ↔ P 15003233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1667026 = iter 115 15003233 := by
  decide +kernel
/-- Cell 1 at j = 1447: u = 1 + 1447*4 = 5789, B = 3334546, arrivals 117/228. -/
theorem cell1_arrivals :
    iter 117 3334546 = 1 ∧ iter 228 30010913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3334546 ↔ P 30010913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3334546 ≠ iter k 30010913 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1447: u = 7 + 1447*8 = 11583, B = 6671890, arrivals 183/61. -/
theorem cell2_arrivals :
    iter 183 6671890 = 1 ∧ iter 61 60047009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6671890 ↔ P 60047009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 182, value 2. -/
theorem cell2_meet : iter 182 6671890 = iter 182 60047009 := by
  decide +kernel
/-- Cell 3 at j = 1447: u = 11 + 1447*16 = 23163, B = 13341970, arrivals 62/62. -/
theorem cell3_arrivals :
    iter 62 13341970 = 1 ∧ iter 62 120077729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13341970 ↔ P 120077729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 34, value 11144. -/
theorem cell3_meet : iter 34 13341970 = iter 34 120077729 := by
  decide +kernel
/-- Cell 4 at j = 1447: u = 19 + 1447*32 = 46323, B = 26682130, arrivals 120/112. -/
theorem cell4_arrivals :
    iter 120 26682130 = 1 ∧ iter 112 240139169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26682130 ↔ P 240139169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 119, value 2. -/
theorem cell4_meet : iter 119 26682130 = iter 119 240139169 := by
  decide +kernel
/-- Cell 5 at j = 1447: u = 3 + 1447*64 = 92611, B = 53344018, arrivals 148/86. -/
theorem cell5_arrivals :
    iter 148 53344018 = 1 ∧ iter 86 480096161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53344018 ↔ P 480096161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 53344018 = iter 147 480096161 := by
  decide +kernel
/-- Cell 6 at j = 1447: u = 99 + 1447*128 = 185315, B = 106741522, arrivals 114/187. -/
theorem cell6_arrivals :
    iter 114 106741522 = 1 ∧ iter 187 960673697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106741522 ↔ P 960673697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 106741522 ≠ iter k 960673697 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1447: u = 35 + 1447*256 = 370467, B = 213389074, arrivals 215/99. -/
theorem cell7_arrivals :
    iter 215 213389074 = 1 ∧ iter 99 1920501665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213389074 ↔ P 1920501665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 214, value 2. -/
theorem cell7_meet : iter 214 213389074 = iter 214 1920501665 := by
  decide +kernel
/-- Cell 8 at j = 1447: u = 419 + 1447*512 = 741283, B = 426979090, arrivals 86/189. -/
theorem cell8_arrivals :
    iter 86 426979090 = 1 ∧ iter 189 3842811809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426979090 ↔ P 3842811809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 426979090 ≠ iter k 3842811809 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1447: u = 675 + 1447*1024 = 1482403, B = 853864210, arrivals 68/152. -/
theorem cell9_arrivals :
    iter 68 853864210 = 1 ∧ iter 152 7684777889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 853864210 ↔ P 7684777889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 151, value 2. -/
theorem cell9_meet : iter 151 853864210 = iter 151 7684777889 := by
  decide +kernel
/-- Cell 10 at j = 1447: u = 163 + 1447*2048 = 2963619, B = 1707044626, arrivals 102/137. -/
theorem cell10_arrivals :
    iter 102 1707044626 = 1 ∧ iter 137 15363401633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1707044626 ↔ P 15363401633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1707044626 ≠ iter k 15363401633 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1447: u = 1187 + 1447*4096 = 5928099, B = 3414585106, arrivals 238/119. -/
theorem cell11_arrivals :
    iter 238 3414585106 = 1 ∧ iter 119 30731265953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3414585106 ↔ P 30731265953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3414585106 ≠ iter k 30731265953 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1447: u = 7331 + 1447*8192 = 11861155, B = 6832025362, arrivals 193/193. -/
theorem cell12_arrivals :
    iter 193 6832025362 = 1 ∧ iter 193 61488228257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6832025362 ↔ P 61488228257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 51, value 2570699. -/
theorem cell12_meet : iter 51 6832025362 = iter 51 61488228257 := by
  decide +kernel
/-- Cell 13 at j = 1447: u = 3235 + 1447*16384 = 23710883, B = 13657468690, arrivals 156/156. -/
theorem cell13_arrivals :
    iter 156 13657468690 = 1 ∧ iter 156 122917218209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13657468690 ↔ P 122917218209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 36, value 25665617. -/
theorem cell13_meet : iter 36 13657468690 = iter 36 122917218209 := by
  decide +kernel
/-- Cell 14 at j = 1447: u = 11427 + 1447*32768 = 47426723, B = 27317792530, arrivals 195/203. -/
theorem cell14_arrivals :
    iter 195 27317792530 = 1 ∧ iter 203 245860132769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27317792530 ↔ P 245860132769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 202, value 2. -/
theorem cell14_meet : iter 202 27317792530 = iter 202 245860132769 := by
  decide +kernel
/-- Cell 16 at j = 1447: u = 27811 + 1447*131072 = 189688995, B = 109260861202, arrivals 140/140. -/
theorem cell16_arrivals :
    iter 140 109260861202 = 1 ∧ iter 140 983347750817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109260861202 ↔ P 983347750817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 162233696. -/
theorem cell16_meet : iter 30 109260861202 = iter 30 983347750817 := by
  decide +kernel
/-- Cell 17 at j = 1447: u = 224419 + 1447*262144 = 379546787, B = 218618949394, arrivals 206/217. -/
theorem cell17_arrivals :
    iter 206 218618949394 = 1 ∧ iter 217 1967570544545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 218618949394 ↔ P 1967570544545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 218618949394 ≠ iter k 1967570544545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1447: u = 93347 + 1447*524288 = 758738083, B = 437033135890, arrivals 199/161. -/
theorem cell18_arrivals :
    iter 199 437033135890 = 1 ∧ iter 161 3933298223009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 437033135890 ↔ P 3933298223009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 437033135890 = iter 198 3933298223009 := by
  decide +kernel
/-- Cell 28 at j = 1447: u = 409824419 + 1447*452984832 = 655878876323, B = 377786232762130, arrivals 231/223. -/
theorem cell28_arrivals :
    iter 231 377786232762130 = 1 ∧ iter 223 3400076094859169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377786232762130 ↔ P 3400076094859169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 230, value 2. -/
theorem cell28_meet : iter 230 377786232762130 = iter 230 3400076094859169 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1447: [1, 6, 8, 10, 11, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3334546 ≠ iter k 30010913 ∧
    iter k 106741522 ≠ iter k 960673697 ∧
    iter k 426979090 ≠ iter k 3842811809 ∧
    iter k 1707044626 ≠ iter k 15363401633 ∧
    iter k 3414585106 ≠ iter k 30731265953 ∧
    iter k 218618949394 ≠ iter k 1967570544545 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1447
