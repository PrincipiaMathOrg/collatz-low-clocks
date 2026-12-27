set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2534.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2534, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2534 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2534.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2534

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










/-- Cell 0 at j = 2534: u = 0 + 2534*2 = 5068, B = 2919250, arrivals 150/131. -/
theorem cell0_arrivals :
    iter 150 2919250 = 1 ∧ iter 131 26273249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2919250 ↔ P 26273249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2919250 ≠ iter k 26273249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2534: u = 1 + 2534*4 = 10137, B = 5838994, arrivals 116/116. -/
theorem cell1_arrivals :
    iter 116 5838994 = 1 ∧ iter 116 52550945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5838994 ↔ P 52550945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 30071. -/
theorem cell1_meet : iter 71 5838994 = iter 71 52550945 := by
  decide +kernel
/-- Cell 2 at j = 2534: u = 7 + 2534*8 = 20279, B = 11680786, arrivals 76/117. -/
theorem cell2_arrivals :
    iter 76 11680786 = 1 ∧ iter 117 105127073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11680786 ↔ P 105127073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11680786 ≠ iter k 105127073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2534: u = 11 + 2534*16 = 40555, B = 23359762, arrivals 142/77. -/
theorem cell3_arrivals :
    iter 142 23359762 = 1 ∧ iter 77 210237857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23359762 ↔ P 210237857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23359762 ≠ iter k 210237857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2534: u = 19 + 2534*32 = 81107, B = 46717714, arrivals 208/116. -/
theorem cell4_arrivals :
    iter 208 46717714 = 1 ∧ iter 116 420459425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46717714 ↔ P 420459425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 46717714 = iter 207 420459425 := by
  decide +kernel
/-- Cell 5 at j = 2534: u = 3 + 2534*64 = 162179, B = 93415186, arrivals 144/144. -/
theorem cell5_arrivals :
    iter 144 93415186 = 1 ∧ iter 144 840736673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93415186 ↔ P 840736673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 5260538. -/
theorem cell5_meet : iter 20 93415186 = iter 20 840736673 := by
  decide +kernel
/-- Cell 6 at j = 2534: u = 99 + 2534*128 = 324451, B = 186883858, arrivals 210/137. -/
theorem cell6_arrivals :
    iter 210 186883858 = 1 ∧ iter 137 1681954721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186883858 ↔ P 1681954721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 186883858 ≠ iter k 1681954721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2534: u = 35 + 2534*256 = 648739, B = 373673746, arrivals 165/119. -/
theorem cell7_arrivals :
    iter 165 373673746 = 1 ∧ iter 119 3363063713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373673746 ↔ P 3363063713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 373673746 = iter 164 3363063713 := by
  decide +kernel
/-- Cell 8 at j = 2534: u = 419 + 2534*512 = 1297827, B = 747548434, arrivals 212/82. -/
theorem cell8_arrivals :
    iter 212 747548434 = 1 ∧ iter 82 6727935905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 747548434 ↔ P 6727935905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 211, value 2. -/
theorem cell8_meet : iter 211 747548434 = iter 211 6727935905 := by
  decide +kernel
/-- Cell 9 at j = 2534: u = 675 + 2534*1024 = 2595491, B = 1495002898, arrivals 140/140. -/
theorem cell9_arrivals :
    iter 140 1495002898 = 1 ∧ iter 140 13455026081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1495002898 ↔ P 13455026081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 101, value 425. -/
theorem cell9_meet : iter 101 1495002898 = iter 101 13455026081 := by
  decide +kernel
/-- Cell 10 at j = 2534: u = 163 + 2534*2048 = 5189795, B = 2989322002, arrivals 125/214. -/
theorem cell10_arrivals :
    iter 125 2989322002 = 1 ∧ iter 214 26903898017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2989322002 ↔ P 26903898017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2989322002 ≠ iter k 26903898017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2534: u = 1187 + 2534*4096 = 10380451, B = 5979139858, arrivals 126/215. -/
theorem cell11_arrivals :
    iter 126 5979139858 = 1 ∧ iter 215 53812258721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5979139858 ↔ P 53812258721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5979139858 ≠ iter k 53812258721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2534: u = 7331 + 2534*8192 = 20765859, B = 11961134866, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 11961134866 = 1 ∧ iter 132 107650213793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11961134866 ↔ P 107650213793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 2848061. -/
theorem cell12_meet : iter 58 11961134866 = iter 58 107650213793 := by
  decide +kernel
/-- Cell 13 at j = 2534: u = 3235 + 2534*16384 = 41520291, B = 23915687698, arrivals 128/198. -/
theorem cell13_arrivals :
    iter 128 23915687698 = 1 ∧ iter 198 215241189281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23915687698 ↔ P 215241189281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 197, value 2. -/
theorem cell13_meet : iter 197 23915687698 = iter 197 215241189281 := by
  decide +kernel
/-- Cell 14 at j = 2534: u = 11427 + 2534*32768 = 83045539, B = 47834230546, arrivals 199/218. -/
theorem cell14_arrivals :
    iter 199 47834230546 = 1 ∧ iter 218 430508074913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47834230546 ↔ P 430508074913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47834230546 ≠ iter k 430508074913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2534: u = 27811 + 2534*131072 = 332164259, B = 191326613266, arrivals 155/166. -/
theorem cell16_arrivals :
    iter 155 191326613266 = 1 ∧ iter 166 1721939519393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191326613266 ↔ P 1721939519393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 191326613266 ≠ iter k 1721939519393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2534: u = 224419 + 2534*262144 = 664497315, B = 382750453522, arrivals 221/305. -/
theorem cell17_arrivals :
    iter 221 382750453522 = 1 ∧ iter 305 3444754081697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382750453522 ↔ P 3444754081697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 304, value 2. -/
theorem cell17_meet : iter 304 382750453522 = iter 304 3444754081697 := by
  decide +kernel
/-- Cell 18 at j = 2534: u = 93347 + 2534*524288 = 1328639139, B = 765296144146, arrivals 176/133. -/
theorem cell18_arrivals :
    iter 176 765296144146 = 1 ∧ iter 133 6887665297313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765296144146 ↔ P 6887665297313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 765296144146 ≠ iter k 6887665297313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2534: u = 409824419 + 2534*452984832 = 1148273388707, B = 661405471895314, arrivals 208/292. -/
theorem cell28_arrivals :
    iter 208 661405471895314 = 1 ∧ iter 292 5952649247057825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 661405471895314 ↔ P 5952649247057825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 661405471895314 = iter 291 5952649247057825 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2534: [0, 2, 3, 6, 10, 11, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2919250 ≠ iter k 26273249 ∧
    iter k 11680786 ≠ iter k 105127073 ∧
    iter k 23359762 ≠ iter k 210237857 ∧
    iter k 186883858 ≠ iter k 1681954721 ∧
    iter k 2989322002 ≠ iter k 26903898017 ∧
    iter k 5979139858 ≠ iter k 53812258721 ∧
    iter k 47834230546 ≠ iter k 430508074913 ∧
    iter k 191326613266 ≠ iter k 1721939519393 ∧
    iter k 765296144146 ≠ iter k 6887665297313 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2534
