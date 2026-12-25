set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2508.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2508, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2508 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2508.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2508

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










/-- Cell 0 at j = 2508: u = 0 + 2508*2 = 5016, B = 2889298, arrivals 82/104. -/
theorem cell0_arrivals :
    iter 82 2889298 = 1 ∧ iter 104 26003681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2889298 ↔ P 26003681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 2889298 = iter 103 26003681 := by
  decide +kernel
/-- Cell 1 at j = 2508: u = 1 + 2508*4 = 10033, B = 5779090, arrivals 140/132. -/
theorem cell1_arrivals :
    iter 140 5779090 = 1 ∧ iter 132 52011809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5779090 ↔ P 52011809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5779090 = iter 139 52011809 := by
  decide +kernel
/-- Cell 2 at j = 2508: u = 7 + 2508*8 = 20071, B = 11560978, arrivals 84/244. -/
theorem cell2_arrivals :
    iter 84 11560978 = 1 ∧ iter 244 104048801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11560978 ↔ P 104048801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 243, value 2. -/
theorem cell2_meet : iter 243 11560978 = iter 243 104048801 := by
  decide +kernel
/-- Cell 3 at j = 2508: u = 11 + 2508*16 = 40139, B = 23120146, arrivals 104/123. -/
theorem cell3_arrivals :
    iter 104 23120146 = 1 ∧ iter 123 208081313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23120146 ↔ P 208081313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23120146 ≠ iter k 208081313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2508: u = 19 + 2508*32 = 80275, B = 46238482, arrivals 143/70. -/
theorem cell4_arrivals :
    iter 143 46238482 = 1 ∧ iter 70 416146337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46238482 ↔ P 416146337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 46238482 ≠ iter k 416146337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2508: u = 3 + 2508*64 = 160515, B = 92456722, arrivals 71/87. -/
theorem cell5_arrivals :
    iter 71 92456722 = 1 ∧ iter 87 832110497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92456722 ↔ P 832110497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 86, value 2. -/
theorem cell5_meet : iter 86 92456722 = iter 86 832110497 := by
  decide +kernel
/-- Cell 6 at j = 2508: u = 99 + 2508*128 = 321123, B = 184966930, arrivals 183/183. -/
theorem cell6_arrivals :
    iter 183 184966930 = 1 ∧ iter 183 1664702369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184966930 ↔ P 1664702369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 1464770. -/
theorem cell6_meet : iter 26 184966930 = iter 26 1664702369 := by
  decide +kernel
/-- Cell 7 at j = 2508: u = 35 + 2508*256 = 642083, B = 369839890, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 369839890 = 1 ∧ iter 146 3328559009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 369839890 ↔ P 3328559009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37025750. -/
theorem cell7_meet : iter 16 369839890 = iter 16 3328559009 := by
  decide +kernel
/-- Cell 8 at j = 2508: u = 419 + 2508*512 = 1284515, B = 739880722, arrivals 185/109. -/
theorem cell8_arrivals :
    iter 185 739880722 = 1 ∧ iter 109 6658926497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739880722 ↔ P 6658926497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 739880722 = iter 184 6658926497 := by
  decide +kernel
/-- Cell 9 at j = 2508: u = 675 + 2508*1024 = 2568867, B = 1479667474, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1479667474 = 1 ∧ iter 186 13317007265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1479667474 ↔ P 13317007265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 17576426. -/
theorem cell9_meet : iter 27 1479667474 = iter 27 13317007265 := by
  decide +kernel
/-- Cell 10 at j = 2508: u = 163 + 2508*2048 = 5136547, B = 2958651154, arrivals 76/225. -/
theorem cell10_arrivals :
    iter 76 2958651154 = 1 ∧ iter 225 26627860385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2958651154 ↔ P 26627860385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2958651154 ≠ iter k 26627860385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2508: u = 1187 + 2508*4096 = 10273955, B = 5917798162, arrivals 188/142. -/
theorem cell11_arrivals :
    iter 188 5917798162 = 1 ∧ iter 142 53260183457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5917798162 ↔ P 53260183457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 187, value 2. -/
theorem cell11_meet : iter 187 5917798162 = iter 187 53260183457 := by
  decide +kernel
/-- Cell 12 at j = 2508: u = 7331 + 2508*8192 = 20552867, B = 11838451474, arrivals 132/189. -/
theorem cell12_arrivals :
    iter 132 11838451474 = 1 ∧ iter 189 106546063265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11838451474 ↔ P 106546063265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11838451474 ≠ iter k 106546063265 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2508: u = 3235 + 2508*16384 = 41094307, B = 23670320914, arrivals 171/133. -/
theorem cell13_arrivals :
    iter 171 23670320914 = 1 ∧ iter 133 213032888225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23670320914 ↔ P 213032888225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 170, value 2. -/
theorem cell13_meet : iter 170 23670320914 = iter 170 213032888225 := by
  decide +kernel
/-- Cell 14 at j = 2508: u = 11427 + 2508*32768 = 82193571, B = 47343496978, arrivals 118/118. -/
theorem cell14_arrivals :
    iter 118 47343496978 = 1 ∧ iter 118 426091472801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47343496978 ↔ P 426091472801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 1504757. -/
theorem cell14_meet : iter 72 47343496978 = iter 72 426091472801 := by
  decide +kernel
/-- Cell 16 at j = 2508: u = 27811 + 2508*131072 = 328756387, B = 189363678994, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 189363678994 = 1 ∧ iter 136 1704273110945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189363678994 ↔ P 1704273110945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 109, value 629. -/
theorem cell16_meet : iter 109 189363678994 = iter 109 1704273110945 := by
  decide +kernel
/-- Cell 17 at j = 2508: u = 224419 + 2508*262144 = 657681571, B = 378824584978, arrivals 137/259. -/
theorem cell17_arrivals :
    iter 137 378824584978 = 1 ∧ iter 259 3409421264801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378824584978 ↔ P 3409421264801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 258, value 2. -/
theorem cell17_meet : iter 258 378824584978 = iter 258 3409421264801 := by
  decide +kernel
/-- Cell 18 at j = 2508: u = 93347 + 2508*524288 = 1315007651, B = 757444407058, arrivals 279/222. -/
theorem cell18_arrivals :
    iter 279 757444407058 = 1 ∧ iter 222 6816999663521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757444407058 ↔ P 6816999663521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 757444407058 ≠ iter k 6816999663521 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2508: u = 409824419 + 2508*452984832 = 1136495783075, B = 654621571051282, arrivals 265/265. -/
theorem cell28_arrivals :
    iter 265 654621571051282 = 1 ∧ iter 265 5891594139461537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654621571051282 ↔ P 5891594139461537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 168, value 6986. -/
theorem cell28_meet : iter 168 654621571051282 = iter 168 5891594139461537 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2508: [3, 4, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23120146 ≠ iter k 208081313 ∧
    iter k 46238482 ≠ iter k 416146337 ∧
    iter k 2958651154 ≠ iter k 26627860385 ∧
    iter k 11838451474 ≠ iter k 106546063265 ∧
    iter k 757444407058 ≠ iter k 6816999663521 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2508
