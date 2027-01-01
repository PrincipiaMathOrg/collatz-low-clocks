set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 848.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 848, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 848 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 848.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ848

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










/-- Cell 0 at j = 848: u = 0 + 848*2 = 1696, B = 976978, arrivals 82/101. -/
theorem cell0_arrivals :
    iter 82 976978 = 1 ∧ iter 101 8792801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 976978 ↔ P 8792801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 976978 ≠ iter k 8792801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 848: u = 1 + 848*4 = 3393, B = 1954450, arrivals 140/140. -/
theorem cell1_arrivals :
    iter 140 1954450 = 1 ∧ iter 140 17590049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1954450 ↔ P 17590049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 71, value 125. -/
theorem cell1_meet : iter 71 1954450 = iter 71 17590049 := by
  decide +kernel
/-- Cell 2 at j = 848: u = 7 + 848*8 = 6791, B = 3911698, arrivals 122/130. -/
theorem cell2_arrivals :
    iter 122 3911698 = 1 ∧ iter 130 35205281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3911698 ↔ P 35205281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 3911698 = iter 129 35205281 := by
  decide +kernel
/-- Cell 3 at j = 848: u = 11 + 848*16 = 13579, B = 7821586, arrivals 104/123. -/
theorem cell3_arrivals :
    iter 104 7821586 = 1 ∧ iter 123 70394273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7821586 ↔ P 70394273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7821586 ≠ iter k 70394273 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 848: u = 19 + 848*32 = 27155, B = 15641362, arrivals 132/132. -/
theorem cell4_arrivals :
    iter 132 15641362 = 1 ∧ iter 132 140772257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15641362 ↔ P 140772257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 167408. -/
theorem cell4_meet : iter 43 15641362 = iter 43 140772257 := by
  decide +kernel
/-- Cell 5 at j = 848: u = 3 + 848*64 = 54275, B = 31262482, arrivals 106/87. -/
theorem cell5_arrivals :
    iter 106 31262482 = 1 ∧ iter 87 281362337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31262482 ↔ P 281362337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 31262482 ≠ iter k 281362337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 848: u = 99 + 848*128 = 108643, B = 62578450, arrivals 145/210. -/
theorem cell6_arrivals :
    iter 145 62578450 = 1 ∧ iter 210 563206049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62578450 ↔ P 563206049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 62578450 ≠ iter k 563206049 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 848: u = 35 + 848*256 = 217123, B = 125062930, arrivals 154/154. -/
theorem cell7_arrivals :
    iter 154 125062930 = 1 ∧ iter 154 1125566369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125062930 ↔ P 1125566369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 12520415. -/
theorem cell7_meet : iter 16 125062930 = iter 16 1125566369 := by
  decide +kernel
/-- Cell 8 at j = 848: u = 419 + 848*512 = 434595, B = 250326802, arrivals 166/166. -/
theorem cell8_arrivals :
    iter 166 250326802 = 1 ∧ iter 166 2252941217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250326802 ↔ P 2252941217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 18795710. -/
theorem cell8_meet : iter 18 250326802 = iter 18 2252941217 := by
  decide +kernel
/-- Cell 9 at j = 848: u = 675 + 848*1024 = 869027, B = 500559634, arrivals 213/213. -/
theorem cell9_arrivals :
    iter 213 500559634 = 1 ∧ iter 213 4505036705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500559634 ↔ P 4505036705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 8729. -/
theorem cell9_meet : iter 122 500559634 = iter 122 4505036705 := by
  decide +kernel
/-- Cell 10 at j = 848: u = 163 + 848*2048 = 1736867, B = 1000435474, arrivals 149/111. -/
theorem cell10_arrivals :
    iter 149 1000435474 = 1 ∧ iter 111 9003919265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000435474 ↔ P 9003919265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 148, value 2. -/
theorem cell10_meet : iter 148 1000435474 = iter 148 9003919265 := by
  decide +kernel
/-- Cell 11 at j = 848: u = 1187 + 848*4096 = 3474595, B = 2001366802, arrivals 150/196. -/
theorem cell11_arrivals :
    iter 150 2001366802 = 1 ∧ iter 196 18012301217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2001366802 ↔ P 18012301217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 195, value 2. -/
theorem cell11_meet : iter 195 2001366802 = iter 195 18012301217 := by
  decide +kernel
/-- Cell 12 at j = 848: u = 7331 + 848*8192 = 6954147, B = 4005588754, arrivals 170/159. -/
theorem cell12_arrivals :
    iter 170 4005588754 = 1 ∧ iter 159 36050298785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4005588754 ↔ P 36050298785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4005588754 ≠ iter k 36050298785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 848: u = 3235 + 848*16384 = 13896867, B = 8004595474, arrivals 236/114. -/
theorem cell13_arrivals :
    iter 236 8004595474 = 1 ∧ iter 114 72041359265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8004595474 ↔ P 72041359265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 235, value 2. -/
theorem cell13_meet : iter 235 8004595474 = iter 235 72041359265 := by
  decide +kernel
/-- Cell 14 at j = 848: u = 11427 + 848*32768 = 27798691, B = 16012046098, arrivals 145/161. -/
theorem cell14_arrivals :
    iter 145 16012046098 = 1 ∧ iter 161 144108414881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16012046098 ↔ P 144108414881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 160, value 2. -/
theorem cell14_meet : iter 160 16012046098 = iter 160 144108414881 := by
  decide +kernel
/-- Cell 16 at j = 848: u = 27811 + 848*131072 = 111176867, B = 64037875474, arrivals 228/228. -/
theorem cell16_arrivals :
    iter 228 64037875474 = 1 ∧ iter 228 576340879265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64037875474 ↔ P 576340879265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 106, value 3717839. -/
theorem cell16_meet : iter 106 64037875474 = iter 106 576340879265 := by
  decide +kernel
/-- Cell 17 at j = 848: u = 224419 + 848*262144 = 222522531, B = 128172977938, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 128172977938 = 1 ∧ iter 175 1153556801441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128172977938 ↔ P 1153556801441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 21434609. -/
theorem cell17_meet : iter 49 128172977938 = iter 49 1153556801441 := by
  decide +kernel
/-- Cell 18 at j = 848: u = 93347 + 848*524288 = 444689571, B = 256141192978, arrivals 119/119. -/
theorem cell18_arrivals :
    iter 119 256141192978 = 1 ∧ iter 119 2305270736801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256141192978 ↔ P 2305270736801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 62, value 3811853. -/
theorem cell18_meet : iter 62 256141192978 = iter 62 2305270736801 := by
  decide +kernel
/-- Cell 28 at j = 848: u = 409824419 + 848*452984832 = 384540961955, B = 221495594086162, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 221495594086162 = 1 ∧ iter 170 1993460346775457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221495594086162 ↔ P 1993460346775457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 98776332056. -/
theorem cell28_meet : iter 46 221495594086162 = iter 46 1993460346775457 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 848: [0, 3, 5, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 976978 ≠ iter k 8792801 ∧
    iter k 7821586 ≠ iter k 70394273 ∧
    iter k 31262482 ≠ iter k 281362337 ∧
    iter k 62578450 ≠ iter k 563206049 ∧
    iter k 4005588754 ≠ iter k 36050298785 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ848
