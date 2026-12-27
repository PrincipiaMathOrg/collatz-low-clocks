set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1801.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1801, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1801 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1801.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1801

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










/-- Cell 0 at j = 1801: u = 0 + 1801*2 = 3602, B = 2074834, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 2074834 = 1 ∧ iter 129 18673505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2074834 ↔ P 18673505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 31, value 41591. -/
theorem cell0_meet : iter 31 2074834 = iter 31 18673505 := by
  decide +kernel
/-- Cell 1 at j = 1801: u = 1 + 1801*4 = 7205, B = 4150162, arrivals 92/92. -/
theorem cell1_arrivals :
    iter 92 4150162 = 1 ∧ iter 92 37351457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4150162 ↔ P 37351457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 66629. -/
theorem cell1_meet : iter 44 4150162 = iter 44 37351457 := by
  decide +kernel
/-- Cell 2 at j = 1801: u = 7 + 1801*8 = 14415, B = 8303122, arrivals 150/131. -/
theorem cell2_arrivals :
    iter 150 8303122 = 1 ∧ iter 131 74728097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8303122 ↔ P 74728097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8303122 ≠ iter k 74728097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1801: u = 11 + 1801*16 = 28827, B = 16604434, arrivals 140/132. -/
theorem cell3_arrivals :
    iter 140 16604434 = 1 ∧ iter 132 149439905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16604434 ↔ P 149439905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 139, value 2. -/
theorem cell3_meet : iter 139 16604434 = iter 139 149439905 := by
  decide +kernel
/-- Cell 4 at j = 1801: u = 19 + 1801*32 = 57651, B = 33207058, arrivals 114/133. -/
theorem cell4_arrivals :
    iter 114 33207058 = 1 ∧ iter 133 298863521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33207058 ↔ P 298863521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33207058 ≠ iter k 298863521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1801: u = 3 + 1801*64 = 115267, B = 66393874, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 66393874 = 1 ∧ iter 96 597544865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66393874 ↔ P 597544865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 11216618. -/
theorem cell5_meet : iter 20 66393874 = iter 20 597544865 := by
  decide +kernel
/-- Cell 6 at j = 1801: u = 99 + 1801*128 = 230627, B = 132841234, arrivals 111/97. -/
theorem cell6_arrivals :
    iter 111 132841234 = 1 ∧ iter 97 1195571105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132841234 ↔ P 1195571105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 110, value 2. -/
theorem cell6_meet : iter 110 132841234 = iter 110 1195571105 := by
  decide +kernel
/-- Cell 7 at j = 1801: u = 35 + 1801*256 = 461091, B = 265588498, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 265588498 = 1 ∧ iter 174 2390296481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265588498 ↔ P 2390296481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 39883259. -/
theorem cell7_meet : iter 17 265588498 = iter 17 2390296481 := by
  decide +kernel
/-- Cell 8 at j = 1801: u = 419 + 1801*512 = 922531, B = 531377938, arrivals 286/286. -/
theorem cell8_arrivals :
    iter 286 531377938 = 1 ∧ iter 286 4782401441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531377938 ↔ P 4782401441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 29923760. -/
theorem cell8_meet : iter 20 531377938 = iter 20 4782401441 := by
  decide +kernel
/-- Cell 9 at j = 1801: u = 675 + 1801*1024 = 1844899, B = 1062661906, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 1062661906 = 1 ∧ iter 146 9563957153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062661906 ↔ P 9563957153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 29921114. -/
theorem cell9_meet : iter 21 1062661906 = iter 21 9563957153 := by
  decide +kernel
/-- Cell 10 at j = 1801: u = 163 + 1801*2048 = 3688611, B = 2124640018, arrivals 147/196. -/
theorem cell10_arrivals :
    iter 147 2124640018 = 1 ∧ iter 196 19121760161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2124640018 ↔ P 19121760161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2124640018 ≠ iter k 19121760161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1801: u = 1187 + 1801*4096 = 7378083, B = 4249775890, arrivals 186/148. -/
theorem cell11_arrivals :
    iter 186 4249775890 = 1 ∧ iter 148 38247983009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4249775890 ↔ P 38247983009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4249775890 = iter 185 38247983009 := by
  decide +kernel
/-- Cell 12 at j = 1801: u = 7331 + 1801*8192 = 14761123, B = 8502406930, arrivals 95/198. -/
theorem cell12_arrivals :
    iter 95 8502406930 = 1 ∧ iter 198 76521662369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8502406930 ↔ P 76521662369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8502406930 ≠ iter k 76521662369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1801: u = 3235 + 1801*16384 = 29510819, B = 16998231826, arrivals 188/104. -/
theorem cell13_arrivals :
    iter 188 16998231826 = 1 ∧ iter 104 152984086433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16998231826 ↔ P 152984086433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 187, value 2. -/
theorem cell13_meet : iter 187 16998231826 = iter 187 152984086433 := by
  decide +kernel
/-- Cell 14 at j = 1801: u = 11427 + 1801*32768 = 59026595, B = 33999318802, arrivals 189/135. -/
theorem cell14_arrivals :
    iter 189 33999318802 = 1 ∧ iter 135 305993869217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33999318802 ↔ P 305993869217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 33999318802 = iter 188 305993869217 := by
  decide +kernel
/-- Cell 16 at j = 1801: u = 27811 + 1801*131072 = 236088483, B = 135986966290, arrivals 210/153. -/
theorem cell16_arrivals :
    iter 210 135986966290 = 1 ∧ iter 153 1223882696609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135986966290 ↔ P 1223882696609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 135986966290 ≠ iter k 1223882696609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1801: u = 224419 + 1801*262144 = 472345763, B = 272071159570, arrivals 184/138. -/
theorem cell17_arrivals :
    iter 184 272071159570 = 1 ∧ iter 138 2448640436129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272071159570 ↔ P 2448640436129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 272071159570 = iter 183 2448640436129 := by
  decide +kernel
/-- Cell 18 at j = 1801: u = 93347 + 1801*524288 = 944336035, B = 543937556242, arrivals 212/212. -/
theorem cell18_arrivals :
    iter 212 543937556242 = 1 ∧ iter 212 4895438006177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543937556242 ↔ P 4895438006177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 74, value 4322099. -/
theorem cell18_meet : iter 74 543937556242 = iter 74 4895438006177 := by
  decide +kernel
/-- Cell 28 at j = 1801: u = 409824419 + 1801*452984832 = 816235506851, B = 470151651946258, arrivals 144/144. -/
theorem cell28_arrivals :
    iter 144 470151651946258 = 1 ∧ iter 144 4231364867516321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470151651946258 ↔ P 4231364867516321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 11648051030. -/
theorem cell28_meet : iter 47 470151651946258 = iter 47 4231364867516321 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1801: [2, 4, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8303122 ≠ iter k 74728097 ∧
    iter k 33207058 ≠ iter k 298863521 ∧
    iter k 2124640018 ≠ iter k 19121760161 ∧
    iter k 8502406930 ≠ iter k 76521662369 ∧
    iter k 135986966290 ≠ iter k 1223882696609 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1801
