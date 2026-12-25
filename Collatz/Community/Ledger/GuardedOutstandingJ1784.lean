set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1784.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1784, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1784 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1784.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1784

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










/-- Cell 0 at j = 1784: u = 0 + 1784*2 = 3568, B = 2055250, arrivals 110/75. -/
theorem cell0_arrivals :
    iter 110 2055250 = 1 ∧ iter 75 18497249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2055250 ↔ P 18497249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2055250 ≠ iter k 18497249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1784: u = 1 + 1784*4 = 7137, B = 4110994, arrivals 130/76. -/
theorem cell1_arrivals :
    iter 130 4110994 = 1 ∧ iter 76 36998945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4110994 ↔ P 36998945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 129, value 2. -/
theorem cell1_meet : iter 129 4110994 = iter 129 36998945 := by
  decide +kernel
/-- Cell 2 at j = 1784: u = 7 + 1784*8 = 14279, B = 8224786, arrivals 66/150. -/
theorem cell2_arrivals :
    iter 66 8224786 = 1 ∧ iter 150 74023073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8224786 ↔ P 74023073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 149, value 2. -/
theorem cell2_meet : iter 149 8224786 = iter 149 74023073 := by
  decide +kernel
/-- Cell 3 at j = 1784: u = 11 + 1784*16 = 28555, B = 16447762, arrivals 143/113. -/
theorem cell3_arrivals :
    iter 143 16447762 = 1 ∧ iter 113 148029857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16447762 ↔ P 148029857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 16447762 = iter 142 148029857 := by
  decide +kernel
/-- Cell 4 at j = 1784: u = 19 + 1784*32 = 57107, B = 32893714, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 32893714 = 1 ∧ iter 98 296043425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32893714 ↔ P 296043425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 41, value 52157. -/
theorem cell4_meet : iter 41 32893714 = iter 41 296043425 := by
  decide +kernel
/-- Cell 5 at j = 1784: u = 3 + 1784*64 = 114179, B = 65767186, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 65767186 = 1 ∧ iter 96 591904673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65767186 ↔ P 591904673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 156422. -/
theorem cell5_meet : iter 42 65767186 = iter 42 591904673 := by
  decide +kernel
/-- Cell 6 at j = 1784: u = 99 + 1784*128 = 228451, B = 131587858, arrivals 100/173. -/
theorem cell6_arrivals :
    iter 100 131587858 = 1 ∧ iter 173 1184290721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131587858 ↔ P 1184290721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 131587858 ≠ iter k 1184290721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1784: u = 35 + 1784*256 = 456739, B = 263081746, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 263081746 = 1 ∧ iter 128 2367735713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263081746 ↔ P 2367735713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26337881. -/
theorem cell7_meet : iter 16 263081746 = iter 16 2367735713 := by
  decide +kernel
/-- Cell 8 at j = 1784: u = 419 + 1784*512 = 913827, B = 526364434, arrivals 83/83. -/
theorem cell8_arrivals :
    iter 83 526364434 = 1 ∧ iter 83 4737279905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526364434 ↔ P 4737279905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 39521909. -/
theorem cell8_meet : iter 18 526364434 = iter 18 4737279905 := by
  decide +kernel
/-- Cell 9 at j = 1784: u = 675 + 1784*1024 = 1827491, B = 1052634898, arrivals 119/119. -/
theorem cell9_arrivals :
    iter 119 1052634898 = 1 ∧ iter 119 9473714081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052634898 ↔ P 9473714081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 48, value 1056206. -/
theorem cell9_meet : iter 48 1052634898 = iter 48 9473714081 := by
  decide +kernel
/-- Cell 10 at j = 1784: u = 163 + 1784*2048 = 3653795, B = 2104586002, arrivals 85/223. -/
theorem cell10_arrivals :
    iter 85 2104586002 = 1 ∧ iter 223 18941274017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2104586002 ↔ P 18941274017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 222, value 2. -/
theorem cell10_meet : iter 222 2104586002 = iter 222 18941274017 := by
  decide +kernel
/-- Cell 11 at j = 1784: u = 1187 + 1784*4096 = 7308451, B = 4209667858, arrivals 121/186. -/
theorem cell11_arrivals :
    iter 121 4209667858 = 1 ∧ iter 186 37887010721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4209667858 ↔ P 37887010721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4209667858 ≠ iter k 37887010721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1784: u = 7331 + 1784*8192 = 14621859, B = 8422190866, arrivals 168/136. -/
theorem cell12_arrivals :
    iter 168 8422190866 = 1 ∧ iter 136 75799717793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8422190866 ↔ P 75799717793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 167, value 2. -/
theorem cell12_meet : iter 167 8422190866 = iter 167 75799717793 := by
  decide +kernel
/-- Cell 13 at j = 1784: u = 3235 + 1784*16384 = 29232291, B = 16837799698, arrivals 134/234. -/
theorem cell13_arrivals :
    iter 134 16837799698 = 1 ∧ iter 234 151540197281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16837799698 ↔ P 151540197281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 233, value 2. -/
theorem cell13_meet : iter 233 16837799698 = iter 233 151540197281 := by
  decide +kernel
/-- Cell 14 at j = 1784: u = 11427 + 1784*32768 = 58469539, B = 33678454546, arrivals 138/227. -/
theorem cell14_arrivals :
    iter 138 33678454546 = 1 ∧ iter 227 303106090913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33678454546 ↔ P 303106090913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33678454546 ≠ iter k 303106090913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1784: u = 27811 + 1784*131072 = 233860259, B = 134703509266, arrivals 126/156. -/
theorem cell16_arrivals :
    iter 126 134703509266 = 1 ∧ iter 156 1212331583393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134703509266 ↔ P 1212331583393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 155, value 2. -/
theorem cell16_meet : iter 155 134703509266 = iter 155 1212331583393 := by
  decide +kernel
/-- Cell 17 at j = 1784: u = 224419 + 1784*262144 = 467889315, B = 269504245522, arrivals 111/238. -/
theorem cell17_arrivals :
    iter 111 269504245522 = 1 ∧ iter 238 2425538209697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269504245522 ↔ P 2425538209697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 269504245522 ≠ iter k 2425538209697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1784: u = 93347 + 1784*524288 = 935423139, B = 538803728146, arrivals 109/269. -/
theorem cell18_arrivals :
    iter 109 538803728146 = 1 ∧ iter 269 4849233553313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538803728146 ↔ P 4849233553313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 268, value 2. -/
theorem cell18_meet : iter 268 538803728146 = iter 268 4849233553313 := by
  decide +kernel
/-- Cell 28 at j = 1784: u = 409824419 + 1784*452984832 = 808534764707, B = 465716024471314, arrivals 236/236. -/
theorem cell28_arrivals :
    iter 236 465716024471314 = 1 ∧ iter 236 4191444220241825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 465716024471314 ↔ P 4191444220241825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 131, value 65270. -/
theorem cell28_meet : iter 131 465716024471314 = iter 131 4191444220241825 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1784: [0, 6, 11, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2055250 ≠ iter k 18497249 ∧
    iter k 131587858 ≠ iter k 1184290721 ∧
    iter k 4209667858 ≠ iter k 37887010721 ∧
    iter k 33678454546 ≠ iter k 303106090913 ∧
    iter k 269504245522 ≠ iter k 2425538209697 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1784
