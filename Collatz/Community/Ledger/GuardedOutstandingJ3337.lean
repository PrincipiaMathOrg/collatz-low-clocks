set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3337.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3337, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3337 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3337.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3337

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










/-- Cell 0 at j = 3337: u = 0 + 3337*2 = 6674, B = 3844306, arrivals 160/76. -/
theorem cell0_arrivals :
    iter 160 3844306 = 1 ∧ iter 76 34598753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3844306 ↔ P 34598753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3844306 = iter 159 34598753 := by
  decide +kernel
/-- Cell 1 at j = 3337: u = 1 + 3337*4 = 13349, B = 7689106, arrivals 69/77. -/
theorem cell1_arrivals :
    iter 69 7689106 = 1 ∧ iter 77 69201953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7689106 ↔ P 69201953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 7689106 = iter 76 69201953 := by
  decide +kernel
/-- Cell 2 at j = 3337: u = 7 + 3337*8 = 26703, B = 15381010, arrivals 227/124. -/
theorem cell2_arrivals :
    iter 227 15381010 = 1 ∧ iter 124 138429089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15381010 ↔ P 138429089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15381010 ≠ iter k 138429089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3337: u = 11 + 3337*16 = 53403, B = 30760210, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 30760210 = 1 ∧ iter 106 276841889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30760210 ↔ P 276841889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 32, value 24972077. -/
theorem cell3_meet : iter 32 30760210 = iter 32 276841889 := by
  decide +kernel
/-- Cell 4 at j = 3337: u = 19 + 3337*32 = 106803, B = 61518610, arrivals 172/140. -/
theorem cell4_arrivals :
    iter 172 61518610 = 1 ∧ iter 140 553667489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61518610 ↔ P 553667489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 61518610 = iter 171 553667489 := by
  decide +kernel
/-- Cell 5 at j = 3337: u = 3 + 3337*64 = 213571, B = 123016978, arrivals 89/89. -/
theorem cell5_arrivals :
    iter 89 123016978 = 1 ∧ iter 89 1107152801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123016978 ↔ P 1107152801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 20782556. -/
theorem cell5_meet : iter 20 123016978 = iter 20 1107152801 := by
  decide +kernel
/-- Cell 6 at j = 3337: u = 99 + 3337*128 = 427235, B = 246087442, arrivals 142/128. -/
theorem cell6_arrivals :
    iter 142 246087442 = 1 ∧ iter 128 2214786977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246087442 ↔ P 2214786977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 141, value 2. -/
theorem cell6_meet : iter 141 246087442 = iter 141 2214786977 := by
  decide +kernel
/-- Cell 7 at j = 3337: u = 35 + 3337*256 = 854307, B = 492080914, arrivals 143/143. -/
theorem cell7_arrivals :
    iter 143 492080914 = 1 ∧ iter 143 4428728225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492080914 ↔ P 4428728225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 73895483. -/
theorem cell7_meet : iter 17 492080914 = iter 17 4428728225 := by
  decide +kernel
/-- Cell 8 at j = 3337: u = 419 + 3337*512 = 1708963, B = 984362770, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 984362770 = 1 ∧ iter 160 8859264929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984362770 ↔ P 8859264929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 55432928. -/
theorem cell8_meet : iter 20 984362770 = iter 20 8859264929 := by
  decide +kernel
/-- Cell 9 at j = 3337: u = 675 + 3337*1024 = 3417763, B = 1968631570, arrivals 77/77. -/
theorem cell9_arrivals :
    iter 77 1968631570 = 1 ∧ iter 77 17717684129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1968631570 ↔ P 17717684129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 55430282. -/
theorem cell9_meet : iter 21 1968631570 = iter 21 17717684129 := by
  decide +kernel
/-- Cell 10 at j = 3337: u = 163 + 3337*2048 = 6834339, B = 3936579346, arrivals 135/113. -/
theorem cell10_arrivals :
    iter 135 3936579346 = 1 ∧ iter 113 35429214113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3936579346 ↔ P 35429214113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 134, value 2. -/
theorem cell10_meet : iter 134 3936579346 = iter 134 35429214113 := by
  decide +kernel
/-- Cell 11 at j = 3337: u = 1187 + 3337*4096 = 13669539, B = 7873654546, arrivals 147/236. -/
theorem cell11_arrivals :
    iter 147 7873654546 = 1 ∧ iter 236 70862890913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7873654546 ↔ P 70862890913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7873654546 ≠ iter k 70862890913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3337: u = 7331 + 3337*8192 = 27344035, B = 15750164242, arrivals 180/180. -/
theorem cell12_arrivals :
    iter 180 15750164242 = 1 ∧ iter 180 141751478177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15750164242 ↔ P 141751478177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 10000703. -/
theorem cell12_meet : iter 55 15750164242 = iter 55 141751478177 := by
  decide +kernel
/-- Cell 13 at j = 3337: u = 3235 + 3337*16384 = 54676643, B = 31493746450, arrivals 165/238. -/
theorem cell13_arrivals :
    iter 165 31493746450 = 1 ∧ iter 238 283443718049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31493746450 ↔ P 283443718049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31493746450 ≠ iter k 283443718049 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3337: u = 11427 + 3337*32768 = 109358243, B = 62990348050, arrivals 109/155. -/
theorem cell14_arrivals :
    iter 109 62990348050 = 1 ∧ iter 155 566913132449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62990348050 ↔ P 566913132449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 62990348050 = iter 154 566913132449 := by
  decide +kernel
/-- Cell 16 at j = 3337: u = 27811 + 3337*131072 = 437415075, B = 251951083282, arrivals 176/241. -/
theorem cell16_arrivals :
    iter 176 251951083282 = 1 ∧ iter 241 2267559749537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251951083282 ↔ P 2267559749537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 251951083282 ≠ iter k 2267559749537 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3337: u = 224419 + 3337*262144 = 874998947, B = 503999393554, arrivals 139/169. -/
theorem cell17_arrivals :
    iter 139 503999393554 = 1 ∧ iter 169 4535994541985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503999393554 ↔ P 4535994541985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 168, value 2. -/
theorem cell17_meet : iter 168 503999393554 = iter 168 4535994541985 := by
  decide +kernel
/-- Cell 18 at j = 3337: u = 93347 + 3337*524288 = 1749642403, B = 1007794024210, arrivals 243/243. -/
theorem cell18_arrivals :
    iter 243 1007794024210 = 1 ∧ iter 243 9070146217889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007794024210 ↔ P 9070146217889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 48, value 37452287. -/
theorem cell18_meet : iter 48 1007794024210 = iter 48 9070146217889 := by
  decide +kernel
/-- Cell 28 at j = 3337: u = 409824419 + 3337*452984832 = 1512020208803, B = 870923640270610, arrivals 286/259. -/
theorem cell28_arrivals :
    iter 286 870923640270610 = 1 ∧ iter 259 7838312762435489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 870923640270610 ↔ P 7838312762435489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 870923640270610 ≠ iter k 7838312762435489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3337: [2, 11, 13, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 15381010 ≠ iter k 138429089 ∧
    iter k 7873654546 ≠ iter k 70862890913 ∧
    iter k 31493746450 ≠ iter k 283443718049 ∧
    iter k 251951083282 ≠ iter k 2267559749537 ∧
    iter k 870923640270610 ≠ iter k 7838312762435489 :=
  ⟨cell2_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3337
