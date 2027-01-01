set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3712.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3712, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3712 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3712.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3712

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










/-- Cell 0 at j = 3712: u = 0 + 3712*2 = 7424, B = 4276306, arrivals 195/119. -/
theorem cell0_arrivals :
    iter 195 4276306 = 1 ∧ iter 119 38486753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4276306 ↔ P 38486753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 194, value 2. -/
theorem cell0_meet : iter 194 4276306 = iter 194 38486753 := by
  decide +kernel
/-- Cell 1 at j = 3712: u = 1 + 3712*4 = 14849, B = 8553106, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 8553106 = 1 ∧ iter 120 76977953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8553106 ↔ P 76977953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 48, value 77240. -/
theorem cell1_meet : iter 48 8553106 = iter 48 76977953 := by
  decide +kernel
/-- Cell 2 at j = 3712: u = 7 + 3712*8 = 29703, B = 17109010, arrivals 121/159. -/
theorem cell2_arrivals :
    iter 121 17109010 = 1 ∧ iter 159 153981089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17109010 ↔ P 153981089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17109010 = iter 158 153981089 := by
  decide +kernel
/-- Cell 3 at j = 3712: u = 11 + 3712*16 = 59403, B = 34216210, arrivals 103/141. -/
theorem cell3_arrivals :
    iter 103 34216210 = 1 ∧ iter 141 307945889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34216210 ↔ P 307945889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 34216210 = iter 140 307945889 := by
  decide +kernel
/-- Cell 4 at j = 3712: u = 19 + 3712*32 = 118803, B = 68430610, arrivals 123/61. -/
theorem cell4_arrivals :
    iter 123 68430610 = 1 ∧ iter 61 615875489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68430610 ↔ P 615875489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 68430610 = iter 122 615875489 := by
  decide +kernel
/-- Cell 5 at j = 3712: u = 3 + 3712*64 = 237571, B = 136840978, arrivals 189/162. -/
theorem cell5_arrivals :
    iter 189 136840978 = 1 ∧ iter 162 1231568801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136840978 ↔ P 1231568801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136840978 ≠ iter k 1231568801 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3712: u = 99 + 3712*128 = 475235, B = 273735442, arrivals 106/144. -/
theorem cell6_arrivals :
    iter 106 273735442 = 1 ∧ iter 144 2463618977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273735442 ↔ P 2463618977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 273735442 = iter 143 2463618977 := by
  decide +kernel
/-- Cell 7 at j = 3712: u = 35 + 3712*256 = 950307, B = 547376914, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 547376914 = 1 ∧ iter 107 4926392225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547376914 ↔ P 4926392225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54799499. -/
theorem cell7_meet : iter 16 547376914 = iter 16 4926392225 := by
  decide +kernel
/-- Cell 8 at j = 3712: u = 419 + 3712*512 = 1900963, B = 1094954770, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1094954770 = 1 ∧ iter 127 9854592929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1094954770 ↔ P 9854592929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 82214336. -/
theorem cell8_meet : iter 18 1094954770 = iter 18 9854592929 := by
  decide +kernel
/-- Cell 9 at j = 3712: u = 675 + 3712*1024 = 3801763, B = 2189815570, arrivals 204/77. -/
theorem cell9_arrivals :
    iter 204 2189815570 = 1 ∧ iter 77 19708340129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2189815570 ↔ P 19708340129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2189815570 ≠ iter k 19708340129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3712: u = 163 + 3712*2048 = 7602339, B = 4378947346, arrivals 129/205. -/
theorem cell10_arrivals :
    iter 129 4378947346 = 1 ∧ iter 205 39410526113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4378947346 ↔ P 39410526113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4378947346 = iter 204 39410526113 := by
  decide +kernel
/-- Cell 11 at j = 3712: u = 1187 + 3712*4096 = 15205539, B = 8758390546, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8758390546 = 1 ∧ iter 149 78825514913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8758390546 ↔ P 78825514913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 67, value 8907995. -/
theorem cell11_meet : iter 67 8758390546 = iter 67 78825514913 := by
  decide +kernel
/-- Cell 12 at j = 3712: u = 7331 + 3712*8192 = 30416035, B = 17519636242, arrivals 169/253. -/
theorem cell12_arrivals :
    iter 169 17519636242 = 1 ∧ iter 253 157676726177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17519636242 ↔ P 157676726177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 252, value 2. -/
theorem cell12_meet : iter 252 17519636242 = iter 252 157676726177 := by
  decide +kernel
/-- Cell 13 at j = 3712: u = 3235 + 3712*16384 = 60820643, B = 35032690450, arrivals 181/273. -/
theorem cell13_arrivals :
    iter 181 35032690450 = 1 ∧ iter 273 315294214049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35032690450 ↔ P 315294214049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 272, value 2. -/
theorem cell13_meet : iter 272 35032690450 = iter 272 315294214049 := by
  decide +kernel
/-- Cell 14 at j = 3712: u = 11427 + 3712*32768 = 121646243, B = 70068236050, arrivals 209/209. -/
theorem cell14_arrivals :
    iter 209 70068236050 = 1 ∧ iter 209 630614124449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70068236050 ↔ P 630614124449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 72, value 2227034. -/
theorem cell14_meet : iter 72 70068236050 = iter 72 630614124449 := by
  decide +kernel
/-- Cell 16 at j = 3712: u = 27811 + 3712*131072 = 486567075, B = 280262635282, arrivals 184/184. -/
theorem cell16_arrivals :
    iter 184 280262635282 = 1 ∧ iter 184 2522363717537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280262635282 ↔ P 2522363717537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 10739. -/
theorem cell16_meet : iter 134 280262635282 = iter 134 2522363717537 := by
  decide +kernel
/-- Cell 17 at j = 3712: u = 224419 + 3712*262144 = 973302947, B = 560622497554, arrivals 277/201. -/
theorem cell17_arrivals :
    iter 277 560622497554 = 1 ∧ iter 201 5045602477985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 560622497554 ↔ P 5045602477985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 276, value 2. -/
theorem cell17_meet : iter 276 560622497554 = iter 276 5045602477985 := by
  decide +kernel
/-- Cell 18 at j = 3712: u = 93347 + 3712*524288 = 1946250403, B = 1121040232210, arrivals 102/213. -/
theorem cell18_arrivals :
    iter 102 1121040232210 = 1 ∧ iter 213 10089362089889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121040232210 ↔ P 10089362089889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1121040232210 ≠ iter k 10089362089889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3712: u = 409824419 + 3712*452984832 = 1681889520803, B = 968768363982610, arrivals 180/245. -/
theorem cell28_arrivals :
    iter 180 968768363982610 = 1 ∧ iter 245 8718915275843489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 968768363982610 ↔ P 8718915275843489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 968768363982610 ≠ iter k 8718915275843489 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3712: [5, 9, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 136840978 ≠ iter k 1231568801 ∧
    iter k 2189815570 ≠ iter k 19708340129 ∧
    iter k 1121040232210 ≠ iter k 10089362089889 ∧
    iter k 968768363982610 ≠ iter k 8718915275843489 :=
  ⟨cell5_never_meet k, cell9_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3712
