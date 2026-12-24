set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2429.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2429, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2429 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2429.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2429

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










/-- Cell 0 at j = 2429: u = 0 + 2429*2 = 4858, B = 2798290, arrivals 74/123. -/
theorem cell0_arrivals :
    iter 74 2798290 = 1 ∧ iter 123 25184609 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2798290 ↔ P 25184609 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2798290 ≠ iter k 25184609 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2429: u = 1 + 2429*4 = 9717, B = 5597074, arrivals 48/235. -/
theorem cell1_arrivals :
    iter 48 5597074 = 1 ∧ iter 235 50373665 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5597074 ↔ P 50373665 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5597074 ≠ iter k 50373665 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2429: u = 7 + 2429*8 = 19439, B = 11196946, arrivals 122/106. -/
theorem cell2_arrivals :
    iter 122 11196946 = 1 ∧ iter 106 100772513 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11196946 ↔ P 100772513 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11196946 = iter 121 100772513 := by
  decide +kernel
/-- Cell 3 at j = 2429: u = 11 + 2429*16 = 38875, B = 22392082, arrivals 107/107. -/
theorem cell3_arrivals :
    iter 107 22392082 = 1 ∧ iter 107 201528737 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22392082 ↔ P 201528737 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 1418600. -/
theorem cell3_meet : iter 23 22392082 = iter 23 201528737 := by
  decide +kernel
/-- Cell 4 at j = 2429: u = 19 + 2429*32 = 77747, B = 44782354, arrivals 181/97. -/
theorem cell4_arrivals :
    iter 181 44782354 = 1 ∧ iter 97 403041185 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44782354 ↔ P 403041185 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 180, value 2. -/
theorem cell4_meet : iter 180 44782354 = iter 180 403041185 := by
  decide +kernel
/-- Cell 5 at j = 2429: u = 3 + 2429*64 = 155459, B = 89544466, arrivals 98/98. -/
theorem cell5_arrivals :
    iter 98 89544466 = 1 ∧ iter 98 805900193 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89544466 ↔ P 805900193 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 808634. -/
theorem cell5_meet : iter 48 89544466 = iter 48 805900193 := by
  decide +kernel
/-- Cell 6 at j = 2429: u = 99 + 2429*128 = 311011, B = 179142418, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 179142418 = 1 ∧ iter 110 1612281761 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179142418 ↔ P 1612281761 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 17023736. -/
theorem cell6_meet : iter 24 179142418 = iter 24 1612281761 := by
  decide +kernel
/-- Cell 7 at j = 2429: u = 35 + 2429*256 = 621859, B = 358190866, arrivals 184/165. -/
theorem cell7_arrivals :
    iter 184 358190866 = 1 ∧ iter 165 3223717793 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358190866 ↔ P 3223717793 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 358190866 ≠ iter k 3223717793 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2429: u = 419 + 2429*512 = 1244067, B = 716582674, arrivals 185/101. -/
theorem cell8_arrivals :
    iter 185 716582674 = 1 ∧ iter 101 6449244065 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716582674 ↔ P 6449244065 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 716582674 = iter 184 6449244065 := by
  decide +kernel
/-- Cell 9 at j = 2429: u = 675 + 2429*1024 = 2487971, B = 1433071378, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1433071378 = 1 ∧ iter 132 12897642401 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1433071378 ↔ P 12897642401 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 1595900. -/
theorem cell9_meet : iter 32 1433071378 = iter 32 12897642401 := by
  decide +kernel
/-- Cell 10 at j = 2429: u = 163 + 2429*2048 = 4974755, B = 2865458962, arrivals 103/252. -/
theorem cell10_arrivals :
    iter 103 2865458962 = 1 ∧ iter 252 25789130657 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2865458962 ↔ P 25789130657 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2865458962 ≠ iter k 25789130657 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2429: u = 1187 + 2429*4096 = 9950371, B = 5731413778, arrivals 169/169. -/
theorem cell11_arrivals :
    iter 169 5731413778 = 1 ∧ iter 169 51582724001 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5731413778 ↔ P 51582724001 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 153183050. -/
theorem cell11_meet : iter 29 5731413778 = iter 29 51582724001 := by
  decide +kernel
/-- Cell 12 at j = 2429: u = 7331 + 2429*8192 = 19905699, B = 11465682706, arrivals 132/254. -/
theorem cell12_arrivals :
    iter 132 11465682706 = 1 ∧ iter 254 103191144353 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11465682706 ↔ P 103191144353 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 253, value 2. -/
theorem cell12_meet : iter 253 11465682706 = iter 253 103191144353 := by
  decide +kernel
/-- Cell 13 at j = 2429: u = 3235 + 2429*16384 = 39799971, B = 22924783378, arrivals 106/209. -/
theorem cell13_arrivals :
    iter 106 22924783378 = 1 ∧ iter 209 206323050401 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22924783378 ↔ P 206323050401 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22924783378 ≠ iter k 206323050401 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2429: u = 11427 + 2429*32768 = 79604899, B = 45852421906, arrivals 256/126. -/
theorem cell14_arrivals :
    iter 256 45852421906 = 1 ∧ iter 126 412671797153 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45852421906 ↔ P 412671797153 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 255, value 2. -/
theorem cell14_meet : iter 255 45852421906 = iter 255 412671797153 := by
  decide +kernel
/-- Cell 16 at j = 2429: u = 27811 + 2429*131072 = 318401699, B = 183399378706, arrivals 250/139. -/
theorem cell16_arrivals :
    iter 250 183399378706 = 1 ∧ iter 139 1650594408353 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183399378706 ↔ P 1650594408353 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 183399378706 ≠ iter k 1650594408353 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2429: u = 224419 + 2429*262144 = 636972195, B = 366895984402, arrivals 194/213. -/
theorem cell17_arrivals :
    iter 194 366895984402 = 1 ∧ iter 213 3302063859617 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366895984402 ↔ P 3302063859617 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 366895984402 ≠ iter k 3302063859617 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2429: u = 93347 + 2429*524288 = 1273588899, B = 733587205906, arrivals 176/252. -/
theorem cell18_arrivals :
    iter 176 733587205906 = 1 ∧ iter 252 6602284853153 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733587205906 ↔ P 6602284853153 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 251, value 2. -/
theorem cell18_meet : iter 251 733587205906 = iter 251 6602284853153 := by
  decide +kernel
/-- Cell 28 at j = 2429: u = 409824419 + 2429*452984832 = 1100709981347, B = 634008949255954, arrivals 211/211. -/
theorem cell28_arrivals :
    iter 211 634008949255954 = 1 ∧ iter 211 5706080543303585 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 634008949255954 ↔ P 5706080543303585 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 114, value 5325311. -/
theorem cell28_meet : iter 114 634008949255954 = iter 114 5706080543303585 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2429: [0, 1, 7, 10, 13, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2798290 ≠ iter k 25184609 ∧
    iter k 5597074 ≠ iter k 50373665 ∧
    iter k 358190866 ≠ iter k 3223717793 ∧
    iter k 2865458962 ≠ iter k 25789130657 ∧
    iter k 22924783378 ≠ iter k 206323050401 ∧
    iter k 183399378706 ≠ iter k 1650594408353 ∧
    iter k 366895984402 ≠ iter k 3302063859617 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2429
