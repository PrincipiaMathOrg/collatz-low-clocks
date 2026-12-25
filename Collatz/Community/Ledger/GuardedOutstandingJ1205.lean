set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1205.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1205, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1205 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1205.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1205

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










/-- Cell 0 at j = 1205: u = 0 + 1205*2 = 2410, B = 1388242, arrivals 92/106. -/
theorem cell0_arrivals :
    iter 92 1388242 = 1 ∧ iter 106 12494177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1388242 ↔ P 12494177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1388242 = iter 105 12494177 := by
  decide +kernel
/-- Cell 1 at j = 1205: u = 1 + 1205*4 = 4821, B = 2776978, arrivals 215/215. -/
theorem cell1_arrivals :
    iter 215 2776978 = 1 ∧ iter 215 24992801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2776978 ↔ P 24992801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 35, value 845417. -/
theorem cell1_meet : iter 35 2776978 = iter 35 24992801 := by
  decide +kernel
/-- Cell 2 at j = 1205: u = 7 + 1205*8 = 9647, B = 5556754, arrivals 94/140. -/
theorem cell2_arrivals :
    iter 94 5556754 = 1 ∧ iter 140 50010785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5556754 ↔ P 50010785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 5556754 = iter 139 50010785 := by
  decide +kernel
/-- Cell 3 at j = 1205: u = 11 + 1205*16 = 19291, B = 11111698, arrivals 125/76. -/
theorem cell3_arrivals :
    iter 125 11111698 = 1 ∧ iter 76 100005281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11111698 ↔ P 100005281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11111698 ≠ iter k 100005281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1205: u = 19 + 1205*32 = 38579, B = 22221586, arrivals 77/180. -/
theorem cell4_arrivals :
    iter 77 22221586 = 1 ∧ iter 180 199994273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22221586 ↔ P 199994273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22221586 ≠ iter k 199994273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1205: u = 3 + 1205*64 = 77123, B = 44422930, arrivals 173/111. -/
theorem cell5_arrivals :
    iter 173 44422930 = 1 ∧ iter 111 399806369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44422930 ↔ P 399806369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 172, value 2. -/
theorem cell5_meet : iter 172 44422930 = iter 172 399806369 := by
  decide +kernel
/-- Cell 6 at j = 1205: u = 99 + 1205*128 = 154339, B = 88899346, arrivals 144/79. -/
theorem cell6_arrivals :
    iter 144 88899346 = 1 ∧ iter 79 800094113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88899346 ↔ P 800094113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 88899346 ≠ iter k 800094113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1205: u = 35 + 1205*256 = 308515, B = 177704722, arrivals 129/99. -/
theorem cell7_arrivals :
    iter 129 177704722 = 1 ∧ iter 99 1599342497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177704722 ↔ P 1599342497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 128, value 2. -/
theorem cell7_meet : iter 128 177704722 = iter 128 1599342497 := by
  decide +kernel
/-- Cell 8 at j = 1205: u = 419 + 1205*512 = 617379, B = 355610386, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 355610386 = 1 ∧ iter 157 3200493473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355610386 ↔ P 3200493473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 25, value 50689982. -/
theorem cell8_meet : iter 25 355610386 = iter 25 3200493473 := by
  decide +kernel
/-- Cell 9 at j = 1205: u = 675 + 1205*1024 = 1234595, B = 711126802, arrivals 82/82. -/
theorem cell9_arrivals :
    iter 82 711126802 = 1 ∧ iter 82 6400141217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711126802 ↔ P 6400141217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 22525904. -/
theorem cell9_meet : iter 24 711126802 = iter 24 6400141217 := by
  decide +kernel
/-- Cell 10 at j = 1205: u = 163 + 1205*2048 = 2468003, B = 1421569810, arrivals 178/148. -/
theorem cell10_arrivals :
    iter 178 1421569810 = 1 ∧ iter 148 12794128289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1421569810 ↔ P 12794128289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 1421569810 = iter 177 12794128289 := by
  decide +kernel
/-- Cell 11 at j = 1205: u = 1187 + 1205*4096 = 4936867, B = 2843635474, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 2843635474 = 1 ∧ iter 149 25592719265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2843635474 ↔ P 25592719265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 171003656. -/
theorem cell11_meet : iter 31 2843635474 = iter 31 25592719265 := by
  decide +kernel
/-- Cell 12 at j = 1205: u = 7331 + 1205*8192 = 9878691, B = 5690126098, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 5690126098 = 1 ∧ iter 118 51211134881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5690126098 ↔ P 51211134881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 85, value 144848. -/
theorem cell12_meet : iter 85 5690126098 = iter 85 51211134881 := by
  decide +kernel
/-- Cell 13 at j = 1205: u = 3235 + 1205*16384 = 19745955, B = 11373670162, arrivals 86/105. -/
theorem cell13_arrivals :
    iter 86 11373670162 = 1 ∧ iter 105 102363031457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11373670162 ↔ P 102363031457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11373670162 ≠ iter k 102363031457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1205: u = 11427 + 1205*32768 = 39496867, B = 22750195474, arrivals 106/152. -/
theorem cell14_arrivals :
    iter 106 22750195474 = 1 ∧ iter 152 204751759265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22750195474 ↔ P 204751759265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 151, value 2. -/
theorem cell14_meet : iter 151 22750195474 = iter 151 204751759265 := by
  decide +kernel
/-- Cell 16 at j = 1205: u = 27811 + 1205*131072 = 157969571, B = 90990472978, arrivals 127/184. -/
theorem cell16_arrivals :
    iter 127 90990472978 = 1 ∧ iter 184 818914256801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90990472978 ↔ P 818914256801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 90990472978 ≠ iter k 818914256801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1205: u = 224419 + 1205*262144 = 316107939, B = 182078172946, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 182078172946 = 1 ∧ iter 139 1638703556513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182078172946 ↔ P 1638703556513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 86, value 28613. -/
theorem cell17_meet : iter 86 182078172946 = iter 86 1638703556513 := by
  decide +kernel
/-- Cell 18 at j = 1205: u = 93347 + 1205*524288 = 631860387, B = 363951582994, arrivals 140/316. -/
theorem cell18_arrivals :
    iter 140 363951582994 = 1 ∧ iter 316 3275564246945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363951582994 ↔ P 3275564246945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 315, value 2. -/
theorem cell18_meet : iter 315 363951582994 = iter 315 3275564246945 := by
  decide +kernel
/-- Cell 28 at j = 1205: u = 409824419 + 1205*452984832 = 546256546979, B = 314643771059986, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 314643771059986 = 1 ∧ iter 199 2831793939539873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314643771059986 ↔ P 2831793939539873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 24637088477. -/
theorem cell28_meet : iter 39 314643771059986 = iter 39 2831793939539873 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1205: [3, 4, 6, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11111698 ≠ iter k 100005281 ∧
    iter k 22221586 ≠ iter k 199994273 ∧
    iter k 88899346 ≠ iter k 800094113 ∧
    iter k 11373670162 ≠ iter k 102363031457 ∧
    iter k 90990472978 ≠ iter k 818914256801 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1205
