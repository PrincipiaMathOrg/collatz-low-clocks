set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1684.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1684, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1684 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1684.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1684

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










/-- Cell 0 at j = 1684: u = 0 + 1684*2 = 3368, B = 1940050, arrivals 178/94. -/
theorem cell0_arrivals :
    iter 178 1940050 = 1 ∧ iter 94 17460449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1940050 ↔ P 17460449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 177, value 2. -/
theorem cell0_meet : iter 177 1940050 = iter 177 17460449 := by
  decide +kernel
/-- Cell 1 at j = 1684: u = 1 + 1684*4 = 6737, B = 3880594, arrivals 122/141. -/
theorem cell1_arrivals :
    iter 122 3880594 = 1 ∧ iter 141 34925345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3880594 ↔ P 34925345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3880594 ≠ iter k 34925345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1684: u = 7 + 1684*8 = 13479, B = 7763986, arrivals 118/142. -/
theorem cell2_arrivals :
    iter 118 7763986 = 1 ∧ iter 142 69875873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7763986 ↔ P 69875873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 7763986 = iter 141 69875873 := by
  decide +kernel
/-- Cell 3 at j = 1684: u = 11 + 1684*16 = 26955, B = 15526162, arrivals 208/70. -/
theorem cell3_arrivals :
    iter 208 15526162 = 1 ∧ iter 70 139735457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15526162 ↔ P 139735457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 207, value 2. -/
theorem cell3_meet : iter 207 15526162 = iter 207 139735457 := by
  decide +kernel
/-- Cell 4 at j = 1684: u = 19 + 1684*32 = 53907, B = 31050514, arrivals 60/144. -/
theorem cell4_arrivals :
    iter 60 31050514 = 1 ∧ iter 144 279454625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31050514 ↔ P 279454625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 31050514 = iter 143 279454625 := by
  decide +kernel
/-- Cell 5 at j = 1684: u = 3 + 1684*64 = 107779, B = 62080786, arrivals 183/183. -/
theorem cell5_arrivals :
    iter 183 62080786 = 1 ∧ iter 183 558727073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62080786 ↔ P 558727073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 64, value 1515395. -/
theorem cell5_meet : iter 64 62080786 = iter 64 558727073 := by
  decide +kernel
/-- Cell 6 at j = 1684: u = 99 + 1684*128 = 215651, B = 124215058, arrivals 108/108. -/
theorem cell6_arrivals :
    iter 108 124215058 = 1 ∧ iter 108 1117935521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124215058 ↔ P 1117935521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 38, value 58358. -/
theorem cell6_meet : iter 38 124215058 = iter 38 1117935521 := by
  decide +kernel
/-- Cell 7 at j = 1684: u = 35 + 1684*256 = 431139, B = 248336146, arrivals 185/185. -/
theorem cell7_arrivals :
    iter 185 248336146 = 1 ∧ iter 185 2235025313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248336146 ↔ P 2235025313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24861656. -/
theorem cell7_meet : iter 16 248336146 = iter 16 2235025313 := by
  decide +kernel
/-- Cell 8 at j = 1684: u = 419 + 1684*512 = 862627, B = 496873234, arrivals 194/91. -/
theorem cell8_arrivals :
    iter 194 496873234 = 1 ∧ iter 91 4471859105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496873234 ↔ P 4471859105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 496873234 ≠ iter k 4471859105 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1684: u = 675 + 1684*1024 = 1725091, B = 993652498, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 993652498 = 1 ∧ iter 111 8942872481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993652498 ↔ P 8942872481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 29, value 26557274. -/
theorem cell9_meet : iter 29 993652498 = iter 29 8942872481 := by
  decide +kernel
/-- Cell 10 at j = 1684: u = 163 + 1684*2048 = 3448995, B = 1986621202, arrivals 123/234. -/
theorem cell10_arrivals :
    iter 123 1986621202 = 1 ∧ iter 234 17879590817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1986621202 ↔ P 17879590817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1986621202 ≠ iter k 17879590817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1684: u = 1187 + 1684*4096 = 6898851, B = 3973738258, arrivals 127/105. -/
theorem cell11_arrivals :
    iter 127 3973738258 = 1 ∧ iter 105 35763644321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3973738258 ↔ P 35763644321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 126, value 2. -/
theorem cell11_meet : iter 126 3973738258 = iter 126 35763644321 := by
  decide +kernel
/-- Cell 12 at j = 1684: u = 7331 + 1684*8192 = 13802659, B = 7950331666, arrivals 68/228. -/
theorem cell12_arrivals :
    iter 68 7950331666 = 1 ∧ iter 228 71552984993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7950331666 ↔ P 71552984993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 227, value 2. -/
theorem cell12_meet : iter 227 7950331666 = iter 227 71552984993 := by
  decide +kernel
/-- Cell 13 at j = 1684: u = 3235 + 1684*16384 = 27593891, B = 15894081298, arrivals 237/275. -/
theorem cell13_arrivals :
    iter 237 15894081298 = 1 ∧ iter 275 143046731681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15894081298 ↔ P 143046731681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 274, value 2. -/
theorem cell13_meet : iter 274 15894081298 = iter 274 143046731681 := by
  decide +kernel
/-- Cell 14 at j = 1684: u = 11427 + 1684*32768 = 55192739, B = 31791017746, arrivals 192/257. -/
theorem cell14_arrivals :
    iter 192 31791017746 = 1 ∧ iter 257 286119159713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31791017746 ↔ P 286119159713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31791017746 ≠ iter k 286119159713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1684: u = 27811 + 1684*131072 = 220753059, B = 127153762066, arrivals 194/132. -/
theorem cell16_arrivals :
    iter 194 127153762066 = 1 ∧ iter 132 1144383858593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127153762066 ↔ P 1144383858593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 193, value 2. -/
theorem cell16_meet : iter 193 127153762066 = iter 193 1144383858593 := by
  decide +kernel
/-- Cell 17 at j = 1684: u = 224419 + 1684*262144 = 441674915, B = 254404751122, arrivals 138/157. -/
theorem cell17_arrivals :
    iter 138 254404751122 = 1 ∧ iter 157 2289642760097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254404751122 ↔ P 2289642760097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 254404751122 ≠ iter k 2289642760097 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1684: u = 93347 + 1684*524288 = 882994339, B = 508604739346, arrivals 166/242. -/
theorem cell18_arrivals :
    iter 166 508604739346 = 1 ∧ iter 242 4577442654113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508604739346 ↔ P 4577442654113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 241, value 2. -/
theorem cell18_meet : iter 241 508604739346 = iter 241 4577442654113 := by
  decide +kernel
/-- Cell 28 at j = 1684: u = 409824419 + 1684*452984832 = 763236281507, B = 439624098148114, arrivals 223/220. -/
theorem cell28_arrivals :
    iter 223 439624098148114 = 1 ∧ iter 220 3956616883333025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439624098148114 ↔ P 3956616883333025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 439624098148114 ≠ iter k 3956616883333025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1684: [1, 8, 10, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3880594 ≠ iter k 34925345 ∧
    iter k 496873234 ≠ iter k 4471859105 ∧
    iter k 1986621202 ≠ iter k 17879590817 ∧
    iter k 31791017746 ≠ iter k 286119159713 ∧
    iter k 254404751122 ≠ iter k 2289642760097 ∧
    iter k 439624098148114 ≠ iter k 3956616883333025 :=
  ⟨cell1_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1684
