set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3738.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3738, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3738 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3738.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3738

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










/-- Cell 0 at j = 3738: u = 0 + 3738*2 = 7476, B = 4306258, arrivals 73/157. -/
theorem cell0_arrivals :
    iter 73 4306258 = 1 ∧ iter 157 38756321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4306258 ↔ P 38756321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 156, value 2. -/
theorem cell0_meet : iter 156 4306258 = iter 156 38756321 := by
  decide +kernel
/-- Cell 1 at j = 3738: u = 1 + 3738*4 = 14953, B = 8613010, arrivals 158/158. -/
theorem cell1_arrivals :
    iter 158 8613010 = 1 ∧ iter 158 77517089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8613010 ↔ P 77517089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 21, value 727544. -/
theorem cell1_meet : iter 21 8613010 = iter 21 77517089 := by
  decide +kernel
/-- Cell 2 at j = 3738: u = 7 + 3738*8 = 29911, B = 17228818, arrivals 56/159. -/
theorem cell2_arrivals :
    iter 56 17228818 = 1 ∧ iter 159 155059361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17228818 ↔ P 155059361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17228818 ≠ iter k 155059361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3738: u = 11 + 3738*16 = 59819, B = 34455826, arrivals 141/122. -/
theorem cell3_arrivals :
    iter 141 34455826 = 1 ∧ iter 122 310102433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34455826 ↔ P 310102433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34455826 ≠ iter k 310102433 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3738: u = 19 + 3738*32 = 119635, B = 68909842, arrivals 115/123. -/
theorem cell4_arrivals :
    iter 115 68909842 = 1 ∧ iter 123 620188577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68909842 ↔ P 620188577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 122, value 2. -/
theorem cell4_meet : iter 122 68909842 = iter 122 620188577 := by
  decide +kernel
/-- Cell 5 at j = 3738: u = 3 + 3738*64 = 239235, B = 137799442, arrivals 162/200. -/
theorem cell5_arrivals :
    iter 162 137799442 = 1 ∧ iter 200 1240194977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137799442 ↔ P 1240194977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 137799442 = iter 199 1240194977 := by
  decide +kernel
/-- Cell 6 at j = 3738: u = 99 + 3738*128 = 478563, B = 275652370, arrivals 117/174. -/
theorem cell6_arrivals :
    iter 117 275652370 = 1 ∧ iter 174 2480871329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275652370 ↔ P 2480871329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 275652370 ≠ iter k 2480871329 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3738: u = 35 + 3738*256 = 956963, B = 551210770, arrivals 202/210. -/
theorem cell7_arrivals :
    iter 202 551210770 = 1 ∧ iter 210 4960896929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 551210770 ↔ P 4960896929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 551210770 = iter 209 4960896929 := by
  decide +kernel
/-- Cell 8 at j = 3738: u = 419 + 3738*512 = 1914275, B = 1102622482, arrivals 211/176. -/
theorem cell8_arrivals :
    iter 211 1102622482 = 1 ∧ iter 176 9923602337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1102622482 ↔ P 9923602337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1102622482 ≠ iter k 9923602337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3738: u = 675 + 3738*1024 = 3828387, B = 2205150994, arrivals 120/177. -/
theorem cell9_arrivals :
    iter 120 2205150994 = 1 ∧ iter 177 19846358945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2205150994 ↔ P 19846358945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2205150994 ≠ iter k 19846358945 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3738: u = 163 + 3738*2048 = 7655587, B = 4409618194, arrivals 167/270. -/
theorem cell10_arrivals :
    iter 167 4409618194 = 1 ∧ iter 270 39686563745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4409618194 ↔ P 39686563745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4409618194 ≠ iter k 39686563745 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3738: u = 1187 + 3738*4096 = 15312035, B = 8819732242, arrivals 206/252. -/
theorem cell11_arrivals :
    iter 206 8819732242 = 1 ∧ iter 252 79377590177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8819732242 ↔ P 79377590177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 251, value 2. -/
theorem cell11_meet : iter 251 8819732242 = iter 251 79377590177 := by
  decide +kernel
/-- Cell 12 at j = 3738: u = 7331 + 3738*8192 = 30629027, B = 17642319634, arrivals 123/131. -/
theorem cell12_arrivals :
    iter 123 17642319634 = 1 ∧ iter 131 158780876705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17642319634 ↔ P 158780876705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 130, value 2. -/
theorem cell12_meet : iter 130 17642319634 = iter 130 158780876705 := by
  decide +kernel
/-- Cell 13 at j = 3738: u = 3235 + 3738*16384 = 61246627, B = 35278057234, arrivals 170/273. -/
theorem cell13_arrivals :
    iter 170 35278057234 = 1 ∧ iter 273 317502515105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35278057234 ↔ P 317502515105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35278057234 ≠ iter k 317502515105 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3738: u = 11427 + 3738*32768 = 122498211, B = 70558969618, arrivals 182/209. -/
theorem cell14_arrivals :
    iter 182 70558969618 = 1 ∧ iter 209 635030726561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70558969618 ↔ P 635030726561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 70558969618 ≠ iter k 635030726561 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3738: u = 27811 + 3738*131072 = 489974947, B = 282225569554, arrivals 257/211. -/
theorem cell16_arrivals :
    iter 257 282225569554 = 1 ∧ iter 211 2540030125985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282225569554 ↔ P 2540030125985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 256, value 2. -/
theorem cell16_meet : iter 256 282225569554 = iter 256 2540030125985 := by
  decide +kernel
/-- Cell 17 at j = 3738: u = 224419 + 3738*262144 = 980118691, B = 564548366098, arrivals 174/258. -/
theorem cell17_arrivals :
    iter 174 564548366098 = 1 ∧ iter 258 5080935294881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564548366098 ↔ P 5080935294881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 564548366098 = iter 257 5080935294881 := by
  decide +kernel
/-- Cell 18 at j = 3738: u = 93347 + 3738*524288 = 1959881891, B = 1128891969298, arrivals 91/213. -/
theorem cell18_arrivals :
    iter 91 1128891969298 = 1 ∧ iter 213 10160027723681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128891969298 ↔ P 10160027723681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1128891969298 = iter 212 10160027723681 := by
  decide +kernel
/-- Cell 28 at j = 3738: u = 409824419 + 3738*452984832 = 1693667126435, B = 975552264826642, arrivals 134/191. -/
theorem cell28_arrivals :
    iter 134 975552264826642 = 1 ∧ iter 191 8779970383439777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 975552264826642 ↔ P 8779970383439777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 975552264826642 ≠ iter k 8779970383439777 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3738: [2, 3, 6, 8, 9, 10, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17228818 ≠ iter k 155059361 ∧
    iter k 34455826 ≠ iter k 310102433 ∧
    iter k 275652370 ≠ iter k 2480871329 ∧
    iter k 1102622482 ≠ iter k 9923602337 ∧
    iter k 2205150994 ≠ iter k 19846358945 ∧
    iter k 4409618194 ≠ iter k 39686563745 ∧
    iter k 35278057234 ≠ iter k 317502515105 ∧
    iter k 70558969618 ≠ iter k 635030726561 ∧
    iter k 975552264826642 ≠ iter k 8779970383439777 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3738
