set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3908.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3908, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3908 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3908.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3908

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










/-- Cell 0 at j = 3908: u = 0 + 3908*2 = 7816, B = 4502098, arrivals 100/92. -/
theorem cell0_arrivals :
    iter 100 4502098 = 1 ∧ iter 92 40518881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4502098 ↔ P 40518881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 4502098 = iter 99 40518881 := by
  decide +kernel
/-- Cell 1 at j = 3908: u = 1 + 3908*4 = 15633, B = 9004690, arrivals 93/131. -/
theorem cell1_arrivals :
    iter 93 9004690 = 1 ∧ iter 131 81042209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9004690 ↔ P 81042209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 130, value 2. -/
theorem cell1_meet : iter 130 9004690 = iter 130 81042209 := by
  decide +kernel
/-- Cell 2 at j = 3908: u = 7 + 3908*8 = 31271, B = 18012178, arrivals 110/78. -/
theorem cell2_arrivals :
    iter 110 18012178 = 1 ∧ iter 78 162109601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18012178 ↔ P 162109601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 18012178 = iter 109 162109601 := by
  decide +kernel
/-- Cell 3 at j = 3908: u = 11 + 3908*16 = 62539, B = 36022546, arrivals 195/195. -/
theorem cell3_arrivals :
    iter 195 36022546 = 1 ∧ iter 195 324202913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36022546 ↔ P 324202913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 4626524. -/
theorem cell3_meet : iter 41 36022546 = iter 41 324202913 := by
  decide +kernel
/-- Cell 4 at j = 3908: u = 19 + 3908*32 = 125075, B = 72043282, arrivals 69/104. -/
theorem cell4_arrivals :
    iter 69 72043282 = 1 ∧ iter 104 648389537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72043282 ↔ P 648389537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72043282 ≠ iter k 648389537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3908: u = 3 + 3908*64 = 250115, B = 144066322, arrivals 86/105. -/
theorem cell5_arrivals :
    iter 86 144066322 = 1 ∧ iter 105 1296596897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144066322 ↔ P 1296596897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 144066322 ≠ iter k 1296596897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3908: u = 99 + 3908*128 = 500323, B = 288186130, arrivals 198/114. -/
theorem cell6_arrivals :
    iter 198 288186130 = 1 ∧ iter 114 2593675169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288186130 ↔ P 2593675169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 197, value 2. -/
theorem cell6_meet : iter 197 288186130 = iter 197 2593675169 := by
  decide +kernel
/-- Cell 7 at j = 3908: u = 35 + 3908*256 = 1000483, B = 576278290, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 576278290 = 1 ∧ iter 145 5186504609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576278290 ↔ P 5186504609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57692900. -/
theorem cell7_meet : iter 16 576278290 = iter 16 5186504609 := by
  decide +kernel
/-- Cell 8 at j = 3908: u = 419 + 3908*512 = 2001315, B = 1152757522, arrivals 238/70. -/
theorem cell8_arrivals :
    iter 238 1152757522 = 1 ∧ iter 70 10374817697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1152757522 ↔ P 10374817697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 237, value 2. -/
theorem cell8_meet : iter 237 1152757522 = iter 237 10374817697 := by
  decide +kernel
/-- Cell 9 at j = 3908: u = 675 + 3908*1024 = 4002467, B = 2305421074, arrivals 169/201. -/
theorem cell9_arrivals :
    iter 169 2305421074 = 1 ∧ iter 201 20748789665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2305421074 ↔ P 20748789665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2305421074 = iter 200 20748789665 := by
  decide +kernel
/-- Cell 10 at j = 3908: u = 163 + 3908*2048 = 8003747, B = 4610158354, arrivals 102/137. -/
theorem cell10_arrivals :
    iter 102 4610158354 = 1 ∧ iter 137 41491425185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4610158354 ↔ P 41491425185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4610158354 ≠ iter k 41491425185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3908: u = 1187 + 3908*4096 = 16008355, B = 9220812562, arrivals 268/268. -/
theorem cell11_arrivals :
    iter 268 9220812562 = 1 ∧ iter 268 82987313057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9220812562 ↔ P 82987313057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 219061280. -/
theorem cell11_meet : iter 26 9220812562 = iter 26 82987313057 := by
  decide +kernel
/-- Cell 12 at j = 3908: u = 7331 + 3908*8192 = 32021667, B = 18444480274, arrivals 88/204. -/
theorem cell12_arrivals :
    iter 88 18444480274 = 1 ∧ iter 204 166000322465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18444480274 ↔ P 166000322465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 18444480274 = iter 203 166000322465 := by
  decide +kernel
/-- Cell 13 at j = 3908: u = 3235 + 3908*16384 = 64031907, B = 36882378514, arrivals 208/143. -/
theorem cell13_arrivals :
    iter 208 36882378514 = 1 ∧ iter 143 331941406625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36882378514 ↔ P 331941406625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36882378514 ≠ iter k 331941406625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3908: u = 11427 + 3908*32768 = 128068771, B = 73767612178, arrivals 206/198. -/
theorem cell14_arrivals :
    iter 206 73767612178 = 1 ∧ iter 198 663908509601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73767612178 ↔ P 663908509601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 73767612178 = iter 205 663908509601 := by
  decide +kernel
/-- Cell 16 at j = 3908: u = 27811 + 3908*131072 = 512257187, B = 295060139794, arrivals 192/162. -/
theorem cell16_arrivals :
    iter 192 295060139794 = 1 ∧ iter 162 2655541258145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295060139794 ↔ P 2655541258145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 295060139794 = iter 191 2655541258145 := by
  decide +kernel
/-- Cell 17 at j = 3908: u = 224419 + 3908*262144 = 1024683171, B = 590217506578, arrivals 109/147. -/
theorem cell17_arrivals :
    iter 109 590217506578 = 1 ∧ iter 147 5311957559201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590217506578 ↔ P 5311957559201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 146, value 2. -/
theorem cell17_meet : iter 146 590217506578 = iter 146 5311957559201 := by
  decide +kernel
/-- Cell 18 at j = 3908: u = 93347 + 3908*524288 = 2049010851, B = 1180230250258, arrivals 148/148. -/
theorem cell18_arrivals :
    iter 148 1180230250258 = 1 ∧ iter 148 10622072252321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1180230250258 ↔ P 10622072252321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 118556993. -/
theorem cell18_meet : iter 64 1180230250258 = iter 64 10622072252321 := by
  decide +kernel
/-- Cell 28 at j = 3908: u = 409824419 + 3908*452984832 = 1770674547875, B = 1019908539576082, arrivals 183/215. -/
theorem cell28_arrivals :
    iter 183 1019908539576082 = 1 ∧ iter 215 9179176856184737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019908539576082 ↔ P 9179176856184737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 214, value 2. -/
theorem cell28_meet : iter 214 1019908539576082 = iter 214 9179176856184737 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3908: [4, 5, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 72043282 ≠ iter k 648389537 ∧
    iter k 144066322 ≠ iter k 1296596897 ∧
    iter k 4610158354 ≠ iter k 41491425185 ∧
    iter k 36882378514 ≠ iter k 331941406625 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3908
