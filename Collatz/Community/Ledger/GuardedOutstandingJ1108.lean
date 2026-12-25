set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1108.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1108, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1108 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1108.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1108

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










/-- Cell 0 at j = 1108: u = 0 + 1108*2 = 2216, B = 1276498, arrivals 84/103. -/
theorem cell0_arrivals :
    iter 84 1276498 = 1 ∧ iter 103 11488481 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1276498 ↔ P 11488481 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1276498 ≠ iter k 11488481 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1108: u = 1 + 1108*4 = 4433, B = 2553490, arrivals 85/85. -/
theorem cell1_arrivals :
    iter 85 2553490 = 1 ∧ iter 85 22981409 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2553490 ↔ P 22981409 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 36, value 43193. -/
theorem cell1_meet : iter 36 2553490 = iter 36 22981409 := by
  decide +kernel
/-- Cell 2 at j = 1108: u = 7 + 1108*8 = 8871, B = 5109778, arrivals 124/116. -/
theorem cell2_arrivals :
    iter 124 5109778 = 1 ∧ iter 116 45988001 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5109778 ↔ P 45988001 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 5109778 = iter 123 45988001 := by
  decide +kernel
/-- Cell 3 at j = 1108: u = 11 + 1108*16 = 17739, B = 10217746, arrivals 139/87. -/
theorem cell3_arrivals :
    iter 139 10217746 = 1 ∧ iter 87 91959713 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10217746 ↔ P 91959713 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 10217746 = iter 138 91959713 := by
  decide +kernel
/-- Cell 4 at j = 1108: u = 19 + 1108*32 = 35475, B = 20433682, arrivals 88/126. -/
theorem cell4_arrivals :
    iter 88 20433682 = 1 ∧ iter 126 183903137 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20433682 ↔ P 183903137 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 20433682 = iter 125 183903137 := by
  decide +kernel
/-- Cell 5 at j = 1108: u = 3 + 1108*64 = 70915, B = 40847122, arrivals 127/146. -/
theorem cell5_arrivals :
    iter 127 40847122 = 1 ∧ iter 146 367624097 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40847122 ↔ P 367624097 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40847122 ≠ iter k 367624097 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1108: u = 99 + 1108*128 = 141923, B = 81747730, arrivals 120/166. -/
theorem cell6_arrivals :
    iter 120 81747730 = 1 ∧ iter 166 735729569 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81747730 ↔ P 735729569 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 81747730 = iter 165 735729569 := by
  decide +kernel
/-- Cell 7 at j = 1108: u = 35 + 1108*256 = 283683, B = 163401490, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 163401490 = 1 ∧ iter 148 1470613409 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163401490 ↔ P 1470613409 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 16358600. -/
theorem cell7_meet : iter 16 163401490 = iter 16 1470613409 := by
  decide +kernel
/-- Cell 8 at j = 1108: u = 419 + 1108*512 = 567715, B = 327003922, arrivals 95/168. -/
theorem cell8_arrivals :
    iter 95 327003922 = 1 ∧ iter 168 2943035297 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327003922 ↔ P 2943035297 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 327003922 ≠ iter k 2943035297 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1108: u = 675 + 1108*1024 = 1135267, B = 653913874, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 653913874 = 1 ∧ iter 169 5885224865 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 653913874 ↔ P 5885224865 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 66, value 49268. -/
theorem cell9_meet : iter 66 653913874 = iter 66 5885224865 := by
  decide +kernel
/-- Cell 10 at j = 1108: u = 163 + 1108*2048 = 2269347, B = 1307143954, arrivals 86/208. -/
theorem cell10_arrivals :
    iter 86 1307143954 = 1 ∧ iter 208 11764295585 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1307143954 ↔ P 11764295585 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 1307143954 = iter 207 11764295585 := by
  decide +kernel
/-- Cell 11 at j = 1108: u = 1187 + 1108*4096 = 4539555, B = 2614783762, arrivals 144/95. -/
theorem cell11_arrivals :
    iter 144 2614783762 = 1 ∧ iter 95 23533053857 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2614783762 ↔ P 23533053857 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2614783762 ≠ iter k 23533053857 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1108: u = 7331 + 1108*8192 = 9084067, B = 5232422674, arrivals 99/134. -/
theorem cell12_arrivals :
    iter 99 5232422674 = 1 ∧ iter 134 47091804065 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5232422674 ↔ P 47091804065 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5232422674 ≠ iter k 47091804065 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1108: u = 3235 + 1108*16384 = 18156707, B = 10458263314, arrivals 127/127. -/
theorem cell13_arrivals :
    iter 127 10458263314 = 1 ∧ iter 127 94124369825 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10458263314 ↔ P 94124369825 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 109, value 938. -/
theorem cell13_meet : iter 109 10458263314 = iter 109 94124369825 := by
  decide +kernel
/-- Cell 14 at j = 1108: u = 11427 + 1108*32768 = 36318371, B = 20919381778, arrivals 147/128. -/
theorem cell14_arrivals :
    iter 147 20919381778 = 1 ∧ iter 128 188274436001 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20919381778 ↔ P 188274436001 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20919381778 ≠ iter k 188274436001 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1108: u = 27811 + 1108*131072 = 145255587, B = 83667218194, arrivals 130/168. -/
theorem cell16_arrivals :
    iter 130 83667218194 = 1 ∧ iter 168 753004963745 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83667218194 ↔ P 753004963745 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 83667218194 = iter 167 753004963745 := by
  decide +kernel
/-- Cell 17 at j = 1108: u = 224419 + 1108*262144 = 290679971, B = 167431663378, arrivals 177/177. -/
theorem cell17_arrivals :
    iter 177 167431663378 = 1 ∧ iter 177 1506884970401 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167431663378 ↔ P 1506884970401 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 101, value 587. -/
theorem cell17_meet : iter 101 167431663378 = iter 101 1506884970401 := by
  decide +kernel
/-- Cell 18 at j = 1108: u = 93347 + 1108*524288 = 581004451, B = 334658563858, arrivals 132/216. -/
theorem cell18_arrivals :
    iter 132 334658563858 = 1 ∧ iter 216 3011927074721 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334658563858 ↔ P 3011927074721 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 334658563858 = iter 215 3011927074721 := by
  decide +kernel
/-- Cell 28 at j = 1108: u = 409824419 + 1108*452984832 = 502317018275, B = 289334602526482, arrivals 243/202. -/
theorem cell28_arrivals :
    iter 243 289334602526482 = 1 ∧ iter 202 2604011422738337 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289334602526482 ↔ P 2604011422738337 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 289334602526482 ≠ iter k 2604011422738337 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1108: [0, 5, 8, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1276498 ≠ iter k 11488481 ∧
    iter k 40847122 ≠ iter k 367624097 ∧
    iter k 327003922 ≠ iter k 2943035297 ∧
    iter k 2614783762 ≠ iter k 23533053857 ∧
    iter k 5232422674 ≠ iter k 47091804065 ∧
    iter k 20919381778 ≠ iter k 188274436001 ∧
    iter k 289334602526482 ≠ iter k 2604011422738337 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1108
