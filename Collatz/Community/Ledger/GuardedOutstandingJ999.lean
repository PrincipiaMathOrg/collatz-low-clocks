set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 999.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 999, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 999 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 999.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ999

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










/-- Cell 0 at j = 999: u = 0 + 999*2 = 1998, B = 1150930, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 1150930 = 1 ∧ iter 68 10358369 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1150930 ↔ P 10358369 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 17, value 172835. -/
theorem cell0_meet : iter 17 1150930 = iter 17 10358369 := by
  decide +kernel
/-- Cell 1 at j = 999: u = 1 + 999*4 = 3997, B = 2302354, arrivals 126/107. -/
theorem cell1_arrivals :
    iter 126 2302354 = 1 ∧ iter 107 20721185 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2302354 ↔ P 20721185 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2302354 ≠ iter k 20721185 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 999: u = 7 + 999*8 = 7999, B = 4607506, arrivals 146/146. -/
theorem cell2_arrivals :
    iter 146 4607506 = 1 ∧ iter 146 41467553 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4607506 ↔ P 41467553 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 80, value 47. -/
theorem cell2_meet : iter 80 4607506 = iter 80 41467553 := by
  decide +kernel
/-- Cell 3 at j = 999: u = 11 + 999*16 = 15995, B = 9213202, arrivals 128/147. -/
theorem cell3_arrivals :
    iter 128 9213202 = 1 ∧ iter 147 82918817 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9213202 ↔ P 82918817 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 9213202 ≠ iter k 82918817 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 999: u = 19 + 999*32 = 31987, B = 18424594, arrivals 148/140. -/
theorem cell4_arrivals :
    iter 148 18424594 = 1 ∧ iter 140 165821345 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18424594 ↔ P 165821345 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 147, value 2. -/
theorem cell4_meet : iter 147 18424594 = iter 147 165821345 := by
  decide +kernel
/-- Cell 5 at j = 999: u = 3 + 999*64 = 63939, B = 36828946, arrivals 76/195. -/
theorem cell5_arrivals :
    iter 76 36828946 = 1 ∧ iter 195 331460513 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36828946 ↔ P 331460513 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 36828946 ≠ iter k 331460513 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 999: u = 99 + 999*128 = 127971, B = 73711378, arrivals 226/150. -/
theorem cell6_arrivals :
    iter 226 73711378 = 1 ∧ iter 150 663402401 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73711378 ↔ P 663402401 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 225, value 2. -/
theorem cell6_meet : iter 225 73711378 = iter 225 663402401 := by
  decide +kernel
/-- Cell 7 at j = 999: u = 35 + 999*256 = 255779, B = 147328786, arrivals 159/78. -/
theorem cell7_arrivals :
    iter 159 147328786 = 1 ∧ iter 78 1325959073 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147328786 ↔ P 1325959073 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 147328786 ≠ iter k 1325959073 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 999: u = 419 + 999*512 = 511907, B = 294858514, arrivals 152/160. -/
theorem cell8_arrivals :
    iter 152 294858514 = 1 ∧ iter 160 2653726625 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294858514 ↔ P 2653726625 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 294858514 = iter 159 2653726625 := by
  decide +kernel
/-- Cell 9 at j = 999: u = 675 + 999*1024 = 1023651, B = 589623058, arrivals 80/134. -/
theorem cell9_arrivals :
    iter 80 589623058 = 1 ∧ iter 134 5306607521 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589623058 ↔ P 5306607521 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 133, value 2. -/
theorem cell9_meet : iter 133 589623058 = iter 133 5306607521 := by
  decide +kernel
/-- Cell 10 at j = 999: u = 163 + 999*2048 = 2046115, B = 1178562322, arrivals 154/130. -/
theorem cell10_arrivals :
    iter 154 1178562322 = 1 ∧ iter 130 10607060897 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178562322 ↔ P 10607060897 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 153, value 2. -/
theorem cell10_meet : iter 153 1178562322 = iter 153 10607060897 := by
  decide +kernel
/-- Cell 11 at j = 999: u = 1187 + 999*4096 = 4093091, B = 2357620498, arrivals 231/155. -/
theorem cell11_arrivals :
    iter 231 2357620498 = 1 ∧ iter 155 21218584481 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2357620498 ↔ P 21218584481 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 230, value 2. -/
theorem cell11_meet : iter 230 2357620498 = iter 230 21218584481 := by
  decide +kernel
/-- Cell 12 at j = 999: u = 7331 + 999*8192 = 8191139, B = 4718096146, arrivals 156/183. -/
theorem cell12_arrivals :
    iter 156 4718096146 = 1 ∧ iter 183 42462865313 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4718096146 ↔ P 42462865313 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4718096146 ≠ iter k 42462865313 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 999: u = 3235 + 999*16384 = 16370851, B = 9429610258, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 9429610258 = 1 ∧ iter 119 84866492321 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9429610258 ↔ P 84866492321 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 14951648. -/
theorem cell13_meet : iter 41 9429610258 = iter 41 84866492321 := by
  decide +kernel
/-- Cell 14 at j = 999: u = 11427 + 999*32768 = 32746659, B = 18862075666, arrivals 158/158. -/
theorem cell14_arrivals :
    iter 158 18862075666 = 1 ∧ iter 158 169758680993 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18862075666 ↔ P 169758680993 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 92, value 33761. -/
theorem cell14_meet : iter 92 18862075666 = iter 92 169758680993 := by
  decide +kernel
/-- Cell 16 at j = 999: u = 27811 + 999*131072 = 130968739, B = 75437993746, arrivals 168/122. -/
theorem cell16_arrivals :
    iter 168 75437993746 = 1 ∧ iter 122 678941943713 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75437993746 ↔ P 678941943713 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 75437993746 = iter 167 678941943713 := by
  decide +kernel
/-- Cell 17 at j = 999: u = 224419 + 999*262144 = 262106275, B = 150973214482, arrivals 88/169. -/
theorem cell17_arrivals :
    iter 88 150973214482 = 1 ∧ iter 169 1358758930337 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150973214482 ↔ P 1358758930337 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 150973214482 ≠ iter k 1358758930337 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 999: u = 93347 + 999*524288 = 523857059, B = 301741666066, arrivals 124/181. -/
theorem cell18_arrivals :
    iter 124 301741666066 = 1 ∧ iter 181 2715674994593 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301741666066 ↔ P 2715674994593 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 301741666066 ≠ iter k 2715674994593 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 999: u = 409824419 + 999*452984832 = 452941671587, B = 260894402834194, arrivals 316/316. -/
theorem cell28_arrivals :
    iter 316 260894402834194 = 1 ∧ iter 316 2348049625507745 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 260894402834194 ↔ P 2348049625507745 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 17236488440. -/
theorem cell28_meet : iter 44 260894402834194 = iter 44 2348049625507745 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 999: [1, 3, 5, 7, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2302354 ≠ iter k 20721185 ∧
    iter k 9213202 ≠ iter k 82918817 ∧
    iter k 36828946 ≠ iter k 331460513 ∧
    iter k 147328786 ≠ iter k 1325959073 ∧
    iter k 4718096146 ≠ iter k 42462865313 ∧
    iter k 150973214482 ≠ iter k 1358758930337 ∧
    iter k 301741666066 ≠ iter k 2715674994593 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ999
