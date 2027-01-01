set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3723.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3723, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3723 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3723.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3723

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










/-- Cell 0 at j = 3723: u = 0 + 3723*2 = 7446, B = 4288978, arrivals 138/157. -/
theorem cell0_arrivals :
    iter 138 4288978 = 1 ∧ iter 157 38600801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4288978 ↔ P 38600801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4288978 ≠ iter k 38600801 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3723: u = 1 + 3723*4 = 14893, B = 8578450, arrivals 139/158. -/
theorem cell1_arrivals :
    iter 139 8578450 = 1 ∧ iter 158 77206049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8578450 ↔ P 77206049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8578450 ≠ iter k 77206049 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3723: u = 7 + 3723*8 = 29791, B = 17159698, arrivals 140/140. -/
theorem cell2_arrivals :
    iter 140 17159698 = 1 ∧ iter 140 154437281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17159698 ↔ P 154437281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 45, value 1239689. -/
theorem cell2_meet : iter 45 17159698 = iter 45 154437281 := by
  decide +kernel
/-- Cell 3 at j = 3723: u = 11 + 3723*16 = 59579, B = 34317586, arrivals 71/225. -/
theorem cell3_arrivals :
    iter 71 34317586 = 1 ∧ iter 225 308858273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34317586 ↔ P 308858273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 224, value 2. -/
theorem cell3_meet : iter 224 34317586 = iter 224 308858273 := by
  decide +kernel
/-- Cell 4 at j = 3723: u = 19 + 3723*32 = 119155, B = 68633362, arrivals 104/142. -/
theorem cell4_arrivals :
    iter 104 68633362 = 1 ∧ iter 142 617700257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68633362 ↔ P 617700257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 68633362 = iter 141 617700257 := by
  decide +kernel
/-- Cell 5 at j = 3723: u = 3 + 3723*64 = 238275, B = 137246482, arrivals 181/170. -/
theorem cell5_arrivals :
    iter 181 137246482 = 1 ∧ iter 170 1235218337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137246482 ↔ P 1235218337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 137246482 ≠ iter k 1235218337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3723: u = 99 + 3723*128 = 476643, B = 274546450, arrivals 144/74. -/
theorem cell6_arrivals :
    iter 144 274546450 = 1 ∧ iter 74 2470918049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274546450 ↔ P 2470918049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 274546450 = iter 143 2470918049 := by
  decide +kernel
/-- Cell 7 at j = 3723: u = 35 + 3723*256 = 953123, B = 548998930, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 548998930 = 1 ∧ iter 145 4940990369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548998930 ↔ P 4940990369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 130, value 38. -/
theorem cell7_meet : iter 130 548998930 = iter 130 4940990369 := by
  decide +kernel
/-- Cell 8 at j = 3723: u = 419 + 3723*512 = 1906595, B = 1098198802, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1098198802 = 1 ∧ iter 165 9883789217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1098198802 ↔ P 9883789217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 88, value 389. -/
theorem cell8_meet : iter 88 1098198802 = iter 88 9883789217 := by
  decide +kernel
/-- Cell 9 at j = 3723: u = 675 + 3723*1024 = 3813027, B = 2196303634, arrivals 166/147. -/
theorem cell9_arrivals :
    iter 166 2196303634 = 1 ∧ iter 147 19766732705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2196303634 ↔ P 19766732705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2196303634 ≠ iter k 19766732705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3723: u = 163 + 3723*2048 = 7624867, B = 4391923474, arrivals 251/259. -/
theorem cell10_arrivals :
    iter 251 4391923474 = 1 ∧ iter 259 39527311265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4391923474 ↔ P 39527311265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 258, value 2. -/
theorem cell10_meet : iter 258 4391923474 = iter 258 39527311265 := by
  decide +kernel
/-- Cell 11 at j = 3723: u = 1187 + 3723*4096 = 15250595, B = 8784342802, arrivals 149/252. -/
theorem cell11_arrivals :
    iter 149 8784342802 = 1 ∧ iter 252 79059085217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8784342802 ↔ P 79059085217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8784342802 ≠ iter k 79059085217 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3723: u = 7331 + 3723*8192 = 30506147, B = 17571540754, arrivals 150/169. -/
theorem cell12_arrivals :
    iter 150 17571540754 = 1 ∧ iter 169 158143866785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17571540754 ↔ P 158143866785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17571540754 ≠ iter k 158143866785 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3723: u = 3235 + 3723*16384 = 61000867, B = 35136499474, arrivals 151/151. -/
theorem cell13_arrivals :
    iter 151 35136499474 = 1 ∧ iter 151 316228495265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35136499474 ↔ P 316228495265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 533. -/
theorem cell13_meet : iter 129 35136499474 = iter 129 316228495265 := by
  decide +kernel
/-- Cell 14 at j = 3723: u = 11427 + 3723*32768 = 122006691, B = 70275854098, arrivals 152/152. -/
theorem cell14_arrivals :
    iter 152 70275854098 = 1 ∧ iter 152 632482686881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70275854098 ↔ P 632482686881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 1262. -/
theorem cell14_meet : iter 124 70275854098 = iter 124 632482686881 := by
  decide +kernel
/-- Cell 16 at j = 3723: u = 27811 + 3723*131072 = 488008867, B = 281093107474, arrivals 154/89. -/
theorem cell16_arrivals :
    iter 154 281093107474 = 1 ∧ iter 89 2529837967265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281093107474 ↔ P 2529837967265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 281093107474 ≠ iter k 2529837967265 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3723: u = 224419 + 3723*262144 = 976186531, B = 562283441938, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 562283441938 = 1 ∧ iter 185 5060550977441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562283441938 ↔ P 5060550977441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 20450. -/
theorem cell17_meet : iter 142 562283441938 = iter 142 5060550977441 := by
  decide +kernel
/-- Cell 18 at j = 3723: u = 93347 + 3723*524288 = 1952017571, B = 1124362120978, arrivals 156/259. -/
theorem cell18_arrivals :
    iter 156 1124362120978 = 1 ∧ iter 259 10119259088801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124362120978 ↔ P 10119259088801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1124362120978 ≠ iter k 10119259088801 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3723: u = 409824419 + 3723*452984832 = 1686872353955, B = 971638475878162, arrivals 272/161. -/
theorem cell28_arrivals :
    iter 272 971638475878162 = 1 ∧ iter 161 8744746282903457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971638475878162 ↔ P 8744746282903457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 971638475878162 ≠ iter k 8744746282903457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3723: [0, 1, 5, 9, 11, 12, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4288978 ≠ iter k 38600801 ∧
    iter k 8578450 ≠ iter k 77206049 ∧
    iter k 137246482 ≠ iter k 1235218337 ∧
    iter k 2196303634 ≠ iter k 19766732705 ∧
    iter k 8784342802 ≠ iter k 79059085217 ∧
    iter k 17571540754 ≠ iter k 158143866785 ∧
    iter k 281093107474 ≠ iter k 2529837967265 ∧
    iter k 1124362120978 ≠ iter k 10119259088801 ∧
    iter k 971638475878162 ≠ iter k 8744746282903457 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3723
