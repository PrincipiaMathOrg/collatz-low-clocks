set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3796.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3796, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3796 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3796.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3796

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










/-- Cell 0 at j = 3796: u = 0 + 3796*2 = 7592, B = 4373074, arrivals 184/146. -/
theorem cell0_arrivals :
    iter 184 4373074 = 1 ∧ iter 146 39357665 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4373074 ↔ P 39357665 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 183, value 2. -/
theorem cell0_meet : iter 183 4373074 = iter 183 39357665 := by
  decide +kernel
/-- Cell 1 at j = 3796: u = 1 + 3796*4 = 15185, B = 8746642, arrivals 158/166. -/
theorem cell1_arrivals :
    iter 158 8746642 = 1 ∧ iter 166 78719777 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8746642 ↔ P 78719777 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 165, value 2. -/
theorem cell1_meet : iter 165 8746642 = iter 165 78719777 := by
  decide +kernel
/-- Cell 2 at j = 3796: u = 7 + 3796*8 = 30375, B = 17496082, arrivals 159/140. -/
theorem cell2_arrivals :
    iter 159 17496082 = 1 ∧ iter 140 157464737 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17496082 ↔ P 157464737 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17496082 ≠ iter k 157464737 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3796: u = 11 + 3796*16 = 60747, B = 34990354, arrivals 141/141. -/
theorem cell3_arrivals :
    iter 141 34990354 = 1 ∧ iter 141 314913185 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34990354 ↔ P 314913185 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 26, value 7481477. -/
theorem cell3_meet : iter 26 34990354 = iter 26 314913185 := by
  decide +kernel
/-- Cell 4 at j = 3796: u = 19 + 3796*32 = 121491, B = 69978898, arrivals 66/118. -/
theorem cell4_arrivals :
    iter 66 69978898 = 1 ∧ iter 118 629810081 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69978898 ↔ P 629810081 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 69978898 = iter 117 629810081 := by
  decide +kernel
/-- Cell 5 at j = 3796: u = 3 + 3796*64 = 242947, B = 139937554, arrivals 181/181. -/
theorem cell5_arrivals :
    iter 181 139937554 = 1 ∧ iter 181 1259437985 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139937554 ↔ P 1259437985 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 22440602. -/
theorem cell5_meet : iter 28 139937554 = iter 28 1259437985 := by
  decide +kernel
/-- Cell 6 at j = 3796: u = 99 + 3796*128 = 485987, B = 279928594, arrivals 144/144. -/
theorem cell6_arrivals :
    iter 144 279928594 = 1 ∧ iter 144 2519357345 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279928594 ↔ P 2519357345 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 60, value 5555. -/
theorem cell6_meet : iter 60 279928594 = iter 60 2519357345 := by
  decide +kernel
/-- Cell 7 at j = 3796: u = 35 + 3796*256 = 971811, B = 559763218, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 559763218 = 1 ∧ iter 145 5037868961 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559763218 ↔ P 5037868961 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56039528. -/
theorem cell7_meet : iter 16 559763218 = iter 16 5037868961 := by
  decide +kernel
/-- Cell 8 at j = 3796: u = 419 + 3796*512 = 1943971, B = 1119727378, arrivals 154/165. -/
theorem cell8_arrivals :
    iter 154 1119727378 = 1 ∧ iter 165 10077546401 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1119727378 ↔ P 10077546401 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1119727378 ≠ iter k 10077546401 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3796: u = 675 + 3796*1024 = 3887779, B = 2239360786, arrivals 193/207. -/
theorem cell9_arrivals :
    iter 193 2239360786 = 1 ∧ iter 207 20154247073 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2239360786 ↔ P 20154247073 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 206, value 2. -/
theorem cell9_meet : iter 206 2239360786 = iter 206 20154247073 := by
  decide +kernel
/-- Cell 10 at j = 3796: u = 163 + 3796*2048 = 7774371, B = 4478037778, arrivals 194/156. -/
theorem cell10_arrivals :
    iter 194 4478037778 = 1 ∧ iter 156 40302340001 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4478037778 ↔ P 40302340001 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 193, value 2. -/
theorem cell10_meet : iter 193 4478037778 = iter 193 40302340001 := by
  decide +kernel
/-- Cell 11 at j = 3796: u = 1187 + 3796*4096 = 15549603, B = 8956571410, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8956571410 = 1 ∧ iter 149 80609142689 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8956571410 ↔ P 80609142689 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 42, value 788978. -/
theorem cell11_meet : iter 42 8956571410 = iter 42 80609142689 := by
  decide +kernel
/-- Cell 12 at j = 3796: u = 7331 + 3796*8192 = 31104163, B = 17915997970, arrivals 169/104. -/
theorem cell12_arrivals :
    iter 169 17915997970 = 1 ∧ iter 104 161243981729 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17915997970 ↔ P 161243981729 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17915997970 ≠ iter k 161243981729 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3796: u = 3235 + 3796*16384 = 62196899, B = 35825413906, arrivals 227/159. -/
theorem cell13_arrivals :
    iter 227 35825413906 = 1 ∧ iter 159 322428725153 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35825413906 ↔ P 322428725153 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 226, value 2. -/
theorem cell13_meet : iter 226 35825413906 = iter 226 322428725153 := by
  decide +kernel
/-- Cell 14 at j = 3796: u = 11427 + 3796*32768 = 124398755, B = 71653682962, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 71653682962 = 1 ∧ iter 128 644883146657 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71653682962 ↔ P 644883146657 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 71, value 1518284. -/
theorem cell14_meet : iter 71 71653682962 = iter 71 644883146657 := by
  decide +kernel
/-- Cell 16 at j = 3796: u = 27811 + 3796*131072 = 497577123, B = 286604422930, arrivals 162/162. -/
theorem cell16_arrivals :
    iter 162 286604422930 = 1 ∧ iter 162 2579439806369 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286604422930 ↔ P 2579439806369 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 51, value 11982350. -/
theorem cell16_meet : iter 51 286604422930 = iter 51 2579439806369 := by
  decide +kernel
/-- Cell 17 at j = 3796: u = 224419 + 3796*262144 = 995323043, B = 573306072850, arrivals 155/163. -/
theorem cell17_arrivals :
    iter 155 573306072850 = 1 ∧ iter 163 5159754655649 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 573306072850 ↔ P 5159754655649 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 573306072850 = iter 162 5159754655649 := by
  decide +kernel
/-- Cell 18 at j = 3796: u = 93347 + 3796*524288 = 1990290595, B = 1146407382802, arrivals 202/132. -/
theorem cell18_arrivals :
    iter 202 1146407382802 = 1 ∧ iter 132 10317666445217 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1146407382802 ↔ P 10317666445217 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 201, value 2. -/
theorem cell18_meet : iter 201 1146407382802 = iter 201 10317666445217 := by
  decide +kernel
/-- Cell 28 at j = 3796: u = 409824419 + 3796*452984832 = 1719940246691, B = 990685582094098, arrivals 237/169. -/
theorem cell28_arrivals :
    iter 237 990685582094098 = 1 ∧ iter 169 8916170238846881 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 990685582094098 ↔ P 8916170238846881 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 236, value 2. -/
theorem cell28_meet : iter 236 990685582094098 = iter 236 8916170238846881 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3796: [2, 8, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17496082 ≠ iter k 157464737 ∧
    iter k 1119727378 ≠ iter k 10077546401 ∧
    iter k 17915997970 ≠ iter k 161243981729 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3796
